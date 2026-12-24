"""Check the frozen project's original source set and import graph."""
from pathlib import Path
import re
import graphlib

def lean_code(text):
    """Remove line comments, nested block comments and string literals."""
    out, i, depth = [], 0, 0
    while i < len(text):
        if depth:
            if text.startswith("/-", i):
                depth += 1
                i += 2
            elif text.startswith("-/", i):
                depth -= 1
                i += 2
            else:
                out.append("\n" if text[i] == "\n" else " ")
                i += 1
        elif text.startswith("/-", i):
            depth = 1
            out.append(" ")
            i += 2
        elif text.startswith("--", i):
            end = text.find("\n", i)
            i = len(text) if end < 0 else end
        elif text[i] == '"':
            out.append(" ")
            i += 1
            while i < len(text):
                if text[i] == "\\":
                    i += 2
                elif text[i] == '"':
                    i += 1
                    break
                else:
                    out.append("\n" if text[i] == "\n" else " ")
                    i += 1
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


paths = [line.split(maxsplit=1)[1].strip() for line in Path("verification/proof-sources.sha256").read_text().splitlines()]
files = {p[:-5].replace("/", "."): lean_code(Path(p).read_text()) for p in paths if p.endswith(".lean")}
assert len(files) == 91, f"Unexpected frozen module count: {len(files)}"
# Also reject added original project modules outside the verification folder.
actual = {p.relative_to(Path(".")).as_posix()[:-5].replace("/", ".")
          for p in Path(".").rglob("*.lean")
          if not any(x in p.parts for x in (".lake", ".git", "verification", "verification-output", ".cache-mathlib"))}
assert actual == set(files), (sorted(actual - set(files)), sorted(set(files) - actual))
forbidden = re.compile(r"\b(?:sorry|sorryAx|admit|opaque|axiom|unsafe|native_decide|implemented_by|extern)\b")
hits = [(m, x.group(), s.count("\n", 0, x.start())+1) for m,s in files.items() for x in forbidden.finditer(s)]
assert not hits, hits
edges = {m: [d for d in re.findall(r"(?m)^import\s+(\S+)", s) if d in files] for m,s in files.items()}
list(graphlib.TopologicalSorter(edges).static_order())
seen = set()
def visit(m):
    if m not in seen:
        seen.add(m)
        for d in edges[m]:
            visit(d)
visit("MacAndNF")
assert seen == set(files), sorted(set(files)-seen)
print(f"PASS: {len(files)} modules, all reachable, no cycles, no forbidden tokens")
