"""Check the frozen list of modules, their import graph, and forbidden words."""
from pathlib import Path
import graphlib, re, sys
sys.path.insert(0, "verification")
SRC = Path("verification/source_scan.py").read_text()
# Reuse only the function that strips comments and strings.
ns = {}
exec(SRC[SRC.index("def lean_code"):SRC.index("\npaths =")], ns)
mods = Path("verification-pa/modules.txt").read_text().split()
files = {m: ns["lean_code"](Path(m.replace(".", "/") + ".lean").read_text()) for m in mods}
frozen = {l.split(maxsplit=1)[1].strip() for l in Path("verification-pa/proof-sources.sha256").read_text().splitlines()}
assert frozen == {m.replace(".", "/") + ".lean" for m in mods} | {"lake-manifest.json", "lakefile.toml", "lean-toolchain"}
old = {l.split(maxsplit=1)[1].strip()[:-5].replace("/", ".") for l in
       Path("verification/proof-sources.sha256").read_text().splitlines() if l.strip().endswith(".lean")}
assert old <= set(mods), sorted(old - set(mods))
word = re.compile(r"\b(?:sorry|sorryAx|admit|opaque|axiom|unsafe|native_decide|implemented_by|extern|skipKernelTC)\b")
hits = [(m, x.group(), s.count("\n", 0, x.start()) + 1) for m, s in files.items() for x in word.finditer(s)]
assert not hits, hits
imports = {m: re.findall(r"(?m)^import\s+(\S+)", s) for m, s in files.items()}
for m, l in imports.items():
    for d in l:
        assert d in files or d.split(".")[0] in ("Mathlib", "Batteries", "Std", "Init", "Lean"), (m, d)
edges = {m: [d for d in l if d in files] for m, l in imports.items()}
list(graphlib.TopologicalSorter(edges).static_order())
seen = set()
def visit(m):
    if m not in seen:
        seen.add(m)
        for d in edges[m]:
            visit(d)
visit("PAProof"); n = len(seen); visit("MacAndNF")
assert seen == set(files), sorted(set(files) - seen)
print(f"PASS: {len(files)} modules ({n} used by PAProof), no cycles, no forbidden words")
