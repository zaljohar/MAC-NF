#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
out=verification-output
mkdir -p "$out"

run() {
  local label="$1"
  shift
  echo "=== $label ==="
  "$@" 2>&1 | tee "$out/$label.log"
}

# Source identity is intentionally frozen to the independently verified proof.
run source-integrity sha256sum -c verification/proof-sources.sha256
run source-scan python3 verification/source_scan.py
run build lake build
run frozen15 lake env lean --trust=0 verification/Frozen15.lean
run semantics lake env lean --trust=0 verification/IndependentAudit.lean
run axioms lake env lean --trust=0 verification/IndependentAxioms.lean
grep -F 'ALL_PROJECT_AXIOMS_PASS' "$out/axioms.log"
run hostile lake env lean --trust=0 verification/AdversarialAudit.lean

# Export the actual final theorem and both model transfers afresh.
lake env leanexport MacAndNF -- MacAndNF.equiconsistent MacToNF.model NFToMac.model \
  > "$out/endpoints.ndjson" 2> "$out/endpoint-export.log"
test -s "$out/endpoints.ndjson"
run endpoint-kernel leanchecker --from-export "$out/endpoints.ndjson"
run endpoint-paranoid leanchecker-paranoid --from-export "$out/endpoints.ndjson"
run endpoint-lean4lean lean4lean --import "$out/endpoints.ndjson"
python3 - "$out" <<'PY'
import json, pathlib, sys
out = pathlib.Path(sys.argv[1])
config = {
    "export_file_path": str(out / "endpoints.ndjson"),
    "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
    "unpermitted_axiom_hard_error": True,
    "nat_extension": True, "string_extension": True,
    "print_success_message": True,
}
(out / "nanoda-config.json").write_text(json.dumps(config, indent=2) + "\n")
PY
run endpoint-nanoda nanoda_bin "$out/nanoda-config.json"
run endpoint-conleche con-leche --verified --jobs=2 "$out/endpoints.ndjson"
run endpoint-conron con-ron --verified --jobs=4 "$out/endpoints.ndjson"

# Broader replay: all safe project roots, with their exported dependencies.
lake env lean --run verification/AllRoots.lean > "$out/all-roots.ndjson" 2> "$out/all-roots-export.log"
test -s "$out/all-roots.ndjson"
grep -F 'SAFE_ROOTS=4837' "$out/all-roots-export.log"
run all-roots-kernel leanchecker --from-export "$out/all-roots.ndjson"
run all-roots-conron con-ron --verified --jobs=4 "$out/all-roots.ndjson"
sha256sum "$out/endpoints.ndjson" "$out/all-roots.ndjson" | tee "$out/exports.sha256"
run source-after sha256sum -c verification/proof-sources.sha256
echo "PASS: frozen statements, build, semantics, axioms, adversarial checks, six endpoint checkers and two full-project replays" | tee "$out/verdict.txt"
