#!/usr/bin/env bash
# The five locks and the semantic checks D1-D7 for "PA proves Con(Mac) <-> Con(NF)".
set -euo pipefail
cd "$(dirname "$0")/.."
out=verification-output-pa
mkdir -p "$out"
run() {
  local label="$1"
  shift
  echo "=== $label ==="
  "$@" 2>&1 | tee "$out/$label.log"
}
lean0() { lake env lean --trust=0 "$@"; }

# Lock 5, first half: the sources are the frozen ones.
run source-integrity sha256sum -c --quiet verification-pa/proof-sources.sha256
run source-scan python3 verification-pa/source_scan.py
# Lock 2: build, and the semantic checks, trusting no compiled shortcut.
run build lake build PAProof MacAndNF
run semantics-D1-D7 lean0 verification-pa/SemanticAudit.lean
# Lock 1: fifteen frozen statements.
run frozen15 lean0 verification-pa/Frozen15.lean
# Lock 3 (and D6): every declaration uses only the three standard principles.
run axioms lean0 verification-pa/AxiomScan.lean
grep -F 'ALL_PROJECT_AXIOMS_PASS' "$out/axioms.log"
# Lock 5, second half: attempts to cheat.
run hostile lean0 verification-pa/AdversarialAudit.lean
for f in semantics-D1-D7 frozen15 hostile; do
  if grep -E 'sorry|error' "$out/$f.log"; then exit 1; fi
done

# Lock 4: the final theorems in six separate checkers.
lake env leanexport PAProof -- PAProof.main PAProof.pa_proves_mac_nf PAProof.pa_proves_nf_mac PAProof.mac_iff_nf \
  > "$out/endpoints.ndjson" 2> "$out/endpoint-export.log"
test -s "$out/endpoints.ndjson"
cat > "$out/nanoda-config.json" <<EOF
{"export_file_path": "$out/endpoints.ndjson",
 "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
 "unpermitted_axiom_hard_error": true,
 "nat_extension": true, "string_extension": true, "print_success_message": true}
EOF
run endpoint-kernel leanchecker --from-export "$out/endpoints.ndjson"
run endpoint-paranoid leanchecker-paranoid --from-export "$out/endpoints.ndjson"
run endpoint-lean4lean lean4lean --import "$out/endpoints.ndjson"
run endpoint-nanoda nanoda_bin "$out/nanoda-config.json"
run endpoint-conleche con-leche --verified --jobs=2 "$out/endpoints.ndjson"
run endpoint-conron con-ron --verified --jobs=4 "$out/endpoints.ndjson"

# Every declaration of the project, in two checkers.
lake env lean --run verification-pa/AllRoots.lean > "$out/all-roots.ndjson" 2> "$out/all-roots-export.log"
test -s "$out/all-roots.ndjson"
grep -F "SAFE_ROOTS=$(sed -n 's/.*SAFE_DECLARATIONS=//p' "$out/axioms.log")" "$out/all-roots-export.log"
run all-roots-kernel leanchecker --from-export "$out/all-roots.ndjson"
run all-roots-conron con-ron --verified --jobs=4 "$out/all-roots.ndjson"
sha256sum "$out/endpoints.ndjson" "$out/all-roots.ndjson" | tee "$out/exports.sha256"
run source-after sha256sum -c --quiet verification-pa/proof-sources.sha256
echo "PASS: five locks and D1-D7 for the PA theorem" | tee "$out/verdict.txt"
