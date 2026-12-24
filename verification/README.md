# Continuous verification
This patch adds a GitHub Actions workflow and the independent checks previously run
against the original Mac-and-NF-Lean.zip. Extract it into the repository root,
beside MacAndNF.lean. Commit both .github/ and verification/. No original proof
source is replaced. The checked upstream base is zaljohar/MAC-NF main at
a94fad0dfe4e76140c5ce3e9809384258843f6fc.

The original 91 Lean modules and three configuration files are pinned in
proof-sources.sha256. The workflow intentionally fails if these change. Review
and regenerate the frozen source manifest and re-audit statements before
accepting an intentional mathematical source change.

The workflow runs the fresh Lean build, fifteen signature checks, semantic
probes, whole-project transitive axiom scan, eleven adversarial examples, six
direct checkers on the principal endpoint export, and two replays of the
full-project export. The D7 audit verifies the finitary nonrefutation equivalence;
it does not establish PA-provability.

The SDK comes from the pinned official Lean release and Mathlib from the original
pinned manifest. Outputs are uploaded as a workflow artifact with 30-day retention,
even if a check fails. The direct export checkers are used so the workflow does
not depend on the additional Lake bubblewrap wrapper.

For local reproduction: install Lean 4.36.0 and fetch the required Mathlib caches,
then run bash verification/verify.sh.

The prior independent verification ZIP is evidence, not a workflow file. Attach
it to a GitHub release associated with the audited commit; do not put it in
.github/workflows/.
