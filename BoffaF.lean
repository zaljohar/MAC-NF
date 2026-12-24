import BoffaF.Conclusions
import BoffaF.Reverse

/-!
# Boffa–MacLane to NF, Lean 4.36 source drafts

* `BoffaF.equiconsistency` concerns Boffa’s Z₀ with the seven F axioms.
* `BoffaF.Obstruction.typed_obstruction` rules out decoded refutations with
  the stated typed semantics in a model of the original source.
* `BoffaF.Obstruction.PA.reverse_unprovable` concerns a PA proof of the
  converse between arithmetic consistency sentences. The parameters
  `Reduction` and `CheckerLaws` still require concrete realizations.

See README.md for the scope of these unverified sources.
-/
