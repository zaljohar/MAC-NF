# The PA obstruction in this source draft

**The intended theorem remains open in this package.** All default targets and
the libraries `BoffaF`, `ZFF`, `MacLane`, `StrictHomogeneity` and
`DirectStratification` now compile with Lean 4.36.0 and the pinned Mathlib.
There is no `sorry`, and each declaration audited in `Review.lean` depends only on
`propext`, `Classical.choice` and `Quot.sound`. Compiling a conditional theorem
does not prove its hypotheses.

## The two remaining statements

[ProofCoding/Reduced.lean](ProofCoding/Reduced.lean) restates the premises listed
under "The remaining steps":

1. `ProvesConNF`: B proves the arithmetic sentence Con(NF).
   `typed_premises_iff` shows that a validator Q with `Shape.Laws Q` and
   `TranslateAtLeast Q` exists exactly when this holds.
2. `SecondOrdinary`: B does not prove its own sentence `con ordinary`. This
   follows from `EliminateAtLeast` and the consistency of B.

`obstruction_of` derives `Obstruction` from these two. For the calculus with
the computation cut, `obstruction_computation` needs only the first, together
with the consistency of B. Neither statement is proved here.

## Exact statement

The desired theorem type is

```lean
Ground.Consistent BoffaF.Obstruction.B →
  ProofCoding.Barrier.Obstruction
```

Here `B` abbreviates `StrictHomogeneity.MacLane.boffa`. Expanding the conclusion
with `nf = Program.target` and `ordinary = refutation Program.source` gives

```lean
(¬ PAProves ((con nf).imp (con ordinary))) ∧
(¬ PAProves ((con nf).iff (con ordinary)))
```

The two occurrences of `PAProves` refer to finite ground tableau derivations
in the PA theory of [BoffaF/PA.lean](BoffaF/PA.lean). This is a claim about
provability. The statement `standard_comparison` concerns the value of the
biconditional on ℕ. It can hold at the same time as the requested obstruction.

## What was added

| Source | Role |
| --- | --- |
| [Tableau](ProofCoding/Tableau.lean) | Boolean checkers for the original B and NF proof trees and B with a named arithmetic instance |
| [Program](ProofCoding/Program.lean) | Concrete finite rule lists and bounded arithmetic programs for B and the finite NF basis |
| [Horn](ProofCoding/Horn.lean) and [Bounded](ProofCoding/Bounded.lean) | Compilation to the existing PA signature, with Gödel β tables, bounded quotients and references to earlier lines |
| [EmbedB](ProofCoding/EmbedB.lean), [EmitNF](ProofCoding/EmitNF.lean), [Graph](ProofCoding/Graph.lean), [Emit](ProofCoding/Emit.lean) | Translations of source derivations, including the syntax of the arithmetic interpretation and its names |
| [Reflect](ProofCoding/Reflect.lean) and [Target](ProofCoding/Target.lean) | Soundness and adequacy on ℕ, using [Semantics](ProofCoding/Semantic.lean) and [Axiom recognition](ProofCoding/AxSound.lean) |
| [Translate](ProofCoding/Translate.lean) | Numerical Boolean checkers and standard witness translation by search |
| [Internal](ProofCoding/Internal.lean) and [InternalHorn](ProofCoding/InternalHorn.lean) | Reading the compiled programs in an arbitrary B model, with a least-bad-line argument for internally represented invariants |
| [Order](ProofCoding/Order.lean), [Maximum](ProofCoding/Maximum.lean), [Visibility](ProofCoding/Visibility.lean) | Order, pairing, remainder uniqueness and existence, attained maxima, and bounds on rule variables |
| [SmallData](ProofCoding/SmallData.lean) and [Unbounded](ProofCoding/Unbounded.lean) | Reflection when data are standard-bounded, even with nonstandard run lengths, and the resulting necessary nonstandard line |
| [Trace](ProofCoding/Trace.lean), [Rows](ProofCoding/Rows.lean), [Shape](ProofCoding/Shape.lean) | Decoding typed rows, checking the final line, constructor separation, strict descent, variable typing and fixed headers |
| [Source](ProofCoding/Source.lean) and [Computation](ProofCoding/Computation.lean) | Concrete diagonal calculation, an optional computation cut and separate weaker results |
| [ProofCoding.lean](ProofCoding.lean) | Statement of the desired result and conditional deductions with all outstanding premises visible |

The earlier project supplies the underlying tableau calculus, PA interpretation,
Scott shift, towers, truth tables, and the external NF model. The mathematical
aim is to avoid using external well-foundedness for a model's own arithmetic.
The new public helpers in [BoffaF/PA.lean](BoffaF/PA.lean) expose bounded
definability and automorphism transport for the decoder.

## How to read the checker

A bound p is accepted if there exist two β parameters and a final line
index at most p, with all rule substitutions bounded by p. Every line must
match a rule, satisfy its comparisons and cite only earlier facts. The last
line must be the requested fact. This convention deliberately permits a
larger bound for the same certificate.

`Num.source_instances` relates the checked existence of a B certificate on
the standard numbers to a proof of the named arithmetic instance.
`Num.target_standard` uses the equivalence of full stratified NF and the
finite basis for the existential statement about refutations. It does not
give an internal derivation of the Specker implication.

`Translate.expand` and `Translate.eliminate` are ordinary-number algorithms.
On a negative input they return `none`. On a positive input they search for
a successful ordinary bound. The existence theorems justify termination
externally. There is no time estimate. The codes can be extraordinarily
large, and this search is intended for the mathematical definition.
A theorem justifying its termination in Lean for ℕ gives no automatic
termination theorem for the arithmetic reduct of an arbitrary B model.

## The remaining steps

The theorem `ProofCoding.Barrier.conditional` in [the root](ProofCoding.lean)
has three mathematical premises in addition to `Ground.Consistent B`.

1. Supply an arithmetic validator Q on the seven fields of a typed proof
   header and prove `Shape.Laws Q`. The structural checks cannot certify
   that a label marked as an axiom really denotes an axiom. The model
   readings must validate all base occurrences and both sides of each
   ambiguity instance against a single bounded test transported along the
   tower. Taking Q always true is unjustified.
2. Prove `TranslateAtLeast Q` for that same validator. This takes the least
   putative NF refutation, fixed by the shift, to a validated typed
   certificate in that model. A PA proof of the precise Specker implication
   would suffice by `translate_of_specker`. A bibliographic reference to
   Specker's theorem supplies no Lean derivation for these encodings.
3. Prove `EliminateAtLeast`. This takes the least purported diagonal
   certificate to a certificate for the ordinary falsity query inside the
   same B model. The input has an actual line whose fact code is larger
   than every standard numeral. The conversion in `Internal.expand_small`
   handles the complementary case.

There are two separate extensions in the package. `Barrier.extended` allows
a special diagonal final step. `Computation.verifier` allows a uniform cut
on a checked computation and a B proof denying that computation. Their
standard consistency statements agree with B. Only the latter's cut admits
the direct certificate transformation `Computation.replay` without a size
or standardness premise. Neither definition replaces `Barrier.ordinary`.

`Computation.second` concerns the calculus with this cut.
`Computation.prefix_obstruction` bounds the NF certificate number by a
chosen standard k and uses that same extended calculus on the B side.
The family for all external k does not quantify over every element of a
nonstandard model. `Barrier.large_alternatives` describes the consequence
of an alleged PA converse for the original programs. One branch leaves
ordinary B internally consistent despite a purported diagonal proof. The
other produces a least shift-fixed NF witness with a nonstandard fact.
Both alternatives require further work to rule them out.

## Review

The target `ProofCoding` and [Review.lean](Review.lean) were added to the
existing review path. The latter prints types as well as axiom dependencies.
A conditional proof can have only the usual foundational axioms in that
printout while still requiring the three premises above. The source draft
makes no claim that it elaborates or that those premises have been proved.
