# Boffa–MacLane to NF

**Lean 4.36.0 source draft for Zuhair Al-Johar, University of Baghdad**

**The requested PA obstruction remains conditional.** Start with
[PA-STATUS.md](PA-STATUS.md) for the exact statement, the concrete proof
checkers, the scope of the translations and the three open premises.
[ProofCoding.lean](ProofCoding.lean) is the new Lean entry point. This revision
compiles with Lean 4.36.0. The compiled theorem still has unproved premises.

## Which claim is in each file?

| Lean declaration | Scope |
| --- | --- |
| [ProofCoding.Barrier.standard_meanings](ProofCoding/Source.lean) | Both arithmetic predicates compared with the original consistency statements on ℕ |
| [ProofCoding.Translate.expand_spec](ProofCoding/Translate.lean) | Search for ordinary B proof bounds from standard diagonal inputs |
| [ProofCoding.Barrier.large_alternatives](ProofCoding/Unbounded.lean) | The two cases forced by an alleged PA converse |
| [ProofCoding.Computation.second](ProofCoding/Computation.lean) | Second incompleteness with the extra computation cut |
| [ProofCoding.Barrier.conditional](ProofCoding.lean) | Unbounded PA obstruction with remaining hypotheses |
| [ExactMac.equiconsistency](ExactMac.lean) | External biconditional for the two original kinds of ground tableau refutation |
| [ExactMac.conNF_of_conMac and ExactMac.conMac_of_conNF](ExactMac.lean) | The two directions separately |
| [ExactMac.mac_iff and ExactMac.mac_of_boffa](ExactMac/Theory.lean) | Exact interpretation of the pure membership theory and the reduct from the Scott shift |
| [ExactMac.nf_of_macF and ExactMac.mac_of_macF](ExactMac/MacF.lean) | Two model transfers starting with a consistent seven-clause expansion |
| [ExactMac.macF_of_boffa](ExactMac/BoffaToMacF.lean) | Transfer from the Scott shift to the seven external clauses |
| [ExactMac.nf_on_scott_points](Relative.lean) | Full NF on the members of the Scott representative via the seven clauses |
| [ExactMac.finite_macF_iff](ExactMac/Finite.lean) | Reduction to finite sets of pure sentences together with all seven clauses |
| [ShiftBarrier.graph_refutation](ShiftBarrier.lean) | A tableau refutation when the graph restriction sentence is added to B |
| [ShiftBarrier.neither_expansion](ShiftBarrier.lean) | A particular pure model admits neither expansion on its original domain |
| [BoffaF.Obstruction.PA.comparison_obstruction](ArithmeticBarrier.lean) | Standard truth and conditional PA unprovability of the comparison of NF with B |
| [BoffaF.Obstruction.PA.bounded_comparison](ArithmeticBarrier.lean) | A second conditional version with localized checker requirements |

## Reading the external result

The exact statement in Lean is

```lean
theorem ExactMac.equiconsistency :
    Ground.Consistent StrictHomogeneity.WeakBoffa.NFTheory ↔
    Ground.Consistent ExactMac.Mac
```

In [Completeness.lean](Completeness.lean), `Ground.Consistent T` abbreviates
the *absence of a finite refutation*, expressed by `¬ Ground.Derivation T []`.
[ExactMac/Theory.lean](ExactMac/Theory.lean) translates exactly
`StrictHomogeneity.MacLane.base` into the pure membership signature.
This includes Rank, transitive containment, Foundation, Infinity and the
pure bounded Separation scheme. The theory has no Choice axiom.

The proof uses the strength of the ambient Lean metatheory twice.

1. [MacModel.lean](ExactMac/MacModel.lean) uses a small copy of the elements
   of the cumulative hierarchy at ω + ω. It constructs each required
   subhierarchy, including the union clause for subfamilies with no greatest
   stage. The domain is externally well-founded.
2. [NFBridge.lean](ExactMac/NFBridge.lean) starts with the direct construction
   `ZFF.model_ZF_F`. [Collapse.lean](ExactMac/Collapse.lean) defines membership
   on the members of S by x ∈′ y exactly when x ∈ F(y). The seven clauses,
   pairing, extensionality and one pure Separation instance give the five
   operations and full extensionality.
3. [SmallBasis.lean](ExactMac/SmallBasis.lean) closes finite expressions under
   witnesses and passes to the quotient by equality of their values. This
   lowers the universe while preserving the existential requirements and
   the universal definition of unordered pairs. [FullNF.lean](BoffaF/FullNF.lean)
   uses the direct compiler to recover the original unrestricted stratified
   comprehension schema. Soundness then excludes an NF refutation.

Consequently neither of the external implication proofs needs its premise.
This argument by itself does not establish equal proof-theoretic strength
over a weak arithmetic base. The constructions from
arbitrary Mac and NF models are formalized separately, see below. The PA proof of the
equivalence is in `PAProof`, also below.

## The relative route

[Relative.lean](Relative.lean) has no dependency on the external existence
proofs. From a Scott representative S the shift supplies a coded bijection
f from j(S) to the internal power set of S. Compose it with j to obtain
F. Images and inverse images of sets are formed with pure bounded
Separation, using j only on whole sets outside the separating formulas.
The result gives Con(B) → Con(Mac_F), followed by both Con(Mac_F) → Con(Mac)
and Con(Mac_F) → Con(NF). A pure Mac model alone supplies no such shift.

[Transfer.lean](ExactMac/Transfer.lean) proves the transfer step shared by the
two manuscripts. `ExactMac.transfer` takes a model of Mac with an infinite set S
and a model of NF, and gives a model of Mac_F satisfying the same pure
sentences as the given model of Mac. Hence `ExactMac.macF_iff_mac_and_nf`:
Con(Mac_F) ↔ Con(Mac) ∧ Con(NF). It uses the two input models and no external
model existence theorem.

[Internal/Mac.lean](ExactMac/Internal/Mac.lean) supplies the remaining step from
Mac. `ExactMac.nf_of_mac_model` starts with **any** model of Mac, possibly
ill-founded, and carries out the graph, record and support construction inside
it. With the finite comparison criterion of [GraphLimit.lean](ExactMac/GraphLimit.lean)
it gives a model of the finite basis of NF. Hence

```lean
theorem ExactMac.macF_from_mac : Ground.Consistent Mac → Ground.Consistent MacF
theorem ExactMac.nf_from_mac : Ground.Consistent Mac → Ground.Consistent WeakBoffa.NFTheory
theorem ExactMac.macF_equiconsistent_mac : Ground.Consistent MacF ↔ Ground.Consistent Mac
```

The converse starts with **any** model of NF.
[Typed/Infinity.lean](ExactMac/Typed/Infinity.lean) proves that its universe is
not finite in the sense of the model, by comparing chains of power sets at two
neighbouring types. Sizes of finite sets then serve as numbers.
[Typed/Binary.lean](ExactMac/Typed/Binary.lean) builds Ackermann's binary coding,
[Typed/Limit.lean](ExactMac/Typed/Limit.lean) forms the union of the iterated
power types over the numbers, and [Typed/Rank.lean](ExactMac/Typed/Rank.lean)
verifies Rank with the internal well-order and union clauses. The result,
`ExactMac.mac_of_nf_model`, is a model of the whole pure theory Mac.
Combined in [Equiconsistent.lean](ExactMac/Equiconsistent.lean):

```lean
theorem ExactMac.mac_equiconsistent_nf :
    Ground.Consistent Mac ↔ Ground.Consistent WeakBoffa.NFTheory
theorem ExactMac.all_equiconsistent :
    (Ground.Consistent Mac ↔ Ground.Consistent MacF) ∧
    (Ground.Consistent MacF ↔ Ground.Consistent WeakBoffa.NFTheory)
```

These use their hypotheses and no external model of NF, Mac or ZF. They are
theorems of Lean about consistency, not formal PA derivations. For PA see `PAProof` below.

## Lemma 7 for all heights at once

[Uniform/Statement.lean](ExactMac/Uniform/Statement.lean) states Lemma 7 of the
PA draft inside an arbitrary model of Mac, with n a number of the model, possibly
nonstandard. The tower is a hypothesis: a function t of the model with
t(0) = P(ω) and t(i+1) = P(P(t(i))). Frames, closed systems and isomorphisms are
sets of the model. [Uniform/Lemma7.lean](ExactMac/Uniform/Lemma7.lean) proves it.
[Uniform/Check.lean](ExactMac/Uniform/Check.lean) proves that towers of every
standard height exist and derives a model of NF from Lemma 7 again.

```lean
theorem ExactMac.lemma7 (h : MacLane.BaseProperties E) : Lemma7   -- in the model (M, E)
theorem ExactMac.nf_of_lemma7 (h : MacLane.BaseProperties E) : BoffaF.HasNF
```

Lean checks truth in every model of Mac. That Mac therefore proves the sentence is
the completeness theorem, and the translation of the Lean statement into a formula
of set theory is not itself formalized.

## Lemma 11 through a short list

[ShortList.lean](ExactMac/ShortList.lean) states fourteen sentences and derives all of
NF from them by recursion on the stratified formula. [ShortListNF.lean](ExactMac/ShortListNF.lean)
derives the fourteen sentences from the six axioms. Both are about truth in arbitrary structures.
[paper/Lemma-11.pdf](paper/Lemma-11.pdf) gives the same recursion for formal proofs in PA.

## Reading the two obstructions

B denotes `StrictHomogeneity.MacLane.boffa`, the base with a global
membership automorphism j and a Scott-cardinal shift. Mac_F adds just S
and the seven external F clauses to pure Mac. Boffa's Z₀ with Quine atoms
and the same seven clauses has a separate name, `BoffaF.FO.boffaTheory`.
These are different theories.

**Restrictions of the shift.** Given a Scott representative a, the model
contains a bijection from j(a) to the internal power set of a. If a pure
bounded formula defined the graph of j even on a × j(a), bounded Separation
would give the diagonal subset omitted by the composite. See
[Diagonal.lean](ShiftBarrier/Diagonal.lean). [ShiftBarrier.lean](ShiftBarrier.lean)
spells out the graph restriction sentence in the original signature and
derives a refutation when it is added. The same file shows that the external
biconditional with B follows if one already assumes Con(B). Failure of
same-domain expansion does not imply a failure of equiconsistency.

**Arithmetic provability.** The goal is to rule out a PA proof of
Con(NF) → Con(B) assuming Con(B). The new finite rule programs address
the standard checker requirements. The proof still needs a validator
for typed axioms and ambiguity instances, the corresponding translation
of internal NF proofs and conversion of the least internal diagonal
certificate to the ordinary B falsity query. [PA-STATUS.md](PA-STATUS.md)
explains why the special cases obtained here leave those obligations open.

## From Mac to NF, in one chain

[MacToNF.lean](MacToNF.lean) holds the whole proof as three steps and the conclusion.
`mac_to_bijection`: every model of Mac gives a set X, a family B of subsets of X and a
bijection f from X onto B with the seven clauses (`ExactMac.Solution`). NF is not mentioned.
`bijection_to_six`: with x ∈ y defined as x ∈ f(y), the six axioms hold.
`six_to_nf`: the six axioms give all stratified comprehension with parameters.
`consistency`: if Mac is consistent, NF is consistent.
The written proof that follows these files step by step is `paper/Mac-to-NF.pdf`.

```sh
lake build MacToNF
```

## From NF to Mac, in one chain

[NFToMac.lean](NFToMac.lean) holds the opposite direction. It works inside one arbitrary
model of NF. `nf_to_six`: the six axioms hold in it. `universe_infinite`: its universe is
not finite. `numbers`: it has a set N with 0, successor and induction. `levels` and
`levels_to_mac`: the levels N, P(N), P(P(N)), ... are joined into one structure, in which
every axiom of Mac holds. `consistency`: if NF is consistent, Mac is consistent.
The written proof is `paper/NF-to-Mac.pdf`.

[MacAndNF.lean](MacAndNF.lean) puts the two directions together: `equiconsistent`.

```sh
lake build MacAndNF
```

## PA proves the equivalence

[PAProof.lean](PAProof.lean) holds the final theorem:

```lean
theorem PAProof.main :
    ((ℕ ⊨ PAProof.conMac) ↔ Ground.Consistent ExactMac.Mac) ∧
    ((ℕ ⊨ PAProof.conNF) ↔ Ground.Consistent StrictHomogeneity.WeakBoffa.NFTheory) ∧
    PAProof.Provable (PAProof.conMac.iff PAProof.conNF)
```

`Provable σ` means a finite derivation of a contradiction from the axioms of PA and
the negation of σ. The sentences are defined in [PAProof/Theories.lean](PAProof/Theories.lean).
The proof works in an arbitrary model of PA (`PAProof.mac_iff_nf`) and then uses the
completeness theorem. [PAProof/PLAN.md](PAProof/PLAN.md) describes the files.
This is about pure Mac and NF. The question about the theory B (see PA-STATUS.md) is a different one
and stays open.

```sh
lake build PAProof
```

## Local review

Keep this directory as an independent Lake project. The toolchain and the
Mathlib commit are pinned in `lean-toolchain` and `lake-manifest.json`.
Mathlib and its dependencies are fetched through Lake. No compiled objects
or CI reports accompany the sources. The `lake build` and `lake env lean Review.lean` commands
below succeed on this revision. Mathlib was built from source for that check.

```sh
lake exe cache get
lake build ExactMac
lake build Relative
lake build ShiftBarrier
lake build ArithmeticBarrier
lake build ProofCoding
lake env lean Review.lean
```

The five builds can be requested separately. `Review.lean` prints theorem
types and dependencies on foundational axioms. The types matter because
parameters of a conditional theorem will not appear as additional axioms.
The previous `BoffaF` root remains separately addressable.

## Sources and disclosure

The starting tree is the supplied Boffa–MacLane obstruction source archive.
Its earlier guide is preserved as [PRIOR-NOTES.md](PRIOR-NOTES.md).
The finite-basis compiler and forward implication were separated from
the longer reverse-direction modules in `BoffaF/CompilerBase.lean` and
`BoffaF/FullNF.lean`. The project also includes the Lean sources from
[Zuhair Al-Johar's ZF_F at revision 484bd67](https://github.com/zaljohar/ZF_F/tree/484bd6715ce976b3f4e800f135698351d5a187a4).
The attached review manuscript and converse note supplied mathematical
context. Their proposed conclusions have not been declared as axioms.

OpenAI Codex generated the new Lean source drafts, adaptations and explanatory
text. The author retains responsibility for scientific review and for any
claims made on publication. Compile fixes and `ProofCoding/Reduced.lean` were
added with Claude. The PA obstruction itself is not proved.

## The equivalence in PA

`paper/Mac-NF-in-PA.tex` (and `.pdf`) is the written proof that PA proves Con(Mac) ↔ Con(NF).
That PA proves it is not checked in Lean. `Sentences/Lists.lean` checks one ingredient: the six
axioms formally prove the fourteen sentences of the short list (`Sentences.six_prove_list`).
