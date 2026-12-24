# Boffa–MacLane to NF

**Lean 4.36.0 research sources for Zuhair Al-Johar**

The obstruction is **incomplete**. This package contains source drafts only. No Lean elaboration, compilation, kernel verification, locks or audits were run on this revision. The original project and the preceding source package are unchanged.

## The target

Let B be `StrictHomogeneity.MacLane.boffa`, Mac Lane set theory without Choice, with Rank, a membership automorphism and the Scott-cardinal shift. Let NF be `StrictHomogeneity.WeakBoffa.NFTheory`. The requested result is

$$
\operatorname{Con}(B) \quad\Longrightarrow\quad
\mathrm{PA}\nvdash
\bigl(\operatorname{Con}(\mathrm{NF})\to\operatorname{Con}(B)\bigr).
$$

On the left, consistency means the absence of an external tableau refutation. Inside the parentheses both consistency assertions must be arithmetic sentences for specified proof predicates. This distinction is essential. In particular, the external theorem in [Consistency.lean](Consistency.lean) does not supply a proof of the internal sentence in B.

The new entry point is [Reverse.lean](BoffaF/Reverse.lean). Importing `BoffaF.Reverse` uses only the obstruction branch. The root module also imports the previous equiconsistency draft. The previous abstract argument is preserved in [Arithmetic.lean](BoffaF/Arithmetic.lean).

## What the new sources establish if they elaborate

| Declaration in BoffaF.Obstruction | Scope |
|---|---|
| [chain_exists](BoffaF/Comparison.lean) | Every model of B has an internally definable chain of cardinal classes indexed by its full natural numbers. |
| [Trace.stabilization](BoffaF/Trace.lean) | Every internally finite prefix of an equivariant bounded binary trace eventually has constant values. |
| [comparison_of_consistency](BoffaF/Comparison.lean) | Given only external consistency of B, there is a model and a chain with adjacent agreement for every fixed internal table, at every internal width. |
| [Chain.comparison_with_towers](BoffaF/Segments.lean) | At the adjacent indices it also supplies towers of arbitrary internal height. |
| [typed_obstruction](BoffaF/TypedProof.lean) | Given only external consistency of B, there is a model and a chain in which a decoded proof with the indicated typed semantics cannot be a refutation. |
| [PA.reverse_unprovable](BoffaF/Reverse.lean) | The desired PA conclusion still depends on `Reduction nf tt` and `CheckerLaws C` in addition to consistency of B. |

The quantification over decoded proofs in `typed_obstruction` includes a semantic condition, `Nonempty (Fragment c t)`. It is essential to show that the arithmetic codes in question decode to this format. The theorem by itself does not give an arithmetic assertion about NF.

## Remaining proof obligations

### 1. The arithmetic NF and TT* refutation predicates

[Reduction](BoffaF/Reverse.lean) needs concrete unary PA formulas `nf` and `tt`. The field `standardNF` records an external agreement on existence of refutations. A concrete development must also specify how the individual codes are checked. The `specker` field requires a PA derivation of Con(TT*) → Con(NF), where TT* is simple type theory with typical ambiguity. Boffa's remark in §1 motivates this step. It supplies no Lean proof term.

For every internal TT* proof code, `decode` and `derivation` must recover the actual line and syntax tables. For a fixed proof code, `readings` must establish the data in [Fragment](BoffaF/TypedProof.lean), including well-formedness, the meaning of base axiom occurrences, and a single bounded test whose two readings are the sentence and its type-raised version at consecutive vertices. The least-code argument fixes the proof code. It does not fix every bit position. The tower and truth-table transport lemmas are available for this work.

### 2. The arithmetic proof checker for B

[CheckerLaws](BoffaF/Diagonal.lean) needs a concrete three-place PA formula `C` checking a proof of a named instance of a unary arithmetic formula. The slots hold the formula code, numeral argument and proof number. The proposed B refutation formula checks a proof of falsity at argument zero.

The required laws are the standard enumeration of B derivations, existential form of the diagonal predicate, internal replay of an accepted diagonal proof, and combination of opposing proofs into a refutation. The latter two operations must work on nonstandard codes as well. A standard-model reading of the checker alone is insufficient. [Diagonal.lean](BoffaF/Diagonal.lean) constructs the formula numbering, diagonal instance and fixed-point equivalence, then derives the incompleteness argument conditional on those laws.

The PA language, the PA axioms, their interpretation, and proof transport are specific to this package. The older abstract `ArithmeticCoding`, `DiagonalData`, and externally supplied PA transport hypotheses are absent from the new theorem. The two remaining packages above have no concrete instances in this draft. Running Lean can check the implications expressed by the declarations, but it cannot provide these instances.

## Source guide

| Files | Construction |
|---|---|
| [Rank](BoffaF/Rank.lean), [Cardinals](BoffaF/Cardinals.lean), [Graph](BoffaF/Graph.lean) | Fixed hierarchy stage, bounded codes for equinumerosity, and partial power-set graph |
| [Naturals](BoffaF/Naturals.lean), [Paths](BoffaF/Paths.lean) | Internal omega, membership order, bounded induction and minimization, parity and path iteration |
| [Trace](BoffaF/Trace.lean), [Comparison](BoffaF/Comparison.lean) | Lexicographic comparison, prefix stabilization, and passage to the cardinal chain |
| [Towers](BoffaF/Towers.lean), [Segments](BoffaF/Segments.lean), [TowerIso](BoffaF/TowerIso.lean) | Coded towers, segments starting at arbitrary indices, extensionality, bounded comprehension and comparison maps |
| [Assignments](BoffaF/Assignments.lean), [Atoms](BoffaF/Atoms.lean) | Typed valuations and updates, equality and membership tables |
| [Soundness](BoffaF/Soundness.lean), [Satisfaction](BoffaF/Satisfaction.lean), [TruthTransport](BoffaF/TruthTransport.lean), [TypedProof](BoffaF/TypedProof.lean) | Soundness by the first false line, bounded truth recursion and transport, and the decoded proof conclusion |
| [Operations](BoffaF/Operations.lean), [PA](BoffaF/PA.lean), [Interpret](BoffaF/Interpret.lean), [Sigma](BoffaF/Sigma.lean) | Arithmetic on the internal omega, PA induction, compilation to the pure language, and transfer of standard existential witnesses |
| [Diagonal](BoffaF/Diagonal.lean), [Reverse](BoffaF/Reverse.lean) | Diagonal construction, conditional countermodel and PA unprovability argument |

## Separate equiconsistency draft

The target declaration is

```lean
theorem BoffaF.equiconsistency :
    Ground.Consistent StrictHomogeneity.WeakBoffa.NFTheory ↔
    Ground.Consistent BoffaF.FO.boffaTheory
```

Here `Ground.Consistent` means absence of a finite tableau refutation. The separate declarations `BoffaF.conNF_of_conBoffaF` and `BoffaF.conBoffaF_of_conNF` expose the two directions.

The base is Boffa’s 1977 Z₀ with Extensionality, Pairing, Union, Power Set, pure bounded Separation with parameters, and a nonempty set S of exactly the objects equal to their own singletons. The expansion adds a binary relation F with D, CD, I, Surj, U, UC and UIRS. The relation does not occur in the Separation schema. There is no additional ambiguity schema, global automorphism, Rank axiom or Foundation axiom on this side.

- [Definitions](BoffaF/Definitions.lean) and [syntax](BoffaF/Syntax.lean) give the semantic conditions and the first-order sentences. The pure schemes are translated from the original language.
- [Forward](BoffaF/Forward.lean) takes the elements of S as points. Membership tests whether a point belongs to the unique F-value of a second point. The five finite NF operations are then constructed.
- [Stratified](BoffaF/Stratified.lean) builds Boffa’s maps, beginning with the singleton operation and repeatedly taking the image under the preceding map. The graph of each map has a stratified definition with prescribed types.
- [Limit](BoffaF/Limit.lean) takes the quotient by agreement at a common higher level. The fibre calculation yields membership and the power-set calculation uses the pullback of a subset to an earlier level.
- [Separation](BoffaF/Separation.lean) places the parameters in a common transitive level and translates bounded formulas to stratified predicates.
- [Incidence](BoffaF/Incidence.lean) and [Equiconsistency](BoffaF/Equiconsistency.lean) match the two copies of the same NF object at levels zero and one. This defines the external relation F and gives `BoffaF.models_iff`.
- [OriginalNF](BoffaF/OriginalNF.lean) relates the five-axiom presentation to the original stratified comprehension schema. [Conclusions](BoffaF/Conclusions.lean) passes between model existence and the tableau predicates.

## Repository layout and provenance

The ZIP is a separate Lake project. It includes the original Lean modules used as dependencies, a pinned Mathlib manifest, and the new directory `BoffaF/`. No build products or verification logs are bundled. The original project and its frozen statements were left in place.

For integration into an existing checkout, the new source files are `BoffaF.lean`, the `BoffaF/` directory, and the seven finite-basis modules in the root. The new Lake library entries for `DirectStratification` and `BoffaF` are in the bundled [lakefile](lakefile.toml). The original repository already supplies the other imported modules. Keep its existing build targets if integrating into it.

- M. Boffa, [The consistency problem for NF](https://doi.org/10.2307/2272122), JSL 42 (1977), 215–220. See §1, Remark 1 and §3, Proposition 3.
- Zuhair Al-Johar, [Short Axiomatization of Stratified Comprehension, version 4](https://arxiv.org/abs/2009.03185v4). The seven files from `anc/direct/` in the [source archive](https://arxiv.org/src/2009.03185v4) are FiveAxiomDirectBasisNE, DirectUnorderedCore, DirectTags, DirectTuples, DirectCompiler, DirectComprehension and DirectStratification. The author’s package targeted Lean 4.24.0. Compatibility with 4.36.0 is untested.
- [ZF_F, seven additional axioms](https://github.com/zaljohar/ZF_F/blob/main/ZFF/Theory.lean#L168-L179). The present draft replaces the pure ZF base with the Z₀ presentation described above.
- [Boffa–MacLane to NF](https://github.com/zaljohar/boffaMac-to-NF), source of StrictHomogeneity, the Mac Lane and rank modules, the tableau calculus and the original NF theory.

The newly drafted Lean modules and this guide were generated with AI assistance for the author’s review. Prior verification of the source projects does not extend to this draft.
