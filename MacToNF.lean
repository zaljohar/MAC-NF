import ExactMac.Internal.Comparison
import ExactMac.Theory
import BoffaF.FullNF

/-!
# From Mac to NF

The complete chain, in one place. Each step uses only the step before it.

  a model of Mac
    → a set X, a family B of subsets of X and a bijection f : X → B
      with the seven clauses                          (`mac_to_bijection`)
    → a model of the six axioms, with
      x ∈ y defined as x ∈ f(y)                       (`bijection_to_six`)
    → a model of all of NF                            (`six_to_nf`)

Consistency is the absence of a formal refutation. NF is the theory with
Extensionality and the comprehension axiom for every stratified formula, with
parameters. Nothing is assumed beyond the consistency of Mac.
-/

namespace MacToNF
open StrictHomogeneity ExactMac

/-- Step 1. The construction inside an arbitrary model of Mac. -/
theorem mac_to_bijection {M : Type} {E : M → M → Prop} (h : MacLane.BaseProperties E) :
    ∃ X : Type, Nonempty (Solution X) := by
  letI : Internal.Gnd := ⟨M, E, h⟩
  exact GraphLimit.solution_of_comparisons Internal.comparisons

/-- Step 2. The six axioms for the membership x ∈ f(y). -/
theorem bijection_to_six {X : Type} (S : Solution X) :
    ∃ N : FiveAxiomBasis.Basis X, (∀ x y, N.mem x y ↔ S.f y x) ∧
      ∀ x y, (∀ z, N.mem z x ↔ N.mem z y) → x = y := S.six

/-- Step 3. The six axioms give every stratified comprehension axiom. -/
theorem six_to_nf {X : Type} (N : FiveAxiomBasis.Basis X)
    (ext : ∀ x y, (∀ z, N.mem z x ↔ N.mem z y) → x = y) :
    CoherentTagged.NFModel N.mem :=
  BoffaF.NF.full ⟨X, N, ext⟩

/-- Every model of Mac gives a model of NF. -/
theorem model {M : Type} {E : M → M → Prop} (h : MacLane.BaseProperties E) :
    ∃ (X : Type) (R : X → X → Prop), CoherentTagged.NFModel R := by
  obtain ⟨X, ⟨S⟩⟩ := mac_to_bijection h
  obtain ⟨N, _, ext⟩ := bijection_to_six S
  exact ⟨X, N.mem, six_to_nf N ext⟩

/-- If Mac is consistent, then NF is consistent. -/
theorem consistency : Ground.Consistent Mac → Ground.Consistent WeakBoffa.NFTheory := by
  intro h
  obtain ⟨M, E, _, hM⟩ := mac_iff.mp h
  obtain ⟨X, R, hR⟩ := model hM
  exact Ground.soundness (WeakBoffa.nf_satisfiable hR)

end MacToNF

#print axioms MacToNF.model
#print axioms MacToNF.consistency
