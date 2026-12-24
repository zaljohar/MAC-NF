import ExactMac.Typed.Rank
import ExactMac.Theory
import BoffaF.OriginalNF

/-!
# From NF to Mac

The complete chain, in one place. Everything takes place inside one
arbitrary model of NF.

  a model of NF
    → it satisfies the six axioms                      (`nf_to_six`)
    → its universe is not finite                       (`universe_infinite`)
    → it has a set N of numbers with 0, successor and
      induction                                        (`numbers`)
    → the levels N, P(N), P(P(N)), ... joined into one
      structure L with a membership relation           (`levels`)
    → every axiom of Mac holds in L                    (`levels_to_mac`)

Consistency is the absence of a formal refutation. NF is the theory with
Extensionality and the comprehension axiom for every stratified formula, with
parameters. Nothing is assumed beyond the consistency of NF. Neither the
Axiom of Counting nor any choice for sets of the model is used.
-/

namespace NFToMac
open StrictHomogeneity ExactMac MacLane BoundedBoffa

/-- Step 1. The six axioms are instances of the axioms of NF. -/
theorem nf_to_six {A : Type} {R : A → A → Prop} (h : CoherentTagged.NFModel R) :
    ∃ N : FiveAxiomBasis.Basis A, N.mem = R ∧
      ∀ x y, (∀ z, N.mem z x ↔ N.mem z y) → x = y := by
  obtain ⟨N, rfl⟩ := BoffaF.Schema.basis_on h
  exact ⟨N, rfl, h.extensionality⟩

section
variable [G : Typed.Gnd]

/-- Step 2. The universe is not finite, in the sense of the model. -/
theorem universe_infinite : ¬ Typed.Finite (Typed.Un Typed.V) := Typed.univ_infinite

/-- Step 3. The numbers. `Typed.Dp P` says that P is given by a set of the model. -/
theorem numbers :
    (∀ n, Typed.S n ≠ Typed.zero) ∧ (∀ m n, Typed.S m = Typed.S n → m = n) ∧
      ∀ P : Typed.N → Prop, Typed.Dp P → P Typed.zero → (∀ n, P n → P (Typed.S n)) → ∀ n, P n :=
  ⟨Typed.S_ne, fun _ _ => Typed.S_inj, fun _ d h0 hs n => Typed.ind d h0 hs n⟩

/-- Step 4. The joined levels. `Typed.R i` is the set of all elements of level i. -/
theorem levels :
    (∀ a, ∃ i, Included Typed.Me a (Typed.R i)) ∧
      (∀ i, IsTransitive Typed.Me (Typed.R i)) ∧
      ∀ i, IsPowerSet Typed.Me (Typed.R (i+1)) (Typed.R i) :=
  ⟨Typed.in_R, Typed.R_trans, Typed.R_power⟩

/-- Step 5. The joined levels satisfy every axiom of Mac. -/
theorem levels_to_mac : BaseProperties (Typed.Me (G := G)) := Typed.properties
end

/-- Every model of NF gives a model of Mac. -/
theorem model {A : Type} {R : A → A → Prop} (h : CoherentTagged.NFModel R) :
    ∃ (M : Type) (E : M → M → Prop), Nonempty M ∧ BaseProperties E := by
  obtain ⟨N, _, ext⟩ := nf_to_six h
  letI : Typed.Gnd := ⟨⟨A, N, ext⟩⟩
  exact ⟨Typed.L, Typed.Me, ⟨Typed.j 0 Typed.zero⟩, levels_to_mac⟩

/-- If NF is consistent, then Mac is consistent. -/
theorem consistency : Ground.Consistent WeakBoffa.NFTheory → Ground.Consistent Mac := by
  intro h
  obtain ⟨D⟩ := target_consistency_iff.mp h
  obtain ⟨ext, comp⟩ := (SemanticTests.exact_target D).mp inferInstance
  exact mac_iff.mpr (model (R := SemanticTests.R D) ⟨inferInstance, ext, comp⟩)

end NFToMac

#print axioms NFToMac.model
#print axioms NFToMac.consistency
