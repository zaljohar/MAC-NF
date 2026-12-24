import MacAndNF
open StrictHomogeneity ExactMac MacLane BoundedBoffa FirstOrder Language
namespace Frozen15
theorem f01 : Ground.Consistent Mac → Ground.Consistent WeakBoffa.NFTheory := MacToNF.consistency
theorem f02 : Ground.Consistent WeakBoffa.NFTheory → Ground.Consistent Mac := NFToMac.consistency
theorem f03 : Ground.Consistent Mac ↔ Ground.Consistent WeakBoffa.NFTheory := MacAndNF.equiconsistent
theorem f04 {M : Type} {E : M → M → Prop} (h : BaseProperties E) :
    ∃ (X : Type) (R : X → X → Prop), CoherentTagged.NFModel R := MacToNF.model h
theorem f05 {A : Type} {R : A → A → Prop} (h : CoherentTagged.NFModel R) :
    ∃ (M : Type) (E : M → M → Prop), Nonempty M ∧ BaseProperties E := NFToMac.model h
theorem f06 {M : Type} {E : M → M → Prop} (h : BaseProperties E) :
    ∃ X : Type, Nonempty (Solution X) := MacToNF.mac_to_bijection h
theorem f07 {X : Type} (S : Solution X) :
    ∃ N : FiveAxiomBasis.Basis X, (∀ x y, N.mem x y ↔ S.f y x) ∧
      ∀ x y, (∀ z, N.mem z x ↔ N.mem z y) → x = y := MacToNF.bijection_to_six S
theorem f08 {X : Type} (N : FiveAxiomBasis.Basis X)
    (ext : ∀ x y, (∀ z, N.mem z x ↔ N.mem z y) → x = y) :
    CoherentTagged.NFModel N.mem := MacToNF.six_to_nf N ext
theorem f09 {A : Type} {R : A → A → Prop} (h : CoherentTagged.NFModel R) :
    ∃ N : FiveAxiomBasis.Basis A, N.mem = R ∧
      ∀ x y, (∀ z, N.mem z x ↔ N.mem z y) → x = y := NFToMac.nf_to_six h
section
variable [G : Typed.Gnd]
theorem f10 : ¬ Typed.Finite (Typed.Un Typed.V) := NFToMac.universe_infinite
theorem f11 : (∀ n, Typed.S n ≠ Typed.zero) ∧
    (∀ m n, Typed.S m = Typed.S n → m = n) ∧
    ∀ P : Typed.N → Prop, Typed.Dp P → P Typed.zero → (∀ n, P n → P (Typed.S n)) → ∀ n, P n :=
  NFToMac.numbers
theorem f12 : (∀ a, ∃ i, Included Typed.Me a (Typed.R i)) ∧
    (∀ i, IsTransitive Typed.Me (Typed.R i)) ∧
    ∀ i, IsPowerSet Typed.Me (Typed.R (i+1)) (Typed.R i) := NFToMac.levels
theorem f13 : BaseProperties (Typed.Me (G := G)) := NFToMac.levels_to_mac
end
theorem f14 : Ground.Consistent Mac ↔ ExactMac.HasMac := ExactMac.mac_iff
theorem f15 : Ground.Consistent WeakBoffa.NFTheory ↔ WeakBoffa.NFTheory.IsSatisfiable :=
  MacLane.target_consistency_iff
end Frozen15
