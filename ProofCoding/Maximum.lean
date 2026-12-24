import ProofCoding.Order

/-!
# An attained maximum of an internal beta table

The induction formula has one bound variable for the endpoint, two
existential witnesses for an attained value and its index, and two
universals comparing every other entry with that witness.
-/

namespace ProofCoding.Internal
open FirstOrder Language
open BoffaF.Obstruction
open BoffaF.Obstruction.PA.Rows (varT leT leT_model left right)

set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

private def peak : Build.F (Fin 2) 1 :=
  let atIndex : Build.F (Fin 2) 3 := Build.row left right (varT 1) (varT 2)
  let other : Build.F (Fin 2) 5 := Build.row left right (varT 3) (varT 4)
  let bound : Build.F (Fin 2) 5 := other.imp (leT (varT 4) (varT 2))
  let check : Build.F (Fin 2) 4 := (leT (varT 3) (varT 0)).imp bound.all
  let witness : Build.F (Fin 2) 3 := leT (varT 1) (varT 0) ⊓ (atIndex ⊓ check.all)
  witness.ex.ex

variable (D : BM)

private def AtMaximum (a b n : NatIn D) : Prop :=
  ∃ i ≤ n, ∃ y, beta D a b i y ∧ ∀ j ≤ n, ∀ z, beta D a b j z → z ≤ y

private theorem peak_iff (a b n : NatIn D) :
    peak.Realize ![a,b] ![n] ↔ AtMaximum D a b n := by
  simp only [peak,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
    BoundedFormula.realize_all,BoundedFormula.realize_imp,leT_model,row_iff]
  change (∃ i y, i ≤ n ∧ beta D a b i y ∧
    ∀ j ≤ n, ∀ z, beta D a b j z → z ≤ y) ↔ _
  exact ⟨fun ⟨i,y,hi,h⟩ => ⟨i,hi,y,h⟩,fun ⟨i,hi,y,h⟩ => ⟨i,y,hi,h⟩⟩

theorem beta_max (a b n : NatIn D) :
    ∃ i ≤ n, ∃ y, beta D a b i y ∧ ∀ j ≤ n, ∀ z, beta D a b j z → z ≤ y := by
  refine formula_induction D ![a,b] peak (AtMaximum D a b) (peak_iff D a b) ?_ ?_ n
  · obtain ⟨y,hy⟩ := beta_exists D a b (NatIn.clock D).zero
    refine ⟨_,le_rfl,y,hy,?_⟩
    intro j hj z hz
    have e := le_antisymm hj (NatIn.zero_le j)
    subst j
    exact (beta_unique D hz hy).le
  · rintro k ⟨i,hi,y,hy,bound⟩
    obtain ⟨u,hu⟩ := beta_exists D a b (succ D k)
    have allLe (t : NatIn D) (old : y ≤ t) (new : u ≤ t) :
        ∀ j ≤ succ D k, ∀ z, beta D a b j z → z ≤ t := by
      intro j hj z hz
      rcases lt_or_eq_of_le hj with lt | eq
      · exact (bound j ((lt_succ D _ _).mp lt) z hz).trans old
      · subst j
        exact (beta_unique D hz hu).le.trans new
    rcases le_total y u with h | h
    · exact ⟨_,le_rfl,u,hu,allLe u h le_rfl⟩
    · exact ⟨i,hi.trans ((NatIn.clock D).advance k).le,y,hy,allLe y le_rfl h⟩

end ProofCoding.Internal
