import BoffaF.FullNF
import BoffaF.Stratified
import BoffaF.Separation
import TransferTests

namespace BoffaF
open StrictHomogeneity StrictHomogeneity.CoherentTagged StrictHomogeneity.WeakBoffa
open FirstOrder Language

namespace Schema
open FiveAxiomBasis
variable {A : Type} {R : A → A → Prop}
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

def pairF {k : ℕ} (a b p : Fin k) : Fml Empty k :=
  .all (.iff' (.mem (.var (Fin.last k)) (.var p.castSucc))
    (.imp (.neg (.equal (.var (Fin.last k)) (.var a.castSucc)))
      (.equal (.var (Fin.last k)) (.var b.castSucc))))

theorem pair_eval {k : ℕ} (a b p : Fin k) (w : Fin k → A) :
    (pairF a b p).eval R Empty.elim w ↔
      ∀ z, R z (w p) ↔ z = w a ∨ z = w b := by
  simp only [pairF, Fml.eval, Fml.eval_iff', Fml.eval_neg, Atom.eval,
    Fin.snoc_last, Fin.snoc_castSucc]
  apply forall_congr'
  intro z
  tauto

theorem pair_typed {k : ℕ} {a b p : Fin k} {τ : Fin k → ℤ}
    (h : τ a = τ b) (g : τ p = τ a + 1) : Typed none (pairF a b p) τ := by
  refine ⟨τ a,trivial,Fml.typed_iff' ?_ ⟨Fml.typed_neg ?_,?_⟩⟩
  · simpa only [Typed, Atom.level_var, Fin.snoc_castSucc, Fin.snoc_last] using g
  · simp only [Typed, Atom.level_var, Fin.snoc_castSucc, Fin.snoc_last]
  · simpa only [Typed, Atom.level_var, Fin.snoc_castSucc, Fin.snoc_last] using h

def strokeF : Fml Empty 3 :=
  .neg (.conj (.mem (.var 2) (.var 0)) (.mem (.var 2) (.var 1)))

def unionF : Fml Empty 2 :=
  .ex (.conj (.mem (.var 2) (.var 0)) (.mem (.var 1) (.var 2)))

/-- Slots in order are R, S, y, a, b, c, r and s. -/
def compBody : Fml Empty 8 :=
  .conj (pairF 3 5 2)
    (.conj (.mem (.var 6) (.var 0))
      (.conj (.mem (.var 7) (.var 1))
        (.conj (pairF 3 4 6) (pairF 4 5 7))))

def compF : Fml Empty 3 := compBody.ex.ex.ex.ex.ex

def overlapBody : Fml Empty 4 :=
  .conj (pairF 1 2 0)
    (.conj (.mem (.var 3) (.var 1)) (.mem (.var 3) (.var 2)))

def overlapF : Fml Empty 1 := overlapBody.ex.ex.ex

theorem stroke_type : Typed none strokeF ![1,1,0] := by
  apply Fml.typed_neg
  apply Fml.typed_conj <;> simp [Typed]

theorem union_type : Typed none unionF ![2,0] := by
  apply Fml.typed_ex (cap := none) (t := 1) trivial
  apply Fml.typed_conj <;> simp [Typed, Fin.snoc]

theorem comp_type : Typed none compF ![2,2,1] := by
  unfold compF compBody
  apply Fml.typed_ex (cap := none) (t := 0) trivial
  apply Fml.typed_ex (cap := none) (t := 0) trivial
  apply Fml.typed_ex (cap := none) (t := 0) trivial
  apply Fml.typed_ex (cap := none) (t := 1) trivial
  apply Fml.typed_ex (cap := none) (t := 1) trivial
  refine Fml.typed_conj (pair_typed ?_ ?_) (Fml.typed_conj ?_
    (Fml.typed_conj ?_ (Fml.typed_conj (pair_typed ?_ ?_) (pair_typed ?_ ?_))))
  all_goals rfl

theorem overlap_type : Typed none overlapF ![2] := by
  unfold overlapF overlapBody
  apply Fml.typed_ex (cap := none) (t := 1) trivial
  apply Fml.typed_ex (cap := none) (t := 1) trivial
  apply Fml.typed_ex (cap := none) (t := 0) trivial
  refine Fml.typed_conj (pair_typed ?_ ?_) (Fml.typed_conj ?_ ?_)
  all_goals rfl

/-- A model of NF satisfies the six axioms, with the same membership relation. -/
theorem basis_on (H : NFModel R) : ∃ N : Basis A, N.mem = R := by
  classical
  have st (a b : A) : ∃ t, ∀ y, R y t ↔ ¬ (R y a ∧ R y b) := by
    obtain ⟨t,ht⟩ := H.comprehension 2 strokeF ⟨_,stroke_type⟩ ![a,b]
    exact ⟨t,fun y => (ht y).trans (by
      simp only [strokeF,Fml.eval_neg,Fml.eval_conj] <;> exact Iff.rfl)⟩
  have si (a : A) : ∃ t, ∀ y, R y t ↔ y = a :=
    H.comprehension 1 (.equal (.var 1) (.var 0)) ⟨fun _ => 0,rfl⟩ ![a]
  have un (a : A) : ∃ t, ∀ y, R y t ↔ ∃ z, R z a ∧ R y z := by
    obtain ⟨t,ht⟩ := H.comprehension 1 unionF ⟨_,union_type⟩ ![a]
    refine ⟨t,fun y => (ht y).trans ?_⟩
    simp only [unionF,Fml.eval_ex,Fml.eval_conj] <;> exact Iff.rfl
  have co (a b : A) : ∃ t, ∀ y, R y t ↔
      ∃ x z w r s, (∀ u, R u y ↔ u = x ∨ u = w) ∧ R r a ∧ R s b ∧
        (∀ u, R u r ↔ u = x ∨ u = z) ∧ (∀ u, R u s ↔ u = z ∨ u = w) := by
    obtain ⟨t,ht⟩ := H.comprehension 2 compF ⟨_,comp_type⟩ ![a,b]
    refine ⟨t,fun y => (ht y).trans ?_⟩
    simp only [compF,compBody,Fml.eval_ex,Fml.eval_conj,pair_eval] <;> exact Iff.rfl
  have ov : ∃ t, ∀ y, R y t ↔ ∃ a b c, (∀ u, R u y ↔ u = a ∨ u = b) ∧
      R c a ∧ R c b := by
    obtain ⟨t,ht⟩ := H.comprehension 0 overlapF ⟨_,overlap_type⟩ Fin.elim0
    refine ⟨t,fun y => (ht y).trans ?_⟩
    simp only [overlapF,overlapBody,Fml.eval_ex,Fml.eval_conj,pair_eval] <;> exact Iff.rfl
  choose f hf using st
  choose g hg using si
  choose u hu using un
  choose r hr using co
  obtain ⟨j,hj⟩ := ov
  let N : Basis A := ⟨R, f, hf, g, hg, u, hu, r, hr, j, hj⟩
  exact ⟨N,rfl⟩

theorem basis_exists (H : NFModel R) : HasNF := by
  obtain ⟨N,rfl⟩ := basis_on H
  exact ⟨A,N,H.extensionality⟩

end Schema

theorem original_iff : Ground.Consistent WeakBoffa.NFTheory ↔ HasNF := by
  rw [MacLane.target_consistency_iff]
  constructor
  · rintro ⟨D⟩
    have hd : D ⊨ WeakBoffa.NFTheory := inferInstance
    obtain ⟨he,hc⟩ := (SemanticTests.exact_target D).mp hd
    exact Schema.basis_exists (R := SemanticTests.R D) ⟨inferInstance,he,hc⟩
  · rintro ⟨A,N,he⟩
    let M : NF := ⟨A,N,he⟩
    exact WeakBoffa.nf_satisfiable M.full

end BoffaF
