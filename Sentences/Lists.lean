import Sentences.Reify
import ExactMac.ShortListNF
import BoffaF.OriginalNF

/-!
# The six axioms formally prove the fourteen sentences

This is Step 1 of Lemma 11. The six axioms are written as one sentence, and so
are the fourteen sentences. There is a finite refutation of the first together
with the negation of the second.
-/

namespace Sentences
open FirstOrder Language StrictHomogeneity ShortList

/-- u = {x,y}. -/
def Two (E : M → M → Prop) (u x y : M) : Prop := ∀ z, E z u ↔ z = x ∨ z = y

/-- The six axioms. -/
def Six (M : Type) (E : M → M → Prop) : Prop :=
  (∀ x y, (∀ z, E z x ↔ E z y) → x = y) ∧
  (∀ a b, ∃ t, ∀ x, E x t ↔ ¬ (E x a ∧ E x b)) ∧
  (∀ a, ∃ t, ∀ x, E x t ↔ x = a) ∧
  (∀ a, ∃ t, ∀ x, E x t ↔ ∃ y, E y a ∧ E x y) ∧
  (∀ a b, ∃ t, ∀ c, E c t ↔ ∃ x y z r s, Two E c x z ∧ E r a ∧ E s b ∧ Two E r x y ∧ Two E s y z) ∧
  ∃ t, ∀ c, E c t ↔ ∃ x y z, Two E c x y ∧ E z x ∧ E z y

theorem rTwo : Rp 3 fun _ E v => Two E (v 0) (v 1) (v 2) := by unfold Two; rp
theorem rSix : Rp 0 fun M E _ => Six M E := by unfold Six; rp [Rp.a3 rTwo]
theorem rSg : Rp 2 fun _ E v => Sg E (v 0) (v 1) := by unfold Sg; rp
theorem rPr : Rp 3 fun _ E v => Pr E (v 0) (v 1) (v 2) := by unfold Pr; rp [Rp.a2 rSg]
theorem rVal : Rp 3 fun _ E v => Val E (v 0) (v 1) (v 2) := by unfold Val; rp [Rp.a3 rPr]
theorem rUpd : Rp 4 fun _ E v => Upd E (v 0) (v 1) (v 2) (v 3) := by unfold Upd; rp [Rp.a3 rPr]

theorem rList : Rp 0 fun _ E _ => FinList E := by
  refine Rp.congr (P := fun M E _ =>
    (∀ x y, (∀ z, E z x ↔ E z y) → x = y) ∧ (∃ X, ∀ z, ¬ E z X) ∧
    (∀ x y, ∃ u, ∀ w, E w u ↔ w = x ∨ w = y) ∧ (∀ x y, ∃ p, Pr E p x y) ∧
    (∀ a c y, ∃ b, Upd E b a c y) ∧ (∀ s t, ∃ X, ∀ a, E a X ↔ (E a s → E a t)) ∧
    (∀ c d, ∃ X, ∀ a, E a X ↔ ∃ y, Val E a c y ∧ Val E a d y) ∧
    (∃ X, ∀ p, E p X ↔ ∃ x y u, Sg E u x ∧ E x y ∧ Pr E p u y) ∧
    (∀ e, ∃ X, ∀ p, E p X ↔
      ∃ u v q u' v', Pr E q u v ∧ E q e ∧ Sg E u' u ∧ Sg E v' v ∧ Pr E p u' v') ∧
    (∀ e c d, ∃ X, ∀ a, E a X ↔ ∃ u v p, Val E a c u ∧ Val E a d v ∧ Pr E p u v ∧ E p e) ∧
    (∀ k, ∃ X, ∀ z, E z X ↔ ∃ u, E u k ∧ Sg E z u) ∧
    (∀ k s c, ∃ X, ∀ a, E a X ↔ ∀ y, E y k → ∀ b, Upd E b a c y → E b s) ∧
    (∀ a c s, ∃ X, ∀ y, E y X ↔ ∃ b, Upd E b a c y ∧ E b s) ∧
    ∀ s, ∃ X, ∀ x, E x X ↔ ∃ u, Sg E u x ∧ E u s) ?_ fun M E _ => ?_
  · rp [Rp.a2 rSg, Rp.a3 rPr, Rp.a3 rVal, Rp.a4 rUpd]
  · exact ⟨fun ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,n⟩ => ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,n⟩,
      fun ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,n⟩ => ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,n⟩⟩

theorem list_of_six {M : Type} {E : M → M → Prop} (h : Six M E) : FinList E := by
  obtain ⟨e, a, b, c, d, f⟩ := h
  choose f1 h1 using a; choose f2 h2 using b; choose f3 h3 using c; choose f4 h4 using d
  obtain ⟨o, ho⟩ := f
  letI : ExactMac.Typed.Gnd := ⟨⟨M, ⟨E, f1, h1, f2, h2, f3, h3, f4, h4, o, ho⟩, e⟩⟩
  exact ShortList.finList

/-- The six axioms prove the fourteen sentences. -/
theorem six_prove_list : ∃ six list, Says six Six ∧ Says list (fun _ E => FinList E) ∧
    Proves {WeakBoffa.nfFormula six} list := by
  obtain ⟨six, h⟩ := sentence rSix
  obtain ⟨list, k⟩ := sentence rList
  refine ⟨six, list, h, k, proves_of_true fun D _ _ hD => (k D _).mpr (list_of_six ?_)⟩
  exact (h D _).mp ((SemanticTests.sentence D six).mp ((Theory.model_singleton_iff).mp hD))
end Sentences
