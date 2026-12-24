import ZFF.Equivariance

/-! A family need only be invariant as a collection of forced equality
classes. Its indices may repeat and need no prescribed action. -/

namespace ZFF.Force.System

variable {P : Type} [Site P] (S : System P) {I : Type}

theorem family (k : I → S.HS)
    (h : S.often (fun j =>
      (∀ i, ∃ l, ∀ p, S.bv.eqv (S.move j (k i)) (k l) p) ∧
      (∀ l, ∃ i, ∀ p, S.bv.eqv (S.move j (k i)) (k l) p))) :
    ∃ t : S.HS, ∀ x p, S.bv.mem x t p ↔ Dense p (fun r => ∃ i, S.bv.eqv x (k i) r) := by
  let c := fun _ : I => (Site.top : P)
  have inv : S.invariant c k := by
    apply S.upward h
    intro j hfix p x
    apply Iff.symm
    apply (S.shift j).dense_pres
    intro r
    constructor
    · rintro ⟨l,_,he⟩
      obtain ⟨i,hi⟩ := hfix.2 l
      exact ⟨i, Site.le_top r, (S.eqv_move j x (k i) r).mp
        (S.bv.trans _ _ _ _ he (S.bv.symm _ _ _ (hi _)))⟩
    · rintro ⟨i,_,he⟩
      obtain ⟨l,hl⟩ := hfix.1 i
      exact ⟨l, Site.le_top _, S.bv.trans _ _ _ _ ((S.eqv_move j x (k i) r).mpr he) (hl _)⟩
  refine ⟨S.gather c k inv, fun x p => ?_⟩
  rw [S.mem_gather]
  constructor
  · intro h q hq
    obtain ⟨r,hr,i,_,he⟩ := h q hq
    exact ⟨r,hr,i,he⟩
  · intro h q hq
    obtain ⟨r,hr,i,he⟩ := h q hq
    exact ⟨r,hr,i,Site.le_top r,he⟩

end ZFF.Force.System
