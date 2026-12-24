import ExactMac.Equiconsistent

/-!
# The axioms written out

Each theory is stated here using only membership (written E x y for x ∈ y),
equality and logic. The theorems say that the structures satisfying the
formal theories are exactly the structures with these properties.
-/

namespace Axioms
open StrictHomogeneity StrictHomogeneity.BoundedBoffa FirstOrder Language

variable {M : Type}

/-- H is a subhierarchy, with every abbreviation expanded except ⊆ and ⊊. -/
def Hierarchy (E : M → M → Prop) (H : M) : Prop :=
  let sub := fun a b => ∀ x, E x a → E x b
  let psub := fun a b => sub a b ∧ ¬ sub b a
  (∃ r, E r H ∧ ∀ x, ¬ E x r) ∧
  (∀ a, E a H → ∀ b, E b H → sub a b ∨ sub b a) ∧
  (∀ A, sub A H → (∃ a, E a A) → ∃ r, E r A ∧ ∀ s, E s A → sub r s) ∧
  (∀ a, E a H → ∀ b, E b H →
    (psub a b ∧ ∀ s, E s H → psub a s → sub b s) → ∀ z, E z b ↔ sub z a) ∧
  (∀ A, sub A H → (∀ a, E a A → ∃ b, E b A ∧ psub a b) →
    ∃ r, E r H ∧ ∀ u, E u r ↔ ∃ v, E v A ∧ E u v)

theorem hierarchy_iff (E : M → M → Prop) (H : M) :
    MacLane.Subhierarchy E H ↔ Hierarchy E H := by
  have l : MacLane.LinearStages E H ↔ ∀ a, E a H → ∀ b, E b H →
      (∀ x, E x a → E x b) ∨ (∀ x, E x b → E x a) :=
    forall₄_congr fun _ _ _ _ => or_iff_not_imp_left.symm
  exact and_congr Iff.rfl (and_congr l Iff.rfl)

/-- All axioms of Mac. -/
def MacProps (E : M → M → Prop) : Prop :=
  (∀ a b, (∀ u, E u a ↔ E u b) → a = b) ∧
  (∃ a, ∀ x, ¬ E x a) ∧
  (∀ a b, ∃ c, ∀ x, E x c ↔ x = a ∨ x = b) ∧
  (∀ a, ∃ b, ∀ u, E u b ↔ ∃ v, E v a ∧ E u v) ∧
  (∀ a, ∃ p, ∀ z, E z p ↔ ∀ u, E u z → E u a) ∧
  (∃ a, (∃ e, (∀ x, ¬ E x e) ∧ E e a) ∧
    ∀ x, E x a → ∃ y, E y a ∧ ∀ z, E z y ↔ E z x ∨ z = x) ∧
  (∀ a, (∃ x, E x a) → ∃ y, E y a ∧ ∀ z, E z y → ¬ E z a) ∧
  (∀ a, ∃ t, (∀ x, E x a → E x t) ∧ ∀ z, E z t → ∀ x, E x z → E x t) ∧
  (∀ n (φ : Fml Empty (n+1)), Delta0 φ → ∀ a (p : Fin n → M),
    ∃ b, ∀ x, E x b ↔ E x a ∧ φ.eval E Empty.elim (Fin.snoc p x)) ∧
  (∀ x, ∃ r, (∃ H, Hierarchy E H ∧ E r H) ∧ ∀ u, E u x → E u r)

theorem macProps_iff (E : M → M → Prop) : MacLane.BaseProperties E ↔ MacProps E := by
  have hr : MacLane.RankAxiom E ↔
      ∀ x, ∃ r, (∃ H, Hierarchy E H ∧ E r H) ∧ ∀ u, E u x → E u r :=
    forall_congr' fun _ => exists_congr fun _ =>
      and_congr (exists_congr fun H => and_congr (hierarchy_iff E H) Iff.rfl) Iff.rfl
  constructor
  · intro h
    exact ⟨h.ext, h.empty, h.pair, h.union, h.power, h.infinity, h.foundation,
      h.transitive, h.separation, hr.mp h.rank⟩
  · rintro ⟨a,b,c,d,e,f,g,h,i,j⟩
    exact ⟨a,b,c,d,e,f,g,h,i,hr.mpr j⟩

theorem mac (D : Type) [WeakBoffa.NFLanguage.Structure D] :
    D ⊨ ExactMac.Mac ↔ MacProps (SemanticTests.R D) :=
  (ExactMac.exact_mac D).trans (macProps_iff _)

/-- D, CD, I, Surj, U, UC, UIRS in this order. -/
def FProps (E : M → M → Prop) (S : M) (F : M → M → Prop) : Prop :=
  let sub := fun a b => ∀ x, E x a → E x b
  let pair := fun p a b => ∀ x, E x p ↔ x = a ∨ x = b
  (∀ x, (∃ y, F x y) ↔ E x S) ∧
  (∀ x y, F x y → sub y S) ∧
  (∀ x y u v, F x y → F u v → (x = u ↔ y = v)) ∧
  (∀ y, sub y S → ∃ x, F x y) ∧
  (∀ A, sub A S → ∃ B, ∀ z, E z B ↔ ∃ a y, E a A ∧ F a y ∧ E z y) ∧
  (∀ A D, sub A S → sub D S → ∃ C, ∀ c, E c C ↔
    ∃ a b u v w, E a A ∧ E b D ∧ F a u ∧ F b v ∧ F c w ∧
      ∃ x y z, pair u x y ∧ pair v y z ∧ pair w x z) ∧
  (∃ J, ∀ c, E c J ↔ ∃ w a b, F c w ∧ pair w a b ∧
    ∃ u v, F a u ∧ F b v ∧ ∃ t, E t u ∧ E t v)

theorem fProps_iff (E : M → M → Prop) (S : M) (F : M → M → Prop) :
    ExactMac.Seven E S F ↔ FProps E S F :=
  ⟨fun h => ⟨h.D,h.CD,h.I,h.Surj,h.U,h.UC,h.UIRS⟩,
   fun ⟨a,b,c,d,e,f,g⟩ => ⟨a,b,c,d,e,f,g⟩⟩

theorem macF (D : Type) [(BoffaF.FO.L true).Structure D] :
    D ⊨ ExactMac.MacF ↔ MacProps (BoffaF.FO.elem true D) ∧
      FProps (BoffaF.FO.elem true D) (BoffaF.FO.points D) (BoffaF.FO.imageRel D) :=
  (ExactMac.exact_macF D).trans (and_congr (macProps_iff _) (fProps_iff _ _ _))

/-- Extensionality and comprehension for every stratified formula, with
parameters. A stratification gives integers to free and bound variables. -/
def NFProps (E : M → M → Prop) : Prop :=
  (∀ a b, (∀ u, E u a ↔ E u b) → a = b) ∧
  (∀ n (φ : Fml Empty (n+1)), (∃ ρ, Typed none φ ρ) → ∀ p : Fin n → M,
    ∃ a, ∀ x, E x a ↔ φ.eval E Empty.elim (Fin.snoc p x))

theorem nf (D : Type) [WeakBoffa.NFLanguage.Structure D] :
    D ⊨ WeakBoffa.NFTheory ↔ NFProps (SemanticTests.R D) := by
  rw [Theory.model_iff]
  constructor
  · intro h
    have k : ∀ σ, WeakBoffa.NFAxiom σ → σ.eval (SemanticTests.R D) Empty.elim Fin.elim0 :=
      fun σ hs => (SemanticTests.sentence D σ).mp (h _ ⟨σ,hs,rfl⟩)
    exact ⟨(eval_extensionality _).mp (k _ .ext), fun n φ hφ p =>
      (WeakBoffa.eval_compOpen _ φ p).mp ((eval_closeAll _).mp (k _ (.comp φ hφ)) p)⟩
  · rintro ⟨he, hc⟩ _ ⟨σ,hs,rfl⟩
    refine (SemanticTests.sentence D σ).mpr ?_
    cases hs with
    | ext => exact (eval_extensionality _).mpr he
    | comp φ hφ => exact (eval_closeAll _).mpr fun w =>
        (WeakBoffa.eval_compOpen _ φ w).mpr (hc _ φ hφ w)

/-! Small tests of the two syntactic conditions. -/

/-- x = x is stratified, so NF has a universal set. -/
example : ∃ ρ, Typed none (.equal (.var 0) (.var 0) : Fml Empty 1) ρ := ⟨fun _ => 0, rfl⟩
/-- x ∉ x is not stratified. -/
example : ¬ ∃ ρ, Typed none (Fml.neg (.mem (.var 0) (.var 0)) : Fml Empty 1) ρ := by
  rintro ⟨ρ, h, _⟩
  have h : ρ 0 = ρ 0 + 1 := h
  omega
/-- An unguarded quantifier is not bounded. -/
example : ¬ Delta0 (.all (.mem (.var 1) (.var 0)) : Fml Empty 1) := by
  intro h; cases h
end Axioms
#print axioms Axioms.mac
#print axioms Axioms.macF
#print axioms Axioms.nf
