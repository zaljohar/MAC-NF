import PAProof.Base
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.Ring.Canonical
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # N is an ordered semiring, with a pairing function -/

namespace PAProof
variable [G : Gnd]

theorem dv (i : ℕ) : Tm fun v : ℕ → N => v i := .var i
/-- Induction for an equation between terms. -/
theorem ind_eq {s t : N → N} (hs : Tm fun v => s (v 0)) (ht : Tm fun v => t (v 0)) (h0 : s 0 = t 0)
    (h : ∀ n, s n = t n → s (S n) = t (S n)) (n : N) : s n = t n :=
  induct (P := fun n => s n = t n) (.eq hs ht) h0 h n

theorem add_assoc' (x y z : N) : x + y + z = x + (y + z) :=
  ind_eq (s := fun z => x + y + z) (t := fun z => x + (y + z)) (.add (.const _) (.var 0))
    (.add (.const _) (.add (.const _) (.var 0))) (by simp only [add_z]) (fun n h => by simp only [add_S, h]) z
theorem z_add (x : N) : 0 + x = x :=
  ind_eq (s := fun x => 0 + x) (t := fun x => x) (.add (.const _) (.var 0)) (.var 0) (add_z _)
    (fun n h => by simp only [add_S, h]) x
theorem S_add (x y : N) : S x + y = S (x + y) :=
  ind_eq (s := fun y => S x + y) (t := fun y => S (x + y)) (.add (.const _) (.var 0))
    (.succ (.add (.const _) (.var 0))) (by simp only [add_z]) (fun n h => by simp only [add_S, h]) y
theorem add_comm' (x y : N) : x + y = y + x :=
  ind_eq (s := fun y => x + y) (t := fun y => y + x) (.add (.const _) (.var 0))
    (.add (.var 0) (.const _)) (by simp only [add_z, z_add]) (fun n h => by simp only [add_S, S_add, h]) y
theorem z_mul (x : N) : 0 * x = 0 :=
  ind_eq (s := fun x => 0 * x) (t := fun _ => 0) (.mul (.const _) (.var 0)) (.const _) (mul_z _)
    (fun n h => by simp only [mul_S, h, add_z]) x
theorem S_mul (x y : N) : S x * y = x * y + y :=
  ind_eq (s := fun y => S x * y) (t := fun y => x * y + y) (.mul (.const _) (.var 0))
    (.add (.mul (.const _) (.var 0)) (.var 0)) (by simp only [mul_z, add_z]) (fun n h => by
      simp only [mul_S, h, add_S]; rw [add_assoc', add_assoc', add_comm' n x]) y
theorem mul_comm' (x y : N) : x * y = y * x :=
  ind_eq (s := fun y => x * y) (t := fun y => y * x) (.mul (.const _) (.var 0))
    (.mul (.var 0) (.const _)) (by simp only [mul_z, z_mul]) (fun n h => by simp only [mul_S, S_mul, h]) y
theorem mul_add' (x y z : N) : x * (y + z) = x * y + x * z :=
  ind_eq (s := fun z => x * (y + z)) (t := fun z => x * y + x * z)
    (.mul (.const _) (.add (.const _) (.var 0))) (.add (.const _) (.mul (.const _) (.var 0)))
    (by simp only [mul_z, add_z]) (fun n h => by simp only [mul_S, h, add_S, add_assoc']) z
theorem mul_assoc' (x y z : N) : x * y * z = x * (y * z) :=
  ind_eq (s := fun z => x * y * z) (t := fun z => x * (y * z)) (.mul (.const _) (.var 0))
    (.mul (.const _) (.mul (.const _) (.var 0))) (by simp only [mul_z])
    (fun n h => by simp only [mul_S, h, mul_add']) z
theorem mul_one' (x : N) : x * 1 = x := by rw [one_def, mul_S, mul_z, z_add]

noncomputable instance instSemi : CommSemiring N where
  add_assoc := add_assoc'
  zero_add := z_add
  add_zero := add_z
  add_comm := add_comm'
  mul_assoc := mul_assoc'
  one_mul x := by rw [mul_comm', mul_one']
  mul_one := mul_one'
  mul_comm := mul_comm'
  zero_mul := z_mul
  mul_zero := mul_z
  left_distrib := mul_add'
  right_distrib x y z := by rw [mul_comm', mul_add', mul_comm' z x, mul_comm' z y]
  nsmul := nsmulRec
  npow := npowRec

theorem S_eq (x : N) : S x = x + 1 := by rw [one_def, add_S, add_z]
theorem cases (x : N) : x = 0 ∨ ∃ y, x = y + 1 := by
  refine induct (P := fun x => x = 0 ∨ ∃ y, x = y + 1) ?_ (.inl rfl) (fun n _ => .inr ⟨n, S_eq n⟩) x
  exact (D.not ((D.eq (.var 0) (.const 0)).not.and (D.ex 1 (P := fun v => v 0 = v 1 + 1)
    (.eq (.var 0) (.add (.var 1) (.const 1)))).not)).congr fun v => by
      simp only [Function.update_self, Function.update_of_ne (show (0:ℕ) ≠ 1 by decide)]; tauto
theorem add_right_cancel' {x y z : N} (h : x + z = y + z) : x = y := by
  refine induct (P := fun z => x + z = y + z → x = y) (.imp (.eq (.add (.const _) (.var 0))
    (.add (.const _) (.var 0))) (.const _)) (by simp) (fun n ih h => ih (S_inj ?_)) z h
  rwa [add_S, add_S] at h
theorem add_eq_zero' {x y : N} (h : x + y = 0) : y = 0 := by
  rcases cases y with rfl | ⟨z, rfl⟩
  · rfl
  · rw [← add_assoc, ← S_eq] at h; exact (S_ne _ h).elim

instance : LE N := ⟨fun x y => ∃ d, x + d = y⟩
theorem le_def {x y : N} : x ≤ y ↔ ∃ d, x + d = y := Iff.rfl
theorem le_total' (x y : N) : x ≤ y ∨ y ≤ x := by
  refine induct (P := fun x => (∃ d, x + d = y) ∨ (∃ d, y + d = x)) ?_ (.inl ⟨y, zero_add _⟩) ?_ x
  · exact ((D.ex 1 (P := fun v => v 0 + v 1 = y) (.eq (.add (.var 0) (.var 1)) (.const _))).not.imp
      (D.ex 1 (P := fun v => y + v 1 = v 0) (.eq (.add (.const _) (.var 1)) (.var 0)))).congr fun v => by
        simp only [Function.update_self, Function.update_of_ne (show (0:ℕ) ≠ 1 by decide)]; tauto
  · rintro n (⟨d, rfl⟩ | ⟨d, rfl⟩)
    · rcases cases d with rfl | ⟨e, rfl⟩
      · exact .inr ⟨1, by rw [S_eq]; ring⟩
      · exact .inl ⟨e, by rw [S_eq]; ring⟩
    · exact .inr ⟨d + 1, by rw [S_eq]; ring⟩

noncomputable instance instOrd : LinearOrder N where
  le_refl x := ⟨0, add_zero x⟩
  le_trans := by rintro x _ _ ⟨d, rfl⟩ ⟨e, rfl⟩; exact ⟨d + e, (add_assoc _ _ _).symm⟩
  le_antisymm := by
    rintro x _ ⟨d, rfl⟩ ⟨e, h⟩
    have : d + e = 0 := add_right_cancel' (z := x) (by rw [zero_add, add_comm, ← add_assoc, h])
    rw [add_eq_zero' (x := e) (y := d) (by rw [add_comm, this]), add_zero]
  le_total := le_total'
  toDecidableLE := Classical.decRel _

theorem zero_le' (x : N) : 0 ≤ x := ⟨x, zero_add x⟩
theorem lt_iff {x y : N} : x < y ↔ x + 1 ≤ y := by
  constructor
  · intro h
    obtain ⟨d, rfl⟩ := h.le
    rcases cases d with rfl | ⟨e, rfl⟩
    · rw [add_zero] at h; exact (lt_irrefl _ h).elim
    · exact ⟨e, by ring⟩
  · rintro ⟨d, rfl⟩
    refine lt_of_le_of_ne ⟨1 + d, by ring⟩ fun h => ?_
    have : 0 = 1 + d := add_right_cancel' (z := x) (by rw [zero_add]; nth_rw 1 [h]; ring)
    exact S_ne d (by rw [S_eq, this]; ring)
theorem lt_succ {x y : N} : x < y + 1 ↔ x ≤ y := by
  rw [lt_iff]
  exact ⟨fun ⟨d, h⟩ => ⟨d, add_right_cancel' (z := 1) (by rw [← h]; ring)⟩, fun ⟨d, h⟩ => ⟨d, by rw [← h]; ring⟩⟩

instance : IsOrderedCancelAddMonoid N where
  add_le_add_left := by rintro x _ ⟨d, rfl⟩ z; exact ⟨d, by ring⟩
  le_of_add_le_add_left := by
    rintro x y z ⟨d, h⟩; exact ⟨d, add_right_cancel' (z := x) (by rw [add_comm z x, ← h]; ring)⟩
instance : IsStrictOrderedRing N where
  zero_le_one := ⟨1, zero_add _⟩
  exists_pair_ne := ⟨0, 1, fun h => S_ne 0 h.symm⟩
  mul_lt_mul_of_pos_left := by
    intro x hx y z h
    rw [lt_iff] at *
    obtain ⟨d, rfl⟩ := h; obtain ⟨e, rfl⟩ := hx
    exact ⟨d + e * (1 + d), by ring⟩
  mul_lt_mul_of_pos_right := by
    intro x hx y z h
    rw [lt_iff] at *
    obtain ⟨d, rfl⟩ := h; obtain ⟨e, rfl⟩ := hx
    exact ⟨d + e * (1 + d), by ring⟩
instance : CanonicallyOrderedAdd N where
  exists_add_of_le := fun ⟨d, h⟩ => ⟨d, h.symm⟩
  le_add_self := fun a b => ⟨b, by ring⟩
  le_self_add := fun a b => ⟨b, rfl⟩

/-! ## Pairs -/

/-- The code of (x,y). -/
def pr (x y : N) : N := (x + y) * (x + y) + x + 1
theorem pr_ne (x y : N) : pr x y ≠ 0 := by
  have := zero_le' ((x + y) * (x + y) + x); unfold pr; intro h
  exact absurd (lt_succ.mpr this) (by rw [h]; exact lt_irrefl _)
theorem pr_inj {x y x' y' : N} (h : pr x y = pr x' y') : x = x' ∧ y = y' := by
  unfold pr at h
  have h : (x + y) * (x + y) + x = (x' + y') * (x' + y') + x' := add_right_cancel' h
  have key : ∀ {x y x' y' : N}, (x + y) * (x + y) + x = (x' + y') * (x' + y') + x' → ¬ x + y < x' + y' := by
    intro x y x' y' h l
    rw [lt_iff] at l
    have := mul_le_mul l l (zero_le' _) (le_trans (zero_le' _) l)
    have e : (x + y + 1) * (x + y + 1) = (x + y) * (x + y) + x + (x + y + y + 1) := by ring
    rw [e, h] at this
    refine absurd this (not_le.mpr (lt_iff.mpr ⟨x' + (x + y + y), by ring⟩))
  have e : x + y = x' + y' := le_antisymm (not_lt.mp (key h.symm)) (not_lt.mp (key h))
  rw [e] at h
  have := add_left_cancel h
  subst this
  exact ⟨rfl, add_left_cancel e⟩
theorem lt_pr_left (x y : N) : x < pr x y := lt_succ.mpr (le_add_of_nonneg_left (zero_le' _))
theorem lt_pr_right (x y : N) : y < pr x y := by
  refine lt_succ.mpr ?_
  rcases cases y with rfl | ⟨z, rfl⟩
  · exact zero_le' _
  · exact ⟨x * x + z * z + x * z + x * z + x + x + x + z, by ring⟩
end PAProof
