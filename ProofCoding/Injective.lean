import ProofCoding.Num

/-!
# Uniqueness of the numerical parsing

In row s = x+y the number for (x,y) lies between s²+1 and s²+s+1.
Different rows are disjoint. In particular the list terminator 0 can
never be parsed as a pair.
-/

namespace ProofCoding

theorem join_pos (x y : ℕ) : 0 < join x y := Nat.succ_pos _

@[simp] theorem join_ne_zero (x y : ℕ) : join x y ≠ 0 :=
  (join_pos x y).ne'

@[simp] theorem zero_ne_join (x y : ℕ) : 0 ≠ join x y :=
  (join_pos x y).ne

theorem left_lt_join (x y : ℕ) : x < join x y := by
  unfold join
  omega

theorem right_lt_join (x y : ℕ) : y < join x y := by
  unfold join
  by_cases h : 0 < x+y
  · have hs := Nat.le_mul_of_pos_left (x+y) h
    omega
  · omega

private theorem join_row_lt {x y u v : ℕ} (h : x+y < u+v) : join x y < join u v := by
  have le : x+y+1 ≤ u+v := h
  unfold join
  nlinarith [Nat.mul_le_mul le le]

@[simp] theorem join_eq_join {x y u v : ℕ} : join x y = join u v ↔ x = u ∧ y = v := by
  constructor
  · intro h
    have row : x+y = u+v := by
      rcases lt_trichotomy (x+y) (u+v) with lt | eq | gt
      · exact ((join_row_lt lt).ne h).elim
      · exact eq
      · exact ((join_row_lt gt).ne h.symm).elim
    unfold join at h
    rw [row] at h
    omega
  · rintro ⟨rfl,rfl⟩
    rfl

namespace Num

@[simp] theorem tup_nil : tup [] = 0 := rfl
@[simp] theorem tup_cons (x : ℕ) (xs : List ℕ) : tup (x :: xs) = join x (tup xs) := rfl

theorem tup_injective : Function.Injective tup := by
  intro xs
  induction xs with
  | nil =>
    intro ys h
    cases ys with
    | nil => rfl
    | cons x xs => exact (zero_ne_join x (tup xs) h).elim
  | cons x xs ih =>
    intro ys h
    cases ys with
    | nil => exact (join_ne_zero x (tup xs) h).elim
    | cons y ys =>
      rw [tup_cons,tup_cons,join_eq_join] at h
      rw [h.1,ih h.2]

@[simp] theorem tup_eq_tup {xs ys : List ℕ} : tup xs = tup ys ↔ xs = ys :=
  tup_injective.eq_iff

@[simp] theorem tag_eq_tag {i j : ℕ} {xs ys : List ℕ} :
    tag i xs = tag j ys ↔ i = j ∧ xs = ys :=
  join_eq_join.trans (and_congr Iff.rfl tup_eq_tup)

@[simp] theorem tag_ne_zero (i : ℕ) (xs : List ℕ) : tag i xs ≠ 0 :=
  join_ne_zero _ _

@[simp] theorem zero_ne_tag (i : ℕ) (xs : List ℕ) : 0 ≠ tag i xs :=
  zero_ne_join _ _

theorem member_lt_tup {x : ℕ} {xs : List ℕ} (h : x ∈ xs) : x < tup xs := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    rw [tup_cons]
    rcases List.mem_cons.mp h with rfl | h'
    · exact left_lt_join _ _
    · exact (ih h').trans (right_lt_join _ _)

theorem member_lt_tag {x : ℕ} {xs : List ℕ} (i : ℕ) (h : x ∈ xs) : x < tag i xs :=
  (member_lt_tup h).trans (right_lt_join _ _)

/-- Outside the image the parser uses a default. The subsequent
equations are for inputs built by the numerical constructors. -/
noncomputable def parse (z : ℕ) : ℕ × List ℕ := by
  classical
  exact if h : ∃ p : ℕ × List ℕ, tag p.1 p.2 = z then h.choose else (0,[])

@[simp] theorem parse_tag (i : ℕ) (xs : List ℕ) : parse (tag i xs) = (i,xs) := by
  classical
  have h : ∃ p : ℕ × List ℕ, tag p.1 p.2 = tag i xs := ⟨(i,xs),rfl⟩
  unfold parse
  rw [dif_pos h]
  exact Prod.ext (tag_eq_tag.mp h.choose_spec).1 (tag_eq_tag.mp h.choose_spec).2

theorem parse_smaller (z : ℕ) {x : ℕ} (h : x ∈ (parse z).2) : x < z := by
  classical
  unfold parse at h
  split at h
  · rename_i p
    have lt := member_lt_tag p.choose.1 h
    exact lt.trans_eq p.choose_spec
  · simp at h

noncomputable def splitPair (z : ℕ) : ℕ × ℕ := by
  classical
  exact if h : ∃ p : ℕ × ℕ, join p.1 p.2 = z then h.choose else (0,0)

@[simp] theorem splitPair_join (x y : ℕ) : splitPair (join x y) = (x,y) := by
  classical
  have h : ∃ p : ℕ × ℕ, join p.1 p.2 = join x y := ⟨(x,y),rfl⟩
  unfold splitPair
  rw [dif_pos h]
  exact Prod.ext (join_eq_join.mp h.choose_spec).1 (join_eq_join.mp h.choose_spec).2

end Num
end ProofCoding
