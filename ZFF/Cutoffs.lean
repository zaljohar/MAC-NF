import ZFF.Palette
namespace ZFF.Ray

def low (b c : Nat) (i : Nat) : Nat :=
  if i ≤ b then 0 else if i ≤ c then 1 else 2

def highCut (b c d : Nat) (i : Nat) : Nat :=
  if i ≤ b then 0 else if i ≤ c then 1 else if i ≤ d then 2 else 3

theorem cut_zero (b c d i : Nat) : highCut b c d i = 0 ↔ i ≤ b := by
  unfold highCut
  (repeat' split) <;> omega

theorem cut_next {b c d : Nat} (bc : b < c) :
    (fun i => highCut b c d i - 1) = low c d := by
  funext i
  unfold highCut low
  (repeat' split) <;> omega

/-- On rays past d, only positive levels are paired. -/
def slide (d : Nat) (x y : Color) : Prop :=
  (ray x ≤ d ∧ x = y) ∨
  (d < ray x ∧ 0 < level x ∧ y = .high (ray x) (level x))

theorem slide_unique {d : Nat} {x y z : Color} (p : slide d x y) (q : slide d x z) :
    y = z := by
  rcases p with ⟨_,rfl⟩ | ⟨_,_,rfl⟩ <;> rcases q with ⟨_,rfl⟩ | ⟨_,_,rfl⟩ <;>
    first | rfl | omega

theorem slide_ray {d : Nat} {x y : Color} (p : slide d x y) : ray x = ray y := by
  rcases p with ⟨_,rfl⟩ | ⟨_,_,rfl⟩ <;> rfl

theorem slide_height {d : Nat} {x y : Color} (p : slide d x y) :
    level y = level x + (if ray x ≤ d then 0 else 1) := by
  rcases p with ⟨h,rfl⟩ | ⟨h,_,rfl⟩
  · simp [h]
  · simp [level, Nat.not_le.mpr h]

theorem slide_inj {d : Nat} {x y z : Color} (p : slide d x z) (q : slide d y z) :
    x = y := by
  have hr := (slide_ray p).trans (slide_ray q).symm
  by_cases h : ray x ≤ d
  · have k : ray y ≤ d := hr ▸ h
    exact (p.resolve_right (fun e => Nat.not_lt.mpr h e.1)).2.trans
      (q.resolve_right (fun e => Nat.not_lt.mpr k e.1)).2.symm
  have hp := (p.resolve_left (fun e => h e.1)).2.1
  have hq := (q.resolve_left (fun e => h (hr.symm ▸ e.1))).2.1
  have l := (slide_height p).symm.trans (slide_height q)
  rw [hr] at l
  have eq := Nat.add_right_cancel l
  cases x <;> cases y <;> simp_all [ray,level]

theorem slide_colors (d : Nat) (x y z w : Color)
    (p : slide d x y) (q : slide d z w) : allow x z ↔ allow y w := by
  unfold allow
  rw [← slide_ray p, ← slide_ray q, slide_height p, slide_height q]
  by_cases h : ray x = ray z
  · rw [h]
    omega
  · simp [h]

theorem slide_domains {b c d : Nat} (bc : b < c) (cd : c < d) {x y : Color}
    (p : slide d x y) :
    low b c (ray x) ≤ level x ↔ highCut b c d (ray y) ≤ level y := by
  rw [← slide_ray p, slide_height p]
  unfold low highCut
  (repeat' split) <;> omega

theorem slide_left {b c d : Nat} (bc : b < c) (cd : c < d) (x : Color)
    (h : low b c (ray x) - 1 ≤ level x) : ∃ y, slide d x y := by
  by_cases e : ray x ≤ d
  · exact ⟨x,.inl ⟨e,rfl⟩⟩
  unfold low at h
  (repeat' split at h) <;> try omega
  exact ⟨_,.inr ⟨by omega,by omega,rfl⟩⟩

theorem slide_right {b c d : Nat} (bc : b < c) (cd : c < d) (y : Color)
    (h : highCut b c d (ray y) - 1 ≤ level y) : ∃ x, slide d x y := by
  by_cases e : ray y ≤ d
  · exact ⟨y,.inl ⟨e,rfl⟩⟩
  have ge : 2 ≤ level y := by unfold highCut at h; (repeat' split at h) <;> omega
  cases y with
  | tip i t => simp [level] at ge
  | high i k =>
    cases k with
    | zero => simp [level] at ge
    | succ k => exact ⟨.high i k,.inr ⟨Nat.lt_of_not_ge e,Nat.succ_pos _,rfl⟩⟩

end ZFF.Ray
