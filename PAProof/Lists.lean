import PAProof.Seq

/-! # Lists as nested pairs: nil = 0, cons x l = pr x l -/

namespace PAProof
variable [G : Gnd]

noncomputable def unp (z : N) : N × N := by
  classical exact if h : ∃ p : N × N, pr p.1 p.2 = z then Classical.choose h else (0, 0)
theorem unp_pr (x y : N) : unp (pr x y) = (x, y) := by
  have h : ∃ p : N × N, pr p.1 p.2 = pr x y := ⟨(x, y), rfl⟩
  unfold unp; rw [dif_pos h]
  obtain ⟨a, b⟩ := pr_inj (Classical.choose_spec h)
  exact Prod.ext a b
theorem unp_not {z : N} (h : ¬ ∃ x y, z = pr x y) : unp z = (0, 0) := by
  unfold unp; rw [dif_neg]; rintro ⟨p, e⟩; exact h ⟨_, _, e.symm⟩
theorem Df.unp0 : Df (unp : N → N × N) := by
  refine Df.of_graph (R := fun z p => pr p.1 p.2 = z ∨ ((¬ ∃ x y, z = pr x y) ∧ p.1 = 0 ∧ p.2 = 0)) (by pdf) ?_
  rintro z ⟨x, y⟩
  by_cases h : ∃ x y, z = pr x y
  · obtain ⟨a, b, rfl⟩ := h
    rw [unp_pr]
    constructor
    · rintro ⟨⟩; exact .inl rfl
    · rintro (e | e)
      · obtain ⟨rfl, rfl⟩ := pr_inj e; rfl
      · exact (e.1 ⟨_, _, rfl⟩).elim
  · rw [unp_not h]
    constructor
    · rintro ⟨⟩; exact .inr ⟨h, rfl, rfl⟩
    · rintro (e | ⟨_, rfl, rfl⟩)
      · exact (h ⟨_, _, e.symm⟩).elim
      · rfl
noncomputable def hd (z : N) : N := (unp z).1
noncomputable def tl (z : N) : N := (unp z).2
@[pdf] theorem Df.hd' {X : Type} [Cd X] {f : X → N} (h : Df f) : Df fun x => hd (f x) := (Df.unp0.comp h).fst
@[pdf] theorem Df.tl' {X : Type} [Cd X] {f : X → N} (h : Df f) : Df fun x => tl (f x) := (Df.unp0.comp h).snd
@[simp] theorem hd_pr (x y : N) : hd (pr x y) = x := by rw [hd, unp_pr]
@[simp] theorem tl_pr (x y : N) : tl (pr x y) = y := by rw [tl, unp_pr]
theorem nil_ne : ¬ ∃ x y : N, 0 = pr x y := fun ⟨x, y, h⟩ => pr_ne x y h.symm
@[simp] theorem hd_nil : hd (0 : N) = 0 := by rw [hd, unp_not nil_ne]
@[simp] theorem tl_nil : tl (0 : N) = 0 := by rw [tl, unp_not nil_ne]
theorem tl_le (z : N) : tl z ≤ z := by
  by_cases h : ∃ x y, z = pr x y
  · obtain ⟨x, y, rfl⟩ := h; rw [tl_pr]; exact (lt_pr_right x y).le
  · rw [tl, unp_not h]; exact zero_le' z
theorem hd_le (z : N) : hd z ≤ z := by
  by_cases h : ∃ x y, z = pr x y
  · obtain ⟨x, y, rfl⟩ := h; rw [hd_pr]; exact (lt_pr_left x y).le
  · rw [hd, unp_not h]; exact zero_le' z

theorem drop_ex : ∃ F : N → N → N, (Df fun p : N × N => F p.1 p.2) ∧ (∀ x, F x 0 = x) ∧
    ∀ x n, F x (n+1) = tl (F x n) :=
  rec_ex (X := N) (A := N) (a0 := fun x => x) (h := fun _ _ y => tl y) (by pdf) (by pdf)
/-- The list without its first i entries. -/
noncomputable def drop : N → N → N := Classical.choose drop_ex
@[pdf] theorem Df.drop' {X : Type} [Cd X] {f g : X → N} (h : Df f) (k : Df g) :
    Df fun x => drop (f x) (g x) := (Classical.choose_spec drop_ex).1.comp2 h k
@[simp] theorem drop_z (x : N) : drop x 0 = x := (Classical.choose_spec drop_ex).2.1 x
theorem drop_S (x n : N) : drop x (n+1) = tl (drop x n) := (Classical.choose_spec drop_ex).2.2 x n
theorem drop_cons (x l n : N) : drop (pr x l) (n+1) = drop l n :=
  ind (P := fun n => drop (pr x l) (n+1) = drop l n) (by pdf) (by rw [drop_S]; simp)
    (fun n h => by rw [drop_S, h, drop_S]) n
@[simp] theorem drop_nil (n : N) : drop 0 n = 0 :=
  ind (P := fun n => drop 0 n = 0) (by pdf) (by simp) (fun n h => by rw [drop_S, h]; simp) n

/-- Entry i of a list. Outside the list it is 0. -/
noncomputable def look (l i : N) : N := hd (drop l i)
@[pdf] theorem Df.look' {X : Type} [Cd X] {f g : X → N} (h : Df f) (k : Df g) :
    Df fun x => look (f x) (g x) := by unfold look; pdf
@[simp] theorem look_z (x l : N) : look (pr x l) 0 = x := by simp [look]
@[simp] theorem look_S (x l i : N) : look (pr x l) (i+1) = look l i := by unfold look; rw [drop_cons]
@[simp] theorem look_nil (i : N) : look 0 i = 0 := by simp [look]
@[simp] theorem look_1 (x y l : N) : look (pr x (pr y l)) 1 = y := by
  rw [← zero_add (1 : N), look_S, look_z]

/-- Membership in a list. -/
def Mem (x l : N) : Prop := ∃ i t, drop l i = pr x t
@[pdf] theorem Dp.Mem' {X : Type} [Cd X] {f g : X → N} (h : Df f) (k : Df g) :
    Dp fun x => Mem (f x) (g x) := by unfold Mem; pdf
@[simp] theorem mem_nil (x : N) : ¬ Mem x 0 := fun ⟨i, t, h⟩ => pr_ne x t (by rw [← h, drop_nil])
@[simp] theorem mem_cons (x y l : N) : Mem x (pr y l) ↔ x = y ∨ Mem x l := by
  constructor
  · rintro ⟨i, t, h⟩
    rcases cases i with rfl | ⟨i, rfl⟩
    · rw [drop_z] at h; exact .inl (pr_inj h).1.symm
    · rw [drop_cons] at h; exact .inr ⟨i, t, h⟩
  · rintro (rfl | ⟨i, t, h⟩)
    · exact ⟨0, l, drop_z _⟩
    · exact ⟨i+1, t, by rwa [drop_cons]⟩
theorem drop_le (l i : N) : drop l i ≤ l :=
  ind (P := fun i => drop l i ≤ l) (by pdf) (by simp) (fun n h => by rw [drop_S]; exact (tl_le _).trans h) i
theorem look_le (l i : N) : look l i ≤ l := (hd_le _).trans (drop_le l i)
theorem mem_lt {x l : N} (h : Mem x l) : x < l := by
  obtain ⟨i, t, h⟩ := h
  exact lt_of_lt_of_le (h ▸ lt_pr_left x t) (drop_le l i)
/-- l is a proper list: it ends with nil. -/
def Ls (l : N) : Prop := ∀ j, drop l j = 0 ∨ ∃ x y, drop l j = pr x y
@[pdf] theorem Dp.Ls' {X : Type} [Cd X] {f : X → N} (h : Df f) : Dp fun x => Ls (f x) := by unfold Ls; pdf
@[simp] theorem ls_nil : Ls (0 : N) := fun j => .inl (drop_nil j)
@[simp] theorem ls_cons {x l : N} : Ls (pr x l) ↔ Ls l := by
  constructor
  · intro h j; have := h (j+1); rwa [drop_cons] at this
  · intro h j
    rcases cases j with rfl | ⟨j, rfl⟩
    · exact .inr ⟨x, l, drop_z _⟩
    · rw [drop_cons]; exact h j

/-- l is a list at least up to entry i. -/
def Lp (l i : N) : Prop := ∀ j ≤ i, drop l j = 0 ∨ ∃ x y, drop l j = pr x y
@[pdf] theorem Dp.Lp' {X : Type} [Cd X] {f g : X → N} (h : Df f) (k : Df g) :
    Dp fun x => Lp (f x) (g x) := by unfold Lp; pdf
theorem Ls.lp {l : N} (h : Ls l) (i : N) : Lp l i := fun j _ => h j
theorem lp_z (x l : N) : Lp (pr x l) 0 := fun j hj => by
  rw [le_antisymm hj (zero_le' j), drop_z]; exact .inr ⟨_, _, rfl⟩
theorem lp_S {x l i : N} : Lp (pr x l) (i+1) ↔ Lp l i := by
  constructor
  · intro h j hj; have := h (j+1) (by simpa using hj); rwa [drop_cons] at this
  · intro h j hj
    rcases cases j with rfl | ⟨j, rfl⟩
    · exact .inr ⟨x, l, drop_z _⟩
    · rw [drop_cons]; exact h j (le_of_add_le_add_right hj)

/-- Every number is 0, a pair, or neither; induction along lists. -/
theorem lind {P : N → Prop} (h : Dp P) (h0 : ∀ z, (¬ ∃ x y, z = pr x y) → P z)
    (hs : ∀ x l, P l → P (pr x l)) (l : N) : P l := by
  refine sind h (fun n ih => ?_) l
  by_cases k : ∃ x y, n = pr x y
  · obtain ⟨x, y, rfl⟩ := k; exact hs x y (ih y (lt_pr_right x y))
  · exact h0 n k
theorem look_not {z : N} (h : ¬ ∃ x y, z = pr x y) (i : N) : look z i = 0 := by
  rcases cases i with rfl | ⟨i, rfl⟩
  · rw [look, drop_z, hd, unp_not h]
  · refine ind (P := fun i => look z (i+1) = 0) (by pdf) ?_ ?_ i
    · rw [look, drop_S, drop_z, tl, unp_not h, hd_nil]
    · intro i _
      have : drop z (i+1) = 0 := ind (P := fun i => drop z (i+1) = 0) (by pdf)
        (by rw [drop_S, drop_z, tl, unp_not h]) (fun i h => by rw [drop_S, h, tl_nil]) i
      rw [look, drop_S, this, tl_nil, hd_nil]
/-- Any definable function can be applied to all entries of a list. -/
theorem map_ex {f : N → N} (hf : Df f) (h0 : f 0 = 0) (l : N) : ∃ l', Ls l' ∧ ∀ i, look l' i = f (look l i) := by
  refine lind (P := fun l => ∃ l', Ls l' ∧ ∀ i, look l' i = f (look l i)) (by pdf) ?_ ?_ l
  · exact fun z h => ⟨0, ls_nil, fun i => by rw [look_nil, look_not h, h0]⟩
  · rintro x l ⟨l', h', h⟩
    refine ⟨pr (f x) l', ls_cons.mpr h', fun i => ?_⟩
    rcases cases i with rfl | ⟨i, rfl⟩
    · simp
    · simp [h]
end PAProof
