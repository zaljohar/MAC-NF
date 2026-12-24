import ExactMac.Uniform.Check

/-!
# Comparing frames with a fixed number of moves, inside a model of Mac

A position lists points and relations of one frame of a family. Points and
relations carry numbers. With l moves left, the next object gets a number
below l. All relations "equal for l more moves" form one set of the model.
-/

namespace ExactMac.Internal.Game
variable [G : Gnd] {I Y : Type} [Int I] [Int Y]

abbrev Cf (I Y : Type) [Int I] [Int Y] := I × Pow (N × Y) × Pow (N × Pow (Y × Y))
noncomputable def pt (a : N) (y : Y) (c : Cf I Y) : Cf I Y := (c.1, .ins (a, y) c.2.1, c.2.2)
noncomputable def rl (a : N) (s : Pow (Y × Y)) (c : Cf I Y) : Cf I Y := (c.1, c.2.1, .ins (a, s) c.2.2)
section
variable {X : Type} [Int X] {f : X → N} {g : X → Cf I Y}
@[dfn] theorem Df.pt {y : X → Y} (h : Df f) (k : Df y) (l : Df g) : Df fun x => pt (f x) (y x) (g x) := by
  unfold Game.pt; df
@[dfn] theorem Df.rl {y : X → Pow (Y × Y)} (h : Df f) (k : Df y) (l : Df g) : Df fun x => rl (f x) (y x) (g x) := by
  unfold Game.rl; df
end

/-- The points numbered a and b are equal. -/
def T2 (c : Cf I Y) (a b : N) : Prop := ∃ x, c.2.1 (a, x) ∧ c.2.1 (b, x)
/-- The relation numbered l holds for the points numbered a and b. -/
def T3 (c : Cf I Y) (l a b : N) : Prop := ∃ s x y, c.2.2 (l, s) ∧ c.2.1 (a, x) ∧ c.2.1 (b, y) ∧ s (x, y)
theorem dT2 : Dp fun p : Cf I Y × N × N => T2 p.1 p.2.1 p.2.2 := by unfold T2; df
theorem dT3 : Dp fun p : Cf I Y × N × N × N => T3 p.1 p.2.1 p.2.2.1 p.2.2.2 := by unfold T3; df
/-- The same table. -/
def Tb (c c' : Cf I Y) : Prop := (∀ a b, T2 c a b ↔ T2 c' a b) ∧ ∀ l a b, T3 c l a b ↔ T3 c' l a b
theorem dTb : Dp fun p : Cf I Y × Cf I Y => Tb p.1 p.2 := by unfold Tb T2 T3; df

variable (P : Pow (I × Y)) (R : Pow (I × Pow (Y × Y)))
/-- Every move on one side has an answer on the other side. -/
def Mv (z : Pow (N × Cf I Y × Cf I Y)) (l : N) (c c' : Cf I Y) : Prop :=
  (∀ x, P (c.1, x) → ∃ y, P (c'.1, y) ∧ z (l, pt l x c, pt l y c')) ∧
  (∀ y, P (c'.1, y) → ∃ x, P (c.1, x) ∧ z (l, pt l x c, pt l y c')) ∧
  (∀ x, R (c.1, x) → ∃ y, R (c'.1, y) ∧ z (l, rl l x c, rl l y c')) ∧
  ∀ y, R (c'.1, y) → ∃ x, R (c.1, x) ∧ z (l, rl l x c, rl l y c')
def St (z : Pow (N × Cf I Y × Cf I Y)) (l : N) (c c' : Cf I Y) : Prop :=
  Tb c c' ∧ ∀ k, LT k l → Mv P R z k c c'
theorem dMv : Dp fun p : Pow (N × Cf I Y × Cf I Y) × N × Cf I Y × Cf I Y => Mv P R p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  unfold Mv; df
section
variable {X : Type} [Int X] {z : X → Pow (N × Cf I Y × Cf I Y)} {l : X → N} {c c' : X → Cf I Y}
@[dfn] theorem Dp.mv (hz : Df z) (hl : Df l) (h : Df c) (h' : Df c') : Dp fun x => Mv P R (z x) (l x) (c x) (c' x) :=
  (dMv P R).comp (hz.pair (hl.pair (h.pair h')))
end
theorem dSt : Dp fun p : Pow (N × Cf I Y × Cf I Y) × N × Cf I Y × Cf I Y => St P R p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  have := dTb (I := I) (Y := Y)
  unfold St; df
section
variable {X : Type} [Int X] {z : X → Pow (N × Cf I Y × Cf I Y)} {l : X → N} {c c' : X → Cf I Y}
@[dfn] theorem Dp.st (hz : Df z) (hl : Df l) (h : Df c) (h' : Df c') : Dp fun x => St P R (z x) (l x) (c x) (c' x) :=
  (dSt P R).comp (hz.pair (hl.pair (h.pair h')))
end
variable {P R}
theorem Mv.co {z z' : Pow (N × Cf I Y × Cf I Y)} {l : N} (h : ∀ c c', z (l, c, c') ↔ z' (l, c, c')) {c c' : Cf I Y} :
    Mv P R z l c c' ↔ Mv P R z' l c c' := by simp only [Mv, h]
theorem St.co {z z' : Pow (N × Cf I Y × Cf I Y)} {l : N} (h : ∀ k, LT k l → ∀ c c', z (k, c, c') ↔ z' (k, c, c'))
    {c c' : Cf I Y} : St P R z l c c' ↔ St P R z' l c c' :=
  and_congr Iff.rfl (forall_congr' fun k => imp_congr_right fun hk => Mv.co (h k hk))
variable (P R)
/-- z is the comparison for all numbers of moves up to n. -/
def Good (z : Pow (N × Cf I Y × Cf I Y)) (n : N) : Prop := ∀ l, LE l n → ∀ c c', z (l, c, c') ↔ St P R z l c c'
theorem no_lt (k : N) : ¬ LT k zero := fun h => by
  obtain ⟨c, e, _⟩ := LE.pred h; exact S_ne c e.symm
theorem good_ex (n : N) : ∃ z, Good P R z n := by
  refine ind (P := fun n => ∃ z, Good P R z n) (by unfold Good; df) ?_ ?_ n
  · refine ⟨⟨fun p => St P R ⟨fun _ => False, .const _⟩ p.1 p.2.1 p.2.2, by df⟩, fun l hl c c' => ?_⟩
    refine St.co fun k hk => ?_
    rcases hl.cases with e | ⟨c, e, _⟩
    · exact (no_lt k (e ▸ hk)).elim
    · exact (S_ne c e.symm).elim
  · rintro n ⟨z, h⟩
    let z' : Pow (N × Cf I Y × Cf I Y) := ⟨fun p => (LE p.1 n ∧ z p) ∨ (p.1 = S n ∧ St P R z p.1 p.2.1 p.2.2), by df⟩
    have old : ∀ l, LE l n → ∀ c c', z' (l, c, c') ↔ z (l, c, c') := fun l hl c c' => by
      constructor
      · rintro (⟨_, k⟩ | ⟨e, _⟩)
        · exact k
        · obtain rfl : l = S n := e
          exact (LT.irrefl n hl).elim
      · exact fun k => .inl ⟨hl, k⟩
    have low : ∀ l, LE l (S n) → ∀ c c', St P R z l c c' ↔ St P R z' l c c' := fun l hl c c' =>
      St.co fun k hk c c' => (old k (LT.of_S (hk.trans hl)) c c').symm
    refine ⟨z', fun l hl c c' => ?_⟩
    rcases hl.cases with e | ⟨m, e, hm⟩
    · subst e
      refine Iff.trans ?_ (low _ hl c c')
      constructor
      · rintro (⟨k, _⟩ | ⟨_, k⟩)
        · exact (LT.irrefl n k).elim
        · exact k
      · exact fun k => .inr ⟨rfl, k⟩
    · obtain rfl := S_inj e
      exact (old l hm c c').trans ((h l hm c c').trans (low l hl c c'))

variable {P R} {z : Pow (N × Cf I Y × Cf I Y)} {n : N} (g : Good P R z n)
include g
theorem Good.tab {l : N} (hl : LE l n) {c c' : Cf I Y} (h : z (l, c, c')) : Tb c c' := ((g l hl c c').mp h).1
theorem Good.mv {l k : N} (hl : LE l n) (hk : LT k l) {c c' : Cf I Y} (h : z (l, c, c')) : Mv P R z k c c' :=
  ((g l hl c c').mp h).2 k hk
theorem Good.zero (c c' : Cf I Y) : z (zero, c, c') ↔ Tb c c' :=
  (g _ (zero_le n) c c').trans ⟨fun h => h.1, fun h => ⟨h, fun k hk => (no_lt k hk).elim⟩⟩
theorem Good.suc {l : N} (hl : LE (S l) n) (c c' : Cf I Y) : z (S l, c, c') ↔ z (l, c, c') ∧ Mv P R z l c c' := by
  have hl' := (LE.step l).trans hl
  rw [g _ hl, g _ hl']
  constructor
  · rintro ⟨h, k⟩; exact ⟨⟨h, fun m hm => k m hm.succ⟩, k l (.refl _)⟩
  · rintro ⟨⟨h, k⟩, k'⟩
    refine ⟨h, fun m hm => ?_⟩
    rcases (LT.of_S hm).cases with rfl | ⟨a, rfl, ha⟩
    · exact k'
    · exact k m ha.S'
theorem Good.symm (l : N) (hl : LE l n) : ∀ c c', z (l, c, c') → z (l, c', c) := by
  refine ind (P := fun l => LE l n → ∀ c c', z (l, c, c') → z (l, c', c)) (by df) ?_ ?_ l hl
  · intro _ c c' h
    rw [g.zero] at h ⊢
    exact ⟨fun a b => (h.1 a b).symm, fun l a b => (h.2 l a b).symm⟩
  · intro l ih hl c c' h
    have ih := ih ((LE.step l).trans hl)
    rw [g.suc hl] at h ⊢
    obtain ⟨h, h1, h2, h3, h4⟩ := h
    exact ⟨ih _ _ h, fun x hx => (h2 x hx).imp fun _ k => ⟨k.1, ih _ _ k.2⟩, fun x hx => (h1 x hx).imp fun _ k => ⟨k.1, ih _ _ k.2⟩,
      fun x hx => (h4 x hx).imp fun _ k => ⟨k.1, ih _ _ k.2⟩, fun x hx => (h3 x hx).imp fun _ k => ⟨k.1, ih _ _ k.2⟩⟩
theorem Good.trans (l : N) (hl : LE l n) : ∀ c c' c'', z (l, c, c') → z (l, c', c'') → z (l, c, c'') := by
  refine ind (P := fun l => LE l n → ∀ c c' c'', z (l, c, c') → z (l, c', c'') → z (l, c, c'')) (by df) ?_ ?_ l hl
  · intro _ c c' c'' h k
    rw [g.zero] at h k ⊢
    exact ⟨fun a b => (h.1 a b).trans (k.1 a b), fun l a b => (h.2 l a b).trans (k.2 l a b)⟩
  · intro l ih hl c c' c'' h k
    have ih := ih ((LE.step l).trans hl)
    rw [g.suc hl] at h k ⊢
    obtain ⟨h, h1, h2, h3, h4⟩ := h
    obtain ⟨k, k1, k2, k3, k4⟩ := k
    refine ⟨ih _ _ _ h k, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨y, a, b⟩ := h1 x hx; obtain ⟨w, a', b'⟩ := k1 y a; exact ⟨w, a', ih _ _ _ b b'⟩
    · obtain ⟨y, a, b⟩ := k2 x hx; obtain ⟨w, a', b'⟩ := h2 y a; exact ⟨w, a', ih _ _ _ b' b⟩
    · obtain ⟨y, a, b⟩ := h3 x hx; obtain ⟨w, a', b'⟩ := k3 y a; exact ⟨w, a', ih _ _ _ b b'⟩
    · obtain ⟨y, a, b⟩ := k4 x hx; obtain ⟨w, a', b'⟩ := h4 y a; exact ⟨w, a', ih _ _ _ b' b⟩
end ExactMac.Internal.Game
