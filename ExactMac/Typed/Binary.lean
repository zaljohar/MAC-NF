import ExactMac.Typed.Infinity

/-!
# Order of the numbers and binary sets

Repeated binary increment lists the bounded sets of numbers. Membership in
the listed set is Ackermann's coding: the members of code n lie below n.
-/

namespace ExactMac.Typed
variable [G : Gnd]

section
variable {A B X : Type} [Int A] [Int B] [Int X]

theorem Df.S {f : X → N} (h : Df f) : Df fun x => S (f x) := Df.S0.comp h
attribute [tfn] Df.S

theorem num_cases (n : N) : n = zero ∨ ∃ m, n = S m := by
  refine ind (P := fun n => n = zero ∨ ∃ m, n = S m) (by dt) (.inl rfl) (fun n _ => .inr ⟨n, rfl⟩) n

/-- Iteration of an internal function. -/
theorem iterate (b : B) {f : B → B} (hf : Df f) :
    ∃ g : N → B, Df g ∧ g zero = b ∧ ∀ n, g (S n) = f (g n) := by
  let R : N → B → Prop := fun n c => ∀ Q : Pow (N × B), Q (zero, b) →
    (∀ m d, Q (m, d) → Q (S m, f d)) → Q (n, c)
  have dR : Dp fun p : N × B => R p.1 p.2 := by dsimp only [R]; dt [hf]
  have r0 : R zero b := fun Q h _ => h
  have rs : ∀ n c, R n c → R (S n) (f c) := fun n c h Q h0 h1 => h1 _ _ (h Q h0 h1)
  have inv : ∀ n c, R n c → (n = zero ∧ c = b) ∨ ∃ m d, n = S m ∧ c = f d ∧ R m d := by
    intro n c h
    have k : Dp fun p : N × B => (p.1 = zero ∧ p.2 = b) ∨
      ∃ m d, p.1 = S m ∧ p.2 = f d ∧ R m d := by dt [hf]
    refine h ⟨_, k⟩ (.inl ⟨rfl, rfl⟩) ?_
    rintro m d (⟨rfl, rfl⟩ | ⟨m, d, rfl, rfl, h⟩)
    · exact .inr ⟨_, _, rfl, rfl, r0⟩
    · exact .inr ⟨_, _, rfl, rfl, rs _ _ h⟩
  have u : ∀ n, ∃ c, ∀ d, R n d ↔ d = c := by
    refine ind (by dt [dR]) ⟨b, fun d => ⟨fun h => ?_, fun h => h ▸ r0⟩⟩ ?_
    · rcases inv _ _ h with h | ⟨m, _, h, _⟩
      · exact h.2
      · exact absurd h.symm (S_ne m)
    · rintro n ⟨c, h⟩
      refine ⟨f c, fun d => ⟨fun k => ?_, fun k => k ▸ rs _ _ ((h c).mpr rfl)⟩⟩
      rcases inv _ _ k with k | ⟨m, e, h1, h2, h3⟩
      · exact absurd k.1 (S_ne n)
      · obtain rfl := S_inj h1
        rw [h2, (h e).mp h3]
  choose g hg using u
  have ge : ∀ n c, g n = c ↔ R n c := fun n c => eq_comm.trans (hg n c).symm
  exact ⟨g, Df.of_graph dR ge, (ge _ _).mpr r0, fun n => (ge _ _).mpr (rs _ _ ((ge _ _).mp rfl))⟩

/-! ## Order -/

def LE (a b : N) : Prop := ∀ Q : Pow N, (∀ x, Q x → Q (S x)) → Q a → Q b
def LT (a b : N) : Prop := LE (S a) b
theorem Dp.le {f g : X → N} (hf : Df f) (hg : Df g) : Dp fun x => LE (f x) (g x) :=
  Dp.comp (P := fun p : N × N => LE p.1 p.2) (by unfold LE; dt) (hf.pair hg)
theorem Dp.lt {f g : X → N} (hf : Df f) (hg : Df g) : Dp fun x => LT (f x) (g x) := .le hf.S hg
attribute [tfn] Dp.lt
attribute [tfn] Dp.le

theorem LE.refl (a : N) : LE a a := fun _ _ h => h
theorem LE.trans {a b c : N} (h : LE a b) (k : LE b c) : LE a c := fun Q s q => k Q s (h Q s q)
theorem LE.step (a : N) : LE a (S a) := fun _ s q => s _ q
theorem LE.succ {a b : N} (h : LE a b) : LE a (S b) := h.trans (.step b)
theorem zero_le (a : N) : LE zero a := ind (by dt) (.refl _) (fun _ => .succ) a
theorem LE.cases {a b : N} (h : LE a b) : b = a ∨ ∃ c, b = S c ∧ LE a c := by
  refine h ⟨fun b => b = a ∨ ∃ c, b = S c ∧ LE a c, by dt⟩ ?_ (.inl rfl)
  rintro x (rfl | ⟨c, rfl, k⟩)
  · exact .inr ⟨x, rfl, .refl _⟩
  · exact .inr ⟨_, rfl, k.succ⟩
theorem LE.pred {a b : N} (h : LE (S a) b) : ∃ c, b = S c ∧ LE a c := by
  rcases h.cases with rfl | ⟨c, rfl, k⟩
  · exact ⟨a, rfl, .refl _⟩
  · exact ⟨c, rfl, (LE.step a).trans k⟩
theorem LE.S' {a b : N} (h : LE a b) : LE (S a) (S b) := fun Q s q =>
  h ⟨fun x => Q (S x), by dt⟩ (fun x h => s _ h) q
theorem LT.of_S {a b : N} (h : LT a (S b)) : LE a b := by
  obtain ⟨c, e, k⟩ := LE.pred h; exact S_inj e ▸ k
theorem LT.le {a b : N} (h : LT a b) : LE a b := (LE.step a).trans h
theorem LT.irrefl (a : N) : ¬ LT a a := by
  refine ind (P := fun a => ¬ LT a a) (by dt) ?_ (fun a h k => h k.of_S) a
  intro h; obtain ⟨c, e, _⟩ := LE.pred h; exact S_ne c e.symm
theorem LT.asymm {a b : N} (h : LT a b) (k : LT b a) : False := LT.irrefl a (h.trans k.le)
theorem LE.total (a b : N) : LE a b ∨ LT b a := by
  refine ind (P := fun a => LE a b ∨ LT b a) (by dt) (.inl (zero_le b)) ?_ a
  rintro a (h | h)
  · rcases h.cases with rfl | ⟨c, rfl, k⟩
    · exact .inr (.refl _)
    · exact .inl k.S'
  · exact .inr h.succ

/-- Standard numerals. -/
noncomputable def num : ℕ → N
  | 0 => zero
  | n+1 => S (num n)
theorem num_inj : ∀ {i j}, num i = num j → i = j
  | 0, 0, _ => rfl
  | 0, _+1, h => absurd h.symm (S_ne _)
  | _+1, 0, h => absurd h (S_ne _)
  | _+1, _+1, h => congrArg Nat.succ (num_inj (S_inj h))

/-! ## Bounds -/

theorem Finite.bound {s : Pow A} (h : Finite s) {f : A → N} (hf : Df f) :
    ∃ m, ∀ a, s a → LT (f a) m := by
  refine h.ind (P := fun s => ∃ m, ∀ a, s a → LT (f a) m) (by dt [hf]) ⟨zero, fun _ h => h.elim⟩ ?_
  rintro s x _ ⟨m, hm⟩
  rcases LE.total (S (f x)) m with k | k
  · exact ⟨m, fun a h => h.elim (fun e => e ▸ k) (hm a)⟩
  · exact ⟨S (f x), fun a h => h.elim (fun e => e ▸ .refl _) fun h => (hm a h).trans k.le⟩


theorem LE.antisymm {a b : N} (h : LE a b) (k : LE b a) : a = b := by
  rcases h.cases with e | ⟨c, rfl, l⟩
  · exact e.symm
  · exact absurd (LE.trans l.S' k) (LT.irrefl a)
theorem not_lt {a b : N} : ¬ LT b a ↔ LE a b :=
  ⟨fun h => (LE.total a b).resolve_right h, fun h k => LT.irrefl b (k.trans h)⟩
theorem LE.eq_or_lt {a b : N} (h : LE a b) : a = b ∨ LT a b := by
  rcases h.cases with e | ⟨c, rfl, l⟩
  · exact .inl e.symm
  · exact .inr l.S'
theorem not_lt_zero (a : N) : ¬ LT a zero := not_lt.mpr (zero_le a)
theorem least {P : N → Prop} (d : Dp P) {n : N} (h : P n) : ∃ m, P m ∧ ∀ k, LT k m → ¬ P k := by
  by_contra c; push Not at c
  have : ∀ n, ∀ k, LT k n → ¬ P k := by
    refine ind (by dt) (fun k h => absurd h (not_lt_zero k)) fun n ih k h p => ?_
    rcases h.of_S.eq_or_lt with rfl | l
    · obtain ⟨j, l, q⟩ := c k p; exact ih j l q
    · exact ih k l p
  exact this (S n) n (.refl _) h
/-- A nonempty bounded set has a greatest member. -/
theorem greatest {P : N → Prop} (d : Dp P) {n b : N} (h : P n) (hb : ∀ k, P k → LE k b) :
    ∃ m, P m ∧ ∀ k, P k → LE k m := by
  obtain ⟨m, hm, l⟩ := least (P := fun m => ∀ k, P k → LE k m) (by dt) hb
  refine ⟨m, ?_, hm⟩
  by_contra q
  have lt : ∀ k, P k → LT k m := fun k p =>
    (hm k p).eq_or_lt.resolve_left fun e => q (e ▸ p)
  rcases num_cases m with rfl | ⟨c, rfl⟩
  · exact not_lt_zero _ (lt n h)
  · exact l c (.refl _) fun k p => (lt k p).of_S
end

def inc (s : Pow N) : Pow N :=
  ⟨fun x => (s x ∧ ∃ y, LT y x ∧ ¬ s y) ∨ (¬ s x ∧ ∀ y, LT y x → s y), by dt⟩
theorem Df.inc : Df inc := by unfold Typed.inc; dt

theorem inc_low {s : Pow N} {x : N} (h : ¬ s x) (k : ∀ y, LT y x → s y) (z : N) :
    inc s z ↔ z = x ∨ (LT x z ∧ s z) := by
  constructor
  · rintro (⟨a, y, l, b⟩ | ⟨a, b⟩)
    · exact .inr ⟨(not_lt.mp fun l' => b (k y l')).S'.trans l, a⟩
    · refine .inl ((not_lt.mp fun l => h (b x l)).antisymm (not_lt.mp fun l => a (k z l)))
  · rintro (rfl | ⟨l, a⟩)
    · exact .inr ⟨h, k⟩
    · exact .inl ⟨a, x, l, h⟩

noncomputable def bits : N → Pow N := Classical.choose (iterate (.em : Pow N) Df.inc)
theorem Df.bits0 : Df bits := (Classical.choose_spec (iterate (.em : Pow N) Df.inc)).1
theorem Df.bits {X : Type} [Int X] {f : X → N} (hf : Df f) : Df fun x => bits (f x) := Df.bits0.comp hf
attribute [tfn] Df.bits
theorem bits_zero : bits zero = .em := (Classical.choose_spec (iterate (.em : Pow N) Df.inc)).2.1
theorem bits_S (n : N) : bits (S n) = inc (bits n) :=
  (Classical.choose_spec (iterate (.em : Pow N) Df.inc)).2.2 n

theorem bits_lt : ∀ n x, bits n x → LT x n := by
  refine ind (by dt) (fun x h => by rw [bits_zero] at h; exact h.elim) fun n ih x h => ?_
  rw [bits_S] at h
  rcases h with ⟨h, _⟩ | ⟨_, h⟩
  · exact (ih x h).succ
  · exact (not_lt.mp fun l => LT.irrefl n (ih n (h n l))).S'

theorem low_exists (n : N) : ∃ x, ¬ bits n x ∧ ∀ y, LT y x → bits n y := by
  obtain ⟨m, h, k⟩ := least (P := fun x => ¬ bits n x) (by dt) (n := n)
    fun h => LT.irrefl n (bits_lt n n h)
  exact ⟨m, h, fun y l => not_not.mp (k y l)⟩

def Tri (s t : Pow N) : Prop := ∃ x, t x ∧ ¬ s x ∧ ∀ y, LT x y → (s y ↔ t y)
theorem Tri.irrefl (s : Pow N) : ¬ Tri s s := fun ⟨_, a, b, _⟩ => b a
theorem Tri.trans {s t u : Pow N} (h : Tri s t) (k : Tri t u) : Tri s u := by
  obtain ⟨x, a, b, c⟩ := h; obtain ⟨y, a', b', c'⟩ := k
  rcases LE.total x y with l | l
  · rcases l.eq_or_lt with rfl | l
    · exact absurd a b'
    · exact ⟨y, a', fun h => b' ((c y l).mp h), fun z hz => (c z (l.trans hz.le)).trans (c' z hz)⟩
  · exact ⟨x, (c' x l).mp a, b, fun z hz => (c z hz).trans (c' z (l.trans hz.le))⟩
theorem tri_step (n : N) : Tri (bits n) (bits (S n)) := by
  obtain ⟨x, h, k⟩ := low_exists n
  rw [bits_S]
  refine ⟨x, (inc_low h k x).mpr (.inl rfl), h, fun y l => ?_⟩
  rw [inc_low h k]
  exact ⟨fun a => .inr ⟨l, a⟩, fun a => a.elim (fun e => absurd (e ▸ l) (LT.irrefl _)) fun a => a.2⟩
theorem tri_lt {m n : N} : LT m n → Tri (bits m) (bits n) := by
  refine ind (P := fun n => LT m n → Tri (bits m) (bits n)) (by unfold Tri; dt)
    (fun h => absurd h (not_lt_zero m)) (fun n ih h => ?_) n
  rcases h.of_S.eq_or_lt with rfl | l
  · exact tri_step m
  · exact (ih l).trans (tri_step n)
theorem bits_inj {m n : N} (h : bits m = bits n) : m = n := by
  rcases LE.total m n with l | l
  · exact l.eq_or_lt.resolve_right fun l => Tri.irrefl _ (h ▸ tri_lt l)
  · exact absurd (h ▸ tri_lt l) (Tri.irrefl _)
theorem bits_mono {m n : N} (h : ∀ x, bits m x → bits n x) : LE m n := by
  by_contra l
  obtain ⟨x, a, b, _⟩ := tri_lt ((LE.total m n).resolve_left l); exact b (h x a)

/-- Every bounded set has a code. -/
theorem bits_onto {t : Pow N} {k : N} (h : ∀ x, t x → LT x k) : ∃ n, bits n = t := by
  have main : ∀ k, ∀ n, (∀ x, LT x k → ¬ bits n x) → ∀ t : Pow N,
      (∀ x, LE k x → (t x ↔ bits n x)) → ∃ m, bits m = t := by
    refine ind (by dt) (fun n _ t h => ⟨n, Pow.ext fun x => (h x (zero_le x)).symm⟩) ?_
    intro k ih n e t h
    have e' : ∀ x, LT x k → ¬ bits n x := fun x l => e x l.succ
    have up : ∀ x, LE k x → x ≠ k → LE (S k) x := fun x l ne => l.eq_or_lt.resolve_left fun e => ne e.symm
    by_cases hk : t k
    · obtain ⟨p, hp⟩ := ih n e' ⟨fun x => bits n x ∨ LT x k, by dt⟩ fun x l =>
        ⟨fun h => h.resolve_right (not_lt.mpr l), .inl⟩
      have hp : ∀ x, bits p x ↔ bits n x ∨ LT x k := fun x => by rw [hp]
      have q := inc_low (s := bits p) (x := k)
        (fun h => ((hp k).mp h).elim (e k (.refl _)) (LT.irrefl k)) fun y l => (hp y).mpr (.inr l)
      rw [← bits_S] at q
      refine ih (S p) (fun x l h => ?_) t fun x l => ?_
      · rcases (q x).mp h with rfl | ⟨l', _⟩
        · exact LT.irrefl _ l
        · exact LT.asymm l l'
      · rw [q]
        by_cases ex : x = k
        · subst ex; exact iff_of_true hk (.inl rfl)
        · have l' := up x l ex
          rw [h x l', hp]
          exact ⟨fun a => .inr ⟨l', .inl a⟩, fun a => ((a.resolve_left ex).2).resolve_right (not_lt.mpr l)⟩
    · refine ih n e' t fun x l => ?_
      by_cases ex : x = k
      · subst ex; exact iff_of_false hk (e x (.refl _))
      · exact h x (up x l ex)
  refine main k zero (fun x _ h => by rw [bits_zero] at h; exact h) t fun x l => ?_
  rw [bits_zero]; exact iff_of_false (fun a => not_lt.mpr l (h x a)) id
end ExactMac.Typed
