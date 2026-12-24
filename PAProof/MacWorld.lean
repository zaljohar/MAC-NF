import PAProof.MacIn
import PAProof.Game
import PAProof.Few

/-! # A definable model of Mac: its sets as coded types, and the count of types of positions -/

namespace PAProof.Mc
open ExactMac PAProof ExactMac.Internal.Game
open ExactMac.Internal (Int Pow LE LT)
open StrictHomogeneity.DefinableMaps (pair pair_mem)
attribute [local irreducible] PAProof.pr
variable [G : PAProof.Gnd] [W : Internal.Gnd] [cM : Cd W.M]
abbrev M := W.M
abbrev E : M → M → Prop := W.E
/-- The numbers of the model of Mac. -/
abbrev Nn := Internal.N
class DE : Prop where d : Dp fun p : W.M × W.M => W.E p.1 p.2
variable [dE : DE]
@[pdf] theorem Dp.E' {X : Type} [Cd X] {f g : X → M} (h : Df f) (k : Df g) : Dp fun x => E (f x) (g x) :=
  dE.d.comp2 h k
omit cM dE in
theorem mext {x y : M} (h : ∀ z, E z x ↔ E z y) : x = y := W.h.ext _ _ h
@[pdf] theorem Df.pair' {X : Type} [Cd X] {f g : X → M} (h : Df f) (k : Df g) : Df fun x => pair W.h.pair (f x) (g x) := by
  refine Df.comp2 (R := fun a b => pair W.h.pair a b) (Df.of_graph (R := fun p u => ∀ z, E z u ↔ z = p.1 ∨ z = p.2) (by pdf) ?_) h k
  exact fun p u => ⟨fun e z => e ▸ pair_mem W.h.pair _ _ z, fun h => mext fun z => (pair_mem W.h.pair _ _ z).trans (h z).symm⟩
@[pdf] theorem Df.ord' {X : Type} [Cd X] {f g : X → M} (h : Df f) (k : Df g) : Df fun x => Internal.ord (f x) (g x) := by
  have : Df fun x => pair W.h.pair (pair W.h.pair (f x) (f x)) (pair W.h.pair (f x) (g x)) := by pdf
  exact this

/-! ## Sets of the model as coded types -/
instance (priority := low) cdInt (A : Type) [Int A] : Cd A where
  el a := Cd.el (Int.el a)
  inj h := Int.inj (Cd.inj h)
  dom := by
    have : Dp fun m : M => E m (Int.set A) := by pdf
    refine D.congr this fun v => ⟨?_, ?_⟩
    · rintro ⟨a, e⟩; exact ⟨_, e, Internal.el_mem a⟩
    · rintro ⟨m, e, h⟩; obtain ⟨a, rfl⟩ := (Int.mem m).mp h; exact ⟨a, e⟩
class Nc (A : Type) [Int A] [Cd A] : Prop where d : Df (Int.el : A → M)
instance (A : Type) [Int A] : Nc A := ⟨Dp.two (fun _ x y => x = y) (.eq (.var 1) (.var 2)) fun a b =>
  ⟨congrArg _, fun k => Cd.inj k⟩⟩
instance (A B : Type) [Int A] [Int B] [Cd A] [Cd B] [Nc A] [Nc B] : Nc (A × B) := ⟨by
  have h1 := Nc.d (A := A); have h2 := Nc.d (A := B)
  have : Df fun p : A × B => Internal.ord (Int.el p.1) (Int.el p.2) := by pdf
  exact this⟩
section
variable {A B : Type} [Int A] [Int B] [Cd A] [Cd B] [Nc A] [Nc B]
theorem tr {P : A → Prop} (h : Internal.Dp P) : Dp P := by
  obtain ⟨s, h⟩ := h
  have := Nc.d (A := A)
  exact Dp.congr (P := fun a => E (Int.el a) s) (by pdf) h
theorem trF {f : A → B} (h : Internal.Df f) : Df f := tr (A := A × B) h
end
section
variable {X : Type} [Cd X]
@[pdf] theorem Dp.pow {A : Type} [Int A] [Cd A] [Nc A] {s : X → Pow A} {f : X → A} (h : Df s) (k : Df f) : Dp fun x => (s x).has (f x) :=
  Dp.comp (tr Internal.Dp.mem0) (h.pair k)
variable {f g : X → Nn}
@[pdf] theorem Dp.LE' (h : Df f) (k : Df g) : Dp fun x => LE (f x) (g x) :=
  Dp.comp2 (tr (Internal.Dp.le Internal.Df.fst0 Internal.Df.snd0)) h k
@[pdf] theorem Dp.LT' (h : Df f) (k : Df g) : Dp fun x => LT (f x) (g x) :=
  Dp.comp2 (tr (Internal.Dp.lt Internal.Df.fst0 Internal.Df.snd0)) h k
@[pdf] theorem Df.NS (h : Df f) : Df fun x => Internal.S (f x) := Df.comp (trF Internal.Df.S0) h
@[pdf] theorem Df.el' {A : Type} [Int A] [Cd A] [Nc A] {f : X → A} (h : Df f) : Df fun x => Int.el (f x) := Df.comp Nc.d h
end

/-- The numbers of N inside the model. -/
theorem nu_ex : ∃ F : N → N → Nn, (Df fun p : N × N => F p.1 p.2) ∧ (∀ x, F x 0 = Internal.zero) ∧
    ∀ x n, F x (n+1) = Internal.S (F x n) :=
  rec_ex (X := N) (A := Nn) (a0 := fun _ => Internal.zero) (h := fun _ _ y => Internal.S y) (.const _) (by pdf)
noncomputable def nu : N → Nn := Classical.choose nu_ex 0
@[pdf] theorem Df.nu' {X : Type} [Cd X] {f : X → N} (h : Df f) : Df fun x => nu (f x) := by
  have := (Classical.choose_spec nu_ex).1; unfold nu; pdf
theorem nu_z : nu 0 = Internal.zero := (Classical.choose_spec nu_ex).2.1 0
theorem nu_S (n : N) : nu (n+1) = Internal.S (nu n) := (Classical.choose_spec nu_ex).2.2 0 n
theorem nu_lt {i j : N} (h : i < j) : LT (nu i) (nu j) := by
  refine ind (P := fun j => ∀ i < j, LT (nu i) (nu j)) (by pdf) ?_ ?_ j i h
  · exact fun i h => absurd h (not_lt.mpr (zero_le' i))
  · intro j ih i hi
    rw [nu_S]
    rcases (lt_succ.mp hi).lt_or_eq with l | rfl
    · exact (ih i l).succ
    · exact .refl _
theorem nu_le {i j : N} (h : i ≤ j) : LE (nu i) (nu j) := by
  rcases h.lt_or_eq with h | rfl
  · exact (nu_lt h).le
  · exact .refl _
theorem nu_below (r : N) : ∀ a, LT a (nu r) → ∃ x < r, a = nu x := by
  refine ind (P := fun r => ∀ a, LT a (nu r) → ∃ x < r, a = nu x) (by pdf) ?_ ?_ r
  · intro a h; rw [nu_z] at h; exact (no_lt a h).elim
  · intro r ih a h
    rw [nu_S] at h
    rcases (LT.of_S h).cases with e | ⟨c, e, l⟩
    · exact ⟨r, lt_succ.mpr le_rfl, e.symm⟩
    · obtain ⟨x, hx, e⟩ := ih a (e ▸ l.S'); exact ⟨x, hx.trans (lt_succ.mpr le_rfl), e⟩

/-! ## Positions -/
abbrev Tri := Nn × Nn × Nn
section
variable {Y : Type} [Int Y]
theorem dT2' : Dp fun p : Cf Tri Y × Nn × Nn => T2 p.1 p.2.1 p.2.2 := tr dT2
theorem dT3' : Dp fun p : Cf Tri Y × Nn × Nn × Nn => T3 p.1 p.2.1 p.2.2.1 p.2.2.2 := tr dT3
variable {X : Type} [Cd X] {c : X → Cf Tri Y} {a b l : X → Nn}
@[pdf] theorem Dp.T2' (hc : Df c) (ha : Df a) (hb : Df b) : Dp fun x => T2 (c x) (a x) (b x) :=
  Dp.comp dT2' (hc.pair (ha.pair hb))
@[pdf] theorem Dp.T3' (hc : Df c) (hl : Df l) (ha : Df a) (hb : Df b) : Dp fun x => T3 (c x) (l x) (a x) (b x) :=
  Dp.comp dT3' (hc.pair (hl.pair (ha.pair hb)))
@[pdf] theorem Df.pt' {y : X → Y} (ha : Df a) (hy : Df y) (hc : Df c) : Df fun x => pt (a x) (y x) (c x) :=
  Df.comp (trF (A := Nn × Y × Cf Tri Y) (f := fun p => pt p.1 p.2.1 p.2.2) (by df)) (ha.pair (hy.pair hc))
@[pdf] theorem Df.rl' {y : X → Pow (Y × Y)} (ha : Df a) (hy : Df y) (hc : Df c) : Df fun x => rl (a x) (y x) (c x) :=
  Df.comp (trF (A := Nn × Pow (Y × Y) × Cf Tri Y) (f := fun p => rl p.1 p.2.1 p.2.2) (by df)) (ha.pair (hy.pair hc))
end

section
variable {Y : Type} [Int Y]
/-- No object has the number a. -/
def No (c : Cf Tri Y) (a : Nn) : Prop := (∀ x, ¬ c.2.1 (a, x)) ∧ ∀ s, ¬ c.2.2 (a, s)
@[pdf] theorem Dp.No' {X : Type} [Cd X] {c : X → Cf Tri Y} {a : X → Nn} (hc : Df c) (ha : Df a) : Dp fun x => No (c x) (a x) := by
  unfold No; pdf
/-- The numbers used are at least i and below r. -/
def Ok (r i : N) (c : Cf Tri Y) : Prop := (∀ a, LT a (nu i) → No c a) ∧ ∀ a, LE (nu r) a → No c a
theorem dOk (r i : N) : Dp (Ok (Y := Y) r i) := by unfold Ok; pdf
@[pdf] theorem Dp.Ok' {X : Type} [Cd X] {r i : X → N} {c : X → Cf Tri Y} (hr : Df r) (hi : Df i) (hc : Df c) :
    Dp fun x => Ok (r x) (i x) (c x) := by unfold Ok; pdf
omit cM dE in
theorem No.pt {c : Cf Tri Y} {a b : Nn} (h : No c a) (e : a ≠ b) (y : Y) : No (pt b y c) a :=
  ⟨fun x k => k.elim (fun k => e (Prod.mk.inj k).1) (h.1 x), h.2⟩
omit cM dE in
theorem No.rl {c : Cf Tri Y} {a b : Nn} (h : No c a) (e : a ≠ b) (y : Pow (Y × Y)) : No (rl b y c) a :=
  ⟨h.1, fun x k => k.elim (fun k => e (Prod.mk.inj k).1) (h.2 x)⟩
theorem Ok.down {r i : N} {c : Cf Tri Y} (h : Ok r (i+1) c) : Ok r i c :=
  ⟨fun a ha => h.1 a (by rw [nu_S]; exact ha.succ), h.2⟩
theorem Ok.pt {r i : N} {c : Cf Tri Y} (h : Ok r (i+1) c) (hi : i < r) (y : Y) : Ok r i (pt (nu i) y c) :=
  ⟨fun a ha => (h.down.1 a ha).pt (fun e => LT.irrefl _ (e ▸ ha)) y,
    fun a ha => (h.2 a ha).pt (fun e => LT.irrefl (nu i) ((nu_lt hi).trans (by rw [← e]; exact ha))) y⟩
theorem Ok.rl {r i : N} {c : Cf Tri Y} (h : Ok r (i+1) c) (hi : i < r) (y : Pow (Y × Y)) : Ok r i (rl (nu i) y c) :=
  ⟨fun a ha => (h.down.1 a ha).rl (fun e => LT.irrefl _ (e ▸ ha)) y,
    fun a ha => (h.2 a ha).rl (fun e => LT.irrefl (nu i) ((nu_lt hi).trans (by rw [← e]; exact ha))) y⟩

omit W cM dE in
theorem pr_mono {x y x' y' : N} (h : x ≤ x') (k : y ≤ y') : PAProof.pr x y ≤ PAProof.pr x' y' := by
  unfold PAProof.pr
  have := add_le_add h k
  exact add_le_add_left (add_le_add (mul_le_mul this this (zero_le' _) (zero_le' _)) h) 1

omit W cM dE in
/-- The bound for the number of types, with r moves in all and i moves left. -/
theorem C_ex : ∃ C : N → N → N, (Df fun p : N × N => C p.1 p.2) ∧
    (∀ r, C r 0 = mb (PAProof.pr (r+1) (PAProof.pr r r) + 1)) ∧ ∀ r i, C r (i+1) = mb (PAProof.pr (nm 2) (C r i) + 1) :=
  rec_ex (X := N) (A := N) (a0 := fun r => mb (PAProof.pr (r+1) (PAProof.pr r r) + 1))
    (h := fun _ _ y => mb (PAProof.pr (nm 2) y + 1)) (by pdf) (by pdf)
noncomputable def C (r i : N) : N := Classical.choose C_ex r i

variable (P : Pow (Tri × Y)) (R : Pow (Tri × Pow (Y × Y))) {z : Pow (Nn × Cf Tri Y × Cf Tri Y)} {r : N}
  (g : Internal.Game.Good P R z (nu r)) (c0 : Cf Tri Y)
include g
theorem few0 : Few (Ok r 0) (fun c c' => z (nu 0, c, c')) c0 (C r 0) := by
  rw [show C r 0 = _ from (Classical.choose_spec C_ex).2.1 r]
  let F : Cf Tri Y → N → Prop := fun c q => (∃ a b, q = PAProof.pr 0 (PAProof.pr a b) ∧ T2 c (nu a) (nu b)) ∨
    ∃ l a b, q = PAProof.pr (l+1) (PAProof.pr a b) ∧ T3 c (nu l) (nu a) (nu b)
  refine few_of (P := F) (by dsimp only [F]; pdf) fun c c' hc hc' h => ?_
  rw [nu_z, g.zero]
  have half : ∀ {c c' : Cf Tri Y}, Ok r 0 c → (∀ q < PAProof.pr (r+1) (PAProof.pr r r) + 1, F c q → F c' q) →
      (∀ a b, T2 c a b → T2 c' a b) ∧ ∀ l a b, T3 c l a b → T3 c' l a b := by
    intro c c' hc h
    have small : ∀ a, ¬ No c a → ∃ x < r, a = nu x := fun a ha => by
      rcases LE.total (nu r) a with k | k
      · exact (ha (hc.2 a k)).elim
      · exact nu_below r a k
    refine ⟨fun a b k => ?_, fun l a b k => ?_⟩
    · obtain ⟨x, k1, k2⟩ := k
      obtain ⟨a, ha, rfl⟩ := small a fun n => n.1 _ k1
      obtain ⟨b, hb, rfl⟩ := small b fun n => n.1 _ k2
      rcases h _ (lt_succ.mpr (pr_mono (zero_le' _) (pr_mono ha.le hb.le))) (.inl ⟨a, b, rfl, x, k1, k2⟩) with
        ⟨a', b', e, k⟩ | ⟨l', a', b', e, _⟩
      · obtain ⟨_, e⟩ := pr_inj e; obtain ⟨rfl, rfl⟩ := pr_inj e; exact k
      · exact absurd (pr_inj e).1 (lt_succ.mpr (zero_le' _)).ne
    · obtain ⟨s, x, y, k0, k1, k2, k3⟩ := k
      obtain ⟨l, hl, rfl⟩ := small l fun n => n.2 _ k0
      obtain ⟨a, ha, rfl⟩ := small a fun n => n.1 _ k1
      obtain ⟨b, hb, rfl⟩ := small b fun n => n.1 _ k2
      rcases h _ (lt_succ.mpr (pr_mono (add_le_add_left hl.le 1) (pr_mono ha.le hb.le))) (.inr ⟨l, a, b, rfl, s, x, y, k0, k1, k2, k3⟩) with
        ⟨a', b', e, _⟩ | ⟨l', a', b', e, k⟩
      · exact absurd (pr_inj e).1 (lt_succ.mpr (zero_le' _)).ne'
      · obtain ⟨e0, e⟩ := pr_inj e; obtain ⟨rfl, rfl⟩ := pr_inj e
        obtain rfl := add_right_cancel e0; exact k
  have h1 := half hc (c' := c') fun q hq => (h q hq).mp
  have h2 := half hc' (c' := c) fun q hq => (h q hq).mpr
  exact ⟨fun a b => ⟨h1.1 a b, h2.1 a b⟩, fun l a b => ⟨h1.2 l a b, h2.2 l a b⟩⟩

theorem few_step {i : N} (hi : i < r) (h : Few (Ok r i) (fun c c' => z (nu i, c, c')) c0 (C r i)) :
    Few (Ok r (i+1)) (fun c c' => z (nu (i+1), c, c')) c0 (C r (i+1)) := by
  rw [show C r (i+1) = _ from (Classical.choose_spec C_ex).2.2 r i]
  have li := nu_le hi.le
  have ls : LE (Internal.S (nu i)) (nu r) := by rw [← nu_S]; exact nu_le (lt_iff.mp hi)
  obtain ⟨m, ρ, hm, dρ, _, hρ⟩ := reps (dOk r i) (by pdf) h
  let F0 : Cf Tri Y → N → Prop := fun c x => x < m ∧ z (nu i, ρ x, c)
  let F1 : Cf Tri Y → N → Prop := fun c x => x < m ∧ ∃ y, P (c.1, y) ∧ z (nu i, ρ x, pt (nu i) y c)
  let F2 : Cf Tri Y → N → Prop := fun c x => x < m ∧ ∃ y, R (c.1, y) ∧ z (nu i, ρ x, rl (nu i) y c)
  let F : Cf Tri Y → N → Prop := fun c q => (∃ x, q = PAProof.pr (nm 0) x ∧ F0 c x) ∨
    (∃ x, q = PAProof.pr (nm 1) x ∧ F1 c x) ∨ ∃ x, q = PAProof.pr (nm 2) x ∧ F2 c x
  refine few_of (P := F) (by dsimp only [F, F0, F1, F2]; pdf) fun c c' hc hc' h => ?_
  rw [nu_S, g.suc ls]
  have ne : ∀ {j k : ℕ} {x y : N}, j ≠ k → PAProof.pr (nm j) x ≠ PAProof.pr (nm k) y := fun hj e => hj (nm_inj (pr_inj e).1)
  have half : ∀ {c c' : Cf Tri Y}, (∀ q < PAProof.pr (nm 2) (C r i) + 1, F c q → F c' q) →
      (∀ x, F0 c x → F0 c' x) ∧ (∀ x, F1 c x → F1 c' x) ∧ ∀ x, F2 c x → F2 c' x := by
    intro c c' h
    refine ⟨fun x k => ?_, fun x k => ?_, fun x k => ?_⟩
    · rcases h _ (lt_succ.mpr (pr_mono (zero_le' _) (k.1.le.trans hm))) (.inl ⟨x, rfl, k⟩) with ⟨x', e, k⟩ | ⟨x', e, k⟩ | ⟨x', e, k⟩
      · rw [(pr_inj e).2]; exact k
      · exact (ne (j := 0) (k := 1) (by decide) e).elim
      · exact (ne (j := 0) (k := 2) (by decide) e).elim
    · rcases h _ (lt_succ.mpr (pr_mono ⟨1, rfl⟩ (k.1.le.trans hm))) (.inr (.inl ⟨x, rfl, k⟩)) with ⟨x', e, k⟩ | ⟨x', e, k⟩ | ⟨x', e, k⟩
      · exact (ne (by decide) e).elim
      · rw [(pr_inj e).2]; exact k
      · exact (ne (by decide) e).elim
    · rcases h _ (lt_succ.mpr (pr_mono le_rfl (k.1.le.trans hm))) (.inr (.inr ⟨x, rfl, k⟩)) with ⟨x', e, k⟩ | ⟨x', e, k⟩ | ⟨x', e, k⟩
      · exact (ne (by decide) e).elim
      · exact (ne (by decide) e).elim
      · rw [(pr_inj e).2]; exact k
  obtain ⟨a0, a1, a2⟩ := half (c := c) (c' := c') fun q hq => (h q hq).mp
  obtain ⟨_, b1, b2⟩ := half (c := c') (c' := c) fun q hq => (h q hq).mpr
  have join : ∀ {x u v}, z (nu i, ρ x, u) → z (nu i, ρ x, v) → z (nu i, u, v) := fun h k =>
    g.trans _ li _ _ _ (g.symm _ li _ _ h) k
  refine ⟨?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨y, hy, k⟩ := hρ c hc.down; exact join k (a0 y ⟨hy, k⟩).2
  · obtain ⟨y, hy, k⟩ := hρ _ (hc.pt hi x)
    obtain ⟨_, w, hw, k'⟩ := a1 y ⟨hy, x, hx, k⟩; exact ⟨w, hw, join k k'⟩
  · obtain ⟨y, hy, k⟩ := hρ _ (hc'.pt hi x)
    obtain ⟨_, w, hw, k'⟩ := b1 y ⟨hy, x, hx, k⟩; exact ⟨w, hw, join k' k⟩
  · obtain ⟨y, hy, k⟩ := hρ _ (hc.rl hi x)
    obtain ⟨_, w, hw, k'⟩ := a2 y ⟨hy, x, hx, k⟩; exact ⟨w, hw, join k k'⟩
  · obtain ⟨y, hy, k⟩ := hρ _ (hc'.rl hi x)
    obtain ⟨_, w, hw, k'⟩ := b2 y ⟨hy, x, hx, k⟩; exact ⟨w, hw, join k' k⟩

theorem few_all : Few (Ok r r) (fun c c' => z (nu r, c, c')) c0 (C r r) := by
  have dC := (Classical.choose_spec C_ex).1
  have d0 := Df.at0 c0
  refine ind (P := fun i => i ≤ r → Few (Ok r i) (fun c c' => z (nu i, c, c')) c0 (C r i)) (by unfold Few C; pdf)
    (fun _ => few0 P R g c0) (fun i ih hi => few_step P R g c0 (lt_iff.mpr hi) (ih ((lt_succ.mpr le_rfl).le.trans hi))) r le_rfl

/-- The position without objects. -/
def nil (p : Tri) : Cf Tri Y := (p, ⟨fun _ => False, .const _⟩, ⟨fun _ => False, .const _⟩)
omit g in
theorem pick {n : N} (hn : n = mb (mb (C r r))) (p0 : Tri) (g : Internal.Game.Good P R z (nu r)) : ∃ a b c d, a < b ∧ b < c ∧ c < d ∧ d ≤ n ∧
    z (nu r, nil (nu a, nu b, nu c), nil (nu b, nu c, nu d)) := by
  have li := LE.refl (nu r)
  obtain ⟨m, ρ, hm, dρ, _, hρ⟩ := reps (dOk r r) (by pdf) (few_all P R g (nil p0))
  have ok : ∀ p, Ok r r (nil (Y := Y) p) := fun p => ⟨fun a _ => ⟨fun _ => id, fun _ => id⟩, fun a _ => ⟨fun _ => id, fun _ => id⟩⟩
  have dn : Df fun p : Tri => nil (Y := Y) p := trF (by unfold nil; df)
  obtain ⟨a, b, c, d, h1, h2, h3, h4, x, k, k'⟩ := four (C r r)
    (T := fun p x => x < m ∧ z (nu r, ρ x, nil (nu p.1, nu p.2.1, nu p.2.2)))
    (by have := Df.comp (g := fun p : Tri => nil (Y := Y) p) dn
          (f := fun p : (N × N × N) × N => (nu p.1.1, nu p.1.2.1, nu p.1.2.2)) (by pdf)
        pdf)
    fun p => by
      obtain ⟨x, hx, k⟩ := hρ _ (ok (nu p.1, nu p.2.1, nu p.2.2)); exact ⟨x, hx.trans_le hm, hx, k⟩
  exact ⟨a, b, c, d, h1, h2, h3, hn ▸ h4, g.trans _ li _ _ _ (g.symm _ li _ _ k.2) k'.2⟩
end
end PAProof.Mc
