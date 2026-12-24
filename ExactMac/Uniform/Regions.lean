import ExactMac.Uniform.Tail

/-!
# The regions, for rays up to a number of the model

The cuts take the values 0, 1, 2, 3 and depend on numbers of the model.
Conditions on rays are bounded statements inside the model.
-/

namespace ExactMac.Internal.Uniform
variable [G : Gnd]

theorem not_le_lt {a b : N} (h : ¬ LE a b) : LT b a := (LE.total a b).resolve_left h
theorem lt_not_le {a b : N} (h : LT a b) : ¬ LE b a := fun k => LT.irrefl a (LE.trans h k)

/-- A cut inside the model with values at most three. -/
structure Cut (h : N → ℕ) : Prop where
  bd : ∀ i, h i ≤ 3
  d : ∀ k, Dp fun i => k < h i
theorem Cut.pred {h : N → ℕ} (c : Cut h) : Cut fun i => h i - 1 :=
  ⟨fun i => by have := c.bd i; omega, fun k => (c.d (k+1)).congr fun i => by omega⟩

open Classical in
/-- 0 up to b, then 1 up to c, then 2. -/
noncomputable def low (b c i : N) : ℕ := if LE i b then 0 else if LE i c then 1 else 2
open Classical in
/-- 0 up to b, then 1 up to c, then 2 up to d, then 3. -/
noncomputable def high (b c d i : N) : ℕ :=
  if LE i b then 0 else if LE i c then 1 else if LE i d then 2 else 3

theorem dlow {A : Type} [Int A] {b c i : A → N} (hb : Df b) (hc : Df c) (hi : Df i) (k : ℕ) :
    Dp fun a => k < low (b a) (c a) (i a) := by
  have : Dp fun a => ¬ LE (i a) (b a) ∧ (k < 1 ∨ (¬ LE (i a) (c a) ∧ k < 2)) := by df
  refine this.congr fun a => ?_
  unfold low; split_ifs <;> simp_all <;> omega
theorem dhigh {A : Type} [Int A] {b c d i : A → N} (hb : Df b) (hc : Df c) (hd : Df d) (hi : Df i)
    (k : ℕ) : Dp fun a => k < high (b a) (c a) (d a) (i a) := by
  have : Dp fun a => ¬ LE (i a) (b a) ∧ (k < 1 ∨ (¬ LE (i a) (c a) ∧
    (k < 2 ∨ (¬ LE (i a) (d a) ∧ k < 3)))) := by df
  refine this.congr fun a => ?_
  unfold high; split_ifs <;> simp_all <;> omega
theorem cut_low (b c : N) : Cut (low b c) :=
  ⟨fun i => by unfold low; split_ifs <;> omega, dlow (.const _) (.const _) .id'⟩
theorem cut_high (b c d : N) : Cut (high b c d) :=
  ⟨fun i => by unfold high; split_ifs <;> omega, dhigh (.const _) (.const _) (.const _) .id'⟩

theorem high_zero (b c d i : N) : high b c d i = 0 ↔ LE i b := by
  unfold high; split_ifs <;> simp_all
theorem high_next {b c d : N} (bc : LT b c) : (fun i => high b c d i - 1) = low c d := by
  funext i
  have : LE i b → LE i c := fun h => h.trans bc.le
  unfold high low; split_ifs <;> simp_all

variable [H : Twr] {Γ : Graph}
open Graph Act ZFF.EF

/-- Vertices outside the hidden heights h. -/
def region (Γ : Graph) (h : N → ℕ) (c : Cut h) : Reg Γ where
  V := ⟨fun w => ¬ ∃ k, k < 3 ∧ (k < h (Γ.col w).1 ∧ (Γ.col w).2.1 = num k),
    Dp.not (Dp.fin (fun k => by have := c.d k; df) 3)⟩
  cl g w k := by change ¬ _; rw [g.col]; exact k

theorem region_iff {h : N → ℕ} {c : Cut h} {w : Γ.W} :
    (region Γ h c).V w ↔ ∀ k, k < h (Γ.col w).1 → (Γ.col w).2.1 ≠ num k :=
  ⟨fun a k l q => a ⟨k, by have := c.bd (Γ.col w).1; omega, l, q⟩,
    fun a ⟨k, _, l, q⟩ => a k l q⟩

theorem region_near {h : N → ℕ} (c : Cut h) (v : Γ.W) (k : Near (region Γ h c).V v) :
    (region Γ _ c.pred).V v := by
  refine region_iff.mpr fun m hm q => ?_
  rcases k with k | ⟨w, k, e⟩
  · exact region_iff.mp k m (by omega) q
  · obtain ⟨f1, f2⟩ := Γ.edge_fit e
    have k := region_iff.mp k
    rw [← f1] at k
    rcases f2 with f2 | f2
    · rcases m with _ | m
      · exact S_ne _ (f2.symm.trans q)
      · exact k m (by omega) (S_inj (f2.symm.trans q))
    · exact k (m+1) (by omega) (f2.trans (congrArg S q))

theorem region_up {h : N → ℕ} (c : Cut h) (w : Γ.W) (k : (region Γ _ c.pred).V w) (z : Γ.W)
    (e : Γ.col z = ((Γ.col w).1, S (Γ.col w).2.1, Γ.j zero Γ.a0)) : (region Γ h c).V z := by
  have k := region_iff.mp k
  refine region_iff.mpr fun m hm q => ?_
  rw [e] at q hm
  rcases m with _ | m
  · exact S_ne _ q
  · exact k m (by change _ < h _ - 1; exact Nat.lt_sub_of_add_lt hm) (S_inj q)

theorem region_vis {h : N → ℕ} (c : Cut h) {b : N} (hb : LE b ht) (h0 : ∀ i, LT b i → 0 < h i)
    (w : Γ.W) (k : (region Γ h c).V w) : ∃ s : T b, (Γ.col w).2.2 = Γ.j b s := by
  have ok := Γ.col_ok w
  have hi := Γ.ok_ray _ ok
  rcases num_cases (Γ.col w).2.1 with q | ⟨m, q⟩
  · have ib : LE (Γ.col w).1 b := by
      by_contra l
      exact region_iff.mp k 0 (h0 _ (not_le_lt l)) q
    rw [show Γ.col w = ((Γ.col w).1, zero, (Γ.col w).2.2) from Prod.ext rfl (Prod.ext q rfl)] at ok
    obtain ⟨s, hs⟩ := Γ.tip_ok _ hi _ ok
    obtain ⟨t, ht⟩ := Γ.j_mono _ b ib hb s
    exact ⟨t, hs.trans ht.symm⟩
  · rw [show Γ.col w = ((Γ.col w).1, S m, (Γ.col w).2.2) from Prod.ext rfl (Prod.ext q rfl)] at ok
    obtain ⟨t, ht⟩ := Γ.j_mono zero b (zero_le _) hb Γ.a0
    exact ⟨t, ((Γ.ok_high _ hi _ _).mp ok).trans ht.symm⟩

theorem region_tips {h : N → ℕ} (c : Cut h) {b : N} (h0 : h b = 0) (α : T b) (v : Γ.W)
    (e : Γ.col v = (b, zero, Γ.j b α)) : (region Γ h c).V v :=
  region_iff.mpr fun k l => by rw [e] at l; change _ < h b at l; omega

theorem power_step {a b : N} (ab : LT a b) (hb : LE b ht) {h : N → ℕ} (c : Cut h)
    (h0 : ∀ i, h i = 0 ↔ LE i b) :
    DT Γ (Sup Γ (Rec a (region Γ h c))) (Rec b (region Γ _ c.pred)) := by
  obtain ⟨k, rfl, ak⟩ := LE.pred ab
  exact power hb ak (region_near c)
    (region_vis c hb fun i l => Nat.pos_of_ne_zero fun e => lt_not_le l ((h0 i).mp e))
    (region_up c) (region_tips c ((h0 _).mpr (.refl _)))

/-! ## The colour change on rays above d -/

def Slide (Γ : Graph) (d : N) (x y : Col) : Prop := Γ.ok x ∧ Γ.ok y ∧
  ((LE x.1 d ∧ x = y) ∨ (¬ LE x.1 d ∧ x.2.1 ≠ zero ∧ y = (x.1, S x.2.1, x.2.2)))

theorem Slide.ray {d : N} {x y : Col} (h : Slide Γ d x y) : x.1 = y.1 := by
  rcases h.2.2 with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl

theorem slide_shades (d : N) : Γ.Shades (Slide Γ d) where
  d := by unfold Slide; df
  okl h := h.1
  okr h := h.2.1
  uniq {a b c} h k := by
    rcases h.2.2 with ⟨l, q⟩ | ⟨l, _, q⟩ <;> rcases k.2.2 with ⟨l', q'⟩ | ⟨l', _, q'⟩
    · exact q.symm.trans q'
    · exact absurd l l'
    · exact absurd l' l
    · exact q.trans q'.symm
  inj {a b c} h k := by
    have r := h.ray.trans k.ray.symm
    rcases h.2.2 with ⟨l, q⟩ | ⟨l, _, q⟩ <;> rcases k.2.2 with ⟨l', q'⟩ | ⟨l', _, q'⟩
    · exact q.trans q'.symm
    · exact absurd (r ▸ l) l'
    · exact absurd (r ▸ l') l
    · obtain ⟨h1, h2⟩ := Prod.mk.inj (q.symm.trans q')
      obtain ⟨h2, h3⟩ := Prod.mk.inj h2
      exact Prod.ext h1 (Prod.ext (S_inj h2) h3)
  fit {a b c e} h k := by
    by_cases ij : a.1 = c.1
    · rcases h.2.2 with ⟨l, r⟩ | ⟨l, _, r⟩ <;> rcases k.2.2 with ⟨l', r'⟩ | ⟨l', _, r'⟩
      · rw [r, r']
      · exact absurd (ij ▸ l) l'
      · exact absurd (ij ▸ l') l
      · rw [r, r']; unfold Fit
        exact and_congr Iff.rfl (or_congr ⟨congrArg S, S_inj⟩ ⟨congrArg S, S_inj⟩)
    · exact iff_of_false (fun f => ij f.1) fun f => ij (h.ray.trans (f.1.trans k.ray.symm))

theorem slide_step {a b c d : N} (bc : LT b c) (cd : LT c d) :
    DT Γ (Rec a (region Γ _ (cut_low b c))) (Rec a (region Γ _ (cut_high b c d))) := by
  obtain ⟨θ, mt, _, t1, t2⟩ := Graph.lift (slide_shades (Γ := Γ) d) Finite.em
    ⟨fun h => h.elim, fun h => h.elim, fun h => h.elim⟩
  have same : ∀ i, LE i d → low b c i = high b c d i := by
    intro i h; unfold low high; split_ifs <;> rfl
  have big : ∀ i, ¬ LE i d → low b c i = 2 ∧ high b c d i = 3 := by
    intro i h
    have h1 : ¬ LE i c := fun k => h (k.trans cd.le)
    have h2 : ¬ LE i b := fun k => h1 (k.trans bc.le)
    simp [low, high, h, h1, h2]
  have hs : ∀ x y, θ (x, y) → Slide Γ d (Γ.col x) (Γ.col y) := fun x y h => mt.colors h
  refine shift_transport (E1 := region Γ _ (cut_low b c).pred)
    (E2 := region Γ _ (cut_high b c d).pred) (R := Slide Γ d) (θ := θ)
    ⟨slide_shades d, mt, ?_, ?_, ?_, ?_, region_near _, region_near _⟩
  · intro x hx
    refine t1 x ?_
    have ok := Γ.col_ok x
    have hi := Γ.ok_ray _ ok
    by_cases id : LE (Γ.col x).1 d
    · exact ⟨_, ok, ok, .inl ⟨id, rfl⟩⟩
    · have nz : (Γ.col x).2.1 ≠ zero := region_iff.mp hx 0 (by
        have := (big _ id).1; beta_reduce; omega)
      refine ⟨((Γ.col x).1, S (Γ.col x).2.1, (Γ.col x).2.2), ok, ?_, .inr ⟨id, nz, rfl⟩⟩
      obtain ⟨m, hm⟩ := (num_cases _).resolve_left nz
      rw [show Γ.col x = ((Γ.col x).1, S m, (Γ.col x).2.2) from Prod.ext rfl (Prod.ext hm rfl)] at ok
      exact (Γ.ok_high _ hi _ _).mpr ((Γ.ok_high _ hi _ _).mp ok)
  · intro y hy
    refine t2 y ?_
    have ok := Γ.col_ok y
    have hi := Γ.ok_ray _ ok
    by_cases id : LE (Γ.col y).1 d
    · exact ⟨_, ok, ok, .inl ⟨id, rfl⟩⟩
    · have hh := region_iff.mp hy
      have b2 := (big _ id).2
      obtain ⟨m, hm⟩ := (num_cases _).resolve_left (hh 0 (by beta_reduce; omega))
      have mz : m ≠ zero := fun e => hh 1 (by beta_reduce; omega) (hm.trans (congrArg S e))
      obtain ⟨m', hm'⟩ := (num_cases _).resolve_left mz
      have ok' := ok
      rw [show Γ.col y = ((Γ.col y).1, S m, (Γ.col y).2.2) from Prod.ext rfl (Prod.ext hm rfl)] at ok'
      refine ⟨((Γ.col y).1, m, (Γ.col y).2.2), ?_, ok,
        .inr ⟨id, mz, Prod.ext rfl (Prod.ext hm rfl)⟩⟩
      rw [hm']; exact (Γ.ok_high _ hi _ _).mpr ((Γ.ok_high _ hi _ _).mp ok')
  · intro x y h
    rw [region_iff, region_iff]
    rcases (hs x y h).2.2 with ⟨l, q⟩ | ⟨l, nz, q⟩
    · rw [← q, same _ l]
    · rw [q]; dsimp only; rw [(big _ l).1, (big _ l).2]
      constructor
      · intro k m hm r
        rcases m with _ | m
        · exact S_ne _ r
        · exact k m (by omega) (S_inj r)
      · exact fun k m hm r => k (m+1) (by omega) (congrArg S r)
  · intro x y h
    rw [region_iff, region_iff]
    rcases (hs x y h).2.2 with ⟨l, q⟩ | ⟨l, nz, q⟩
    · rw [← q]; beta_reduce; rw [same _ l]
    · rw [q]; dsimp only; rw [(big _ l).1, (big _ l).2]
      constructor
      · intro k m hm r
        rcases m with _ | m
        · exact S_ne _ r
        · exact k m (by omega) (S_inj r)
      · exact fun k m hm r => k (m+1) (by omega) (congrArg S r)
end ExactMac.Internal.Uniform
