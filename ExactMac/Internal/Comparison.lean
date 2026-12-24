import ExactMac.Internal.Tail
import ZFF.Pigeonhole
import ZFF.Cutoffs
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Powerset
import Mathlib.SetTheory.Cardinal.Finite

/-!
# The comparisons at every finite depth

The graph, records and supports are all built inside the given model of
Mac, which may be ill-founded. The combinatorics compares a set of records
with its supported power set for each finite number of moves.
-/

namespace ExactMac.Internal
variable [G : Gnd] {n : ℕ} (Γ : Graph n)
open Graph Act ZFF.EF ZFF.Ray

/-- Vertices outside the hidden heights h. -/
def region (h : ℕ → ℕ) : Reg Γ where
  V := ⟨fun w => ¬ ∃ i, i < n+1 ∧ ∃ k, k < h i ∧ (Γ.col w).1 = num i ∧ (Γ.col w).2.1 = num k,
    Dp.not (Dp.fin (fun i => Dp.fin (fun k => by df) (h i)) (n+1))⟩
  cl g w k := by
    change ¬ _
    rw [g.col]; exact k

variable {Γ}
theorem region_iff {h : ℕ → ℕ} {w : Γ.W} {i : ℕ} (hi : i ≤ n) (e : (Γ.col w).1 = num i) :
    (region Γ h).V w ↔ ∀ k, k < h i → (Γ.col w).2.1 ≠ num k := by
  constructor
  · exact fun a k l q => a ⟨i, by omega, k, l, e, q⟩
  · rintro a ⟨j, _, k, l, q, q'⟩
    obtain rfl := num_inj (e.symm.trans q)
    exact a k l q'

theorem region_near (h : ℕ → ℕ) (v : Γ.W) (k : Near (region Γ h).V v) :
    (region Γ fun i => h i - 1).V v := by
  obtain ⟨i, hi, ei⟩ := Γ.ok_ray _ (Γ.col_ok v)
  refine (region_iff hi ei).mpr fun m hm q => ?_
  rcases k with k | ⟨w, k, e⟩
  · exact (region_iff hi ei).mp k m (by omega) q
  · obtain ⟨f1, f2⟩ := Γ.edge_fit e
    have k := (region_iff hi (f1.symm.trans ei)).mp k
    rcases f2 with f2 | f2
    · rcases m with _ | m
      · exact S_ne _ (f2.symm.trans q)
      · exact k m (by omega) (S_inj (f2.symm.trans q))
    · exact k (m+1) (by omega) (f2.trans (congrArg S q))

theorem region_up (h : ℕ → ℕ) (w : Γ.W) (k : (region Γ fun i => h i - 1).V w) (z : Γ.W)
    (c : Γ.col z = ((Γ.col w).1, S (Γ.col w).2.1, Γ.j 0 Γ.a0)) : (region Γ h).V z := by
  obtain ⟨i, hi, ei⟩ := Γ.ok_ray _ (Γ.col_ok w)
  have k := (region_iff hi ei).mp k
  refine (region_iff hi (by rw [c]; exact ei)).mpr fun m hm q => ?_
  rw [c] at q
  rcases m with _ | m
  · exact S_ne _ q
  · exact k m (by omega) (S_inj q)

theorem region_vis {h : ℕ → ℕ} {b : ℕ} (hb : b ≤ n) (h0 : ∀ i, b < i → 0 < h i) (w : Γ.W)
    (k : (region Γ h).V w) : ∃ s : T b, (Γ.col w).2.2 = Γ.j b s := by
  obtain ⟨i, hi, ei⟩ := Γ.ok_ray _ (Γ.col_ok w)
  have ok := Γ.col_ok w
  have e : Γ.col w = (num i, (Γ.col w).2.1, (Γ.col w).2.2) := Prod.ext ei rfl
  rcases num_cases (Γ.col w).2.1 with q | ⟨m, q⟩
  · have ib : i ≤ b := by
      by_contra l
      exact (region_iff hi ei).mp k 0 (h0 i (by omega)) q
    rw [e, q] at ok
    obtain ⟨s, hs⟩ := Γ.tip_ok i hi _ ok
    obtain ⟨t, ht⟩ := Γ.j_mono i b ib hb s
    exact ⟨t, hs.trans ht.symm⟩
  · rw [e, q] at ok
    obtain ⟨t, ht⟩ := Γ.j_mono 0 b (by omega) hb Γ.a0
    exact ⟨t, ((Γ.ok_high i hi _ _).mp ok).trans ht.symm⟩

theorem region_tips {h : ℕ → ℕ} {b : ℕ} (hb : b ≤ n) (h0 : h b = 0) (α : T b) (v : Γ.W)
    (c : Γ.col v = (num b, zero, Γ.j b α)) : (region Γ h).V v :=
  (region_iff hb (by rw [c])).mpr fun k l => by omega

theorem power_step {a b : ℕ} (ab : a < b) (hb : b ≤ n) (h : ℕ → ℕ) (h0 : ∀ i, h i = 0 ↔ i ≤ b) :
    Nonempty (Transport (sframe Γ (Sup Γ (Rec a (region Γ h))))
      (sframe Γ (Rec b (region Γ fun i => h i - 1)))) := by
  obtain ⟨k, rfl⟩ : ∃ k, b = k + 1 := ⟨b - 1, by omega⟩
  exact power hb (by omega) (region_near h)
    (region_vis hb fun i l => Nat.pos_of_ne_zero fun e => by have := (h0 i).mp e; omega)
    (region_up h) (region_tips hb ((h0 _).mpr le_rfl))

/-! ## The colour change on rays above d -/

def Slide (Γ : Graph n) (d : ℕ) (x y : Col n) : Prop := Γ.ok x ∧ Γ.ok y ∧
  ∃ i, i < n+1 ∧ x.1 = num i ∧ ((i ≤ d ∧ x = y) ∨
    (d < i ∧ x.2.1 ≠ zero ∧ y = (x.1, S x.2.1, x.2.2)))

theorem Slide.at {d i : ℕ} {x y : Col n} (h : Slide Γ d x y) (e : x.1 = num i) :
    y.1 = num i ∧ ((i ≤ d ∧ x = y) ∨ (d < i ∧ x.2.1 ≠ zero ∧ y = (x.1, S x.2.1, x.2.2))) := by
  obtain ⟨_, _, j, _, q, k⟩ := h
  obtain rfl := num_inj (e.symm.trans q)
  refine ⟨?_, k⟩
  rcases k with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> exact e

theorem Slide.ray {d : ℕ} {x y : Col n} (h : Slide Γ d x y) : ∃ i, i ≤ n ∧ x.1 = num i ∧ y.1 = num i := by
  obtain ⟨i, l, e⟩ := Γ.ok_ray _ h.1
  exact ⟨i, l, e, (h.at e).1⟩

theorem slide_shades (d : ℕ) : Γ.Shades (Slide Γ d) where
  d := by
    have : ∀ i, Dp fun p : Col n × Col n => p.1.1 = num i ∧ ((i ≤ d ∧ p.1 = p.2) ∨
        (d < i ∧ p.1.2.1 ≠ zero ∧ p.2 = (p.1.1, S p.1.2.1, p.1.2.2))) := by intro i; df
    have := Dp.fin this (n+1)
    unfold Slide; df [this]
  okl h := h.1
  okr h := h.2.1
  uniq {a b c} h k := by
    obtain ⟨i, _, e, _⟩ := h.ray
    rcases (h.at e).2 with ⟨l, q⟩ | ⟨l, _, q⟩ <;> rcases (k.at e).2 with ⟨l', q'⟩ | ⟨l', _, q'⟩
    · exact q.symm.trans q'
    · omega
    · omega
    · exact q.trans q'.symm
  inj {a b c} h k := by
    obtain ⟨i, _, e, e'⟩ := h.ray
    obtain ⟨j, _, f, f'⟩ := k.ray
    obtain rfl := num_inj (e'.symm.trans f')
    rcases (h.at e).2 with ⟨l, q⟩ | ⟨l, _, q⟩ <;> rcases (k.at f).2 with ⟨l', q'⟩ | ⟨l', _, q'⟩
    · exact q.trans q'.symm
    · omega
    · omega
    · have := q.symm.trans q'
      obtain ⟨h1, h2⟩ := Prod.mk.inj this
      obtain ⟨h2, h3⟩ := Prod.mk.inj h2
      exact Prod.ext h1 (Prod.ext (S_inj h2) h3)
  fit {a b c e} h k := by
    obtain ⟨i, _, p, p'⟩ := h.ray
    obtain ⟨j, _, q, q'⟩ := k.ray
    by_cases ij : i = j
    · subst ij
      rcases (h.at p).2 with ⟨l, r⟩ | ⟨l, _, r⟩ <;> rcases (k.at q).2 with ⟨l', r'⟩ | ⟨l', _, r'⟩
      · rw [r, r']
      · omega
      · omega
      · rw [r, r']; unfold Fit
        exact and_congr Iff.rfl (or_congr ⟨congrArg S, S_inj⟩ ⟨congrArg S, S_inj⟩)
    · refine iff_of_false (fun f => ij (num_inj (p.symm.trans (f.1.trans q))))
        fun f => ij (num_inj (p'.symm.trans (f.1.trans q')))

theorem slide_step {a b c d : ℕ} (bc : b < c) (cd : c < d) :
    Nonempty (Transport (sframe Γ (Rec a (region Γ (low b c))))
      (sframe Γ (Rec a (region Γ (highCut b c d))))) := by
  obtain ⟨θ, mt, _, t1, t2⟩ := Graph.lift (slide_shades (Γ := Γ) d) Finite.em
    ⟨fun h => h.elim, fun h => h.elim, fun h => h.elim⟩
  have same : ∀ i, i ≤ d → low b c i = highCut b c d i := by
    intro i h; unfold low highCut; (repeat' split) <;> omega
  have big : ∀ i, d < i → low b c i = 2 ∧ highCut b c d i = 3 := by
    intro i h; unfold low highCut; constructor <;> (repeat' split) <;> omega
  have hs : ∀ x y, θ (x, y) → Slide Γ d (Γ.col x) (Γ.col y) := fun x y h => mt.colors h
  refine shift_transport (E1 := region Γ fun i => low b c i - 1)
    (E2 := region Γ fun i => highCut b c d i - 1) (R := Slide Γ d) (θ := θ)
    ⟨slide_shades d, mt, ?_, ?_, ?_, ?_, region_near _, region_near _⟩
  · intro x hx
    refine t1 x ?_
    obtain ⟨i, hi, ei⟩ := Γ.ok_ray _ (Γ.col_ok x)
    by_cases id : i ≤ d
    · exact ⟨_, Γ.col_ok x, Γ.col_ok x, i, by omega, ei, .inl ⟨id, rfl⟩⟩
    · have nz : (Γ.col x).2.1 ≠ zero := (region_iff hi ei).mp hx 0 (by
        have := (big i (by omega)).1; beta_reduce; omega)
      refine ⟨((Γ.col x).1, S (Γ.col x).2.1, (Γ.col x).2.2), Γ.col_ok x, ?_, i, by omega, ei,
        .inr ⟨by omega, nz, rfl⟩⟩
      obtain ⟨m, hm⟩ := (num_cases _).resolve_left nz
      have ok := Γ.col_ok x
      rw [show Γ.col x = (num i, S m, (Γ.col x).2.2) from Prod.ext ei (Prod.ext hm rfl)] at ok
      rw [ei]; exact (Γ.ok_high i hi _ _).mpr ((Γ.ok_high i hi _ _).mp ok)
  · intro y hy
    refine t2 y ?_
    obtain ⟨i, hi, ei⟩ := Γ.ok_ray _ (Γ.col_ok y)
    by_cases id : i ≤ d
    · exact ⟨_, Γ.col_ok y, Γ.col_ok y, i, by omega, ei, .inl ⟨id, rfl⟩⟩
    · have hh := (region_iff hi ei).mp hy
      have b2 := (big i (by omega)).2
      obtain ⟨m, hm⟩ := (num_cases _).resolve_left (hh 0 (by beta_reduce; omega))
      have mz : m ≠ zero := fun e => hh 1 (by beta_reduce; omega) (hm.trans (congrArg S e))
      obtain ⟨m', hm'⟩ := (num_cases _).resolve_left mz
      have ok := Γ.col_ok y
      rw [show Γ.col y = (num i, S m, (Γ.col y).2.2) from Prod.ext ei (Prod.ext hm rfl)] at ok
      refine ⟨(num i, m, (Γ.col y).2.2), ?_, Γ.col_ok y, i, by omega, rfl,
        .inr ⟨by omega, mz, Prod.ext ei (Prod.ext hm rfl)⟩⟩
      rw [hm']; exact (Γ.ok_high i hi _ _).mpr ((Γ.ok_high i hi _ _).mp ok)
  · intro x y h
    obtain ⟨i, hi, e, e'⟩ := (hs x y h).ray
    rw [region_iff hi e, region_iff hi e']
    rcases ((hs x y h).at e).2 with ⟨l, q⟩ | ⟨l, nz, q⟩
    · rw [q, same i l]
    · rw [q, (big i l).1, (big i l).2]
      constructor
      · intro k m hm r
        rcases m with _ | m
        · exact S_ne _ r
        · exact k m (by omega) (S_inj r)
      · exact fun k m hm r => k (m+1) (by omega) (congrArg S r)
  · intro x y h
    obtain ⟨i, hi, e, e'⟩ := (hs x y h).ray
    rw [region_iff hi e, region_iff hi e']
    rcases ((hs x y h).at e).2 with ⟨l, q⟩ | ⟨l, nz, q⟩
    · rw [q]; beta_reduce; rw [same i l]
    · rw [q]; beta_reduce; rw [(big i l).1, (big i l).2]
      constructor
      · intro k m hm r
        rcases m with _ | m
        · exact S_ne _ r
        · exact k m (by omega) (S_inj r)
      · exact fun k m hm r => k (m+1) (by omega) (congrArg S r)

/-- For a finite set of colours there is a bound N such that every colouring of
increasing triples up to N repeats a colour on two consecutive triples. -/
theorem finite_triples (α : Type) [_root_.Finite α] : ∃ N, ∀ f : ℕ → ℕ → ℕ → α,
    ∃ a b c d, a < b ∧ b < c ∧ c < d ∧ d ≤ N ∧ f a b c = f b c d := by
  classical
  refine ⟨Nat.card (Set (Set α)), fun f => ?_⟩
  set N := Nat.card (Set (Set α)) with hN
  let H : ℕ → ℕ → Set α := fun i j => {v | ∃ k, j < k ∧ k ≤ N ∧ f i j k = v}
  let J : ℕ → Set (Set α) := fun i => {s | ∃ j, i < j ∧ j ≤ N ∧ H i j = s}
  haveI : Fintype (Set (Set α)) := Fintype.ofFinite _
  obtain ⟨x, y, ne, e⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (N+1) => J i) (by rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, ← hN]; omega)
  have key : ∀ a b : ℕ, a < b → b ≤ N → J a = J b →
      ∃ a b c d, a < b ∧ b < c ∧ c < d ∧ d ≤ N ∧ f a b c = f b c d := by
    intro a b ab bN e
    have h1 : H a b ∈ J a := ⟨b, ab, bN, rfl⟩
    rw [e] at h1
    obtain ⟨c, bc, cN, h2⟩ := h1
    have h3 : f a b c ∈ H a b := ⟨c, bc, cN, rfl⟩
    rw [← h2] at h3
    obtain ⟨d, cd, dN, h4⟩ := h3
    exact ⟨a, b, c, d, ab, bc, cd, dN, h4.symm⟩
  have xl := x.isLt; have yl := y.isLt
  rcases Nat.lt_or_gt_of_ne (fun h => ne (Fin.ext h)) with l | l
  · exact key x y l (by omega) e
  · exact key y x l (by omega) e.symm

/-- The same for colourings that may depend on the bound. -/
theorem bounded_triples {α : Type} (h : ZFF.FiniteCover α) (f : ℕ → ℕ → ℕ → ℕ → α) :
    ∃ N a b c d, a < b ∧ b < c ∧ c < d ∧ d ≤ N ∧ f N a b c = f N b c d := by
  haveI : _root_.Finite α := by
    obtain ⟨l, hl⟩ := h
    exact Set.finite_univ_iff.mp (l.finite_toSet.subset fun a _ => hl a)
  obtain ⟨N, hN⟩ := finite_triples α
  exact ⟨N, hN (f N)⟩

/-- All finite comparisons are realized inside the given model of Mac. -/
theorem comparisons (k : ℕ) : ∃ A : GraphLimit.Sorted, color k A.points = color k A.sets := by
  let Γ : ∀ n, Graph n := fun n => Classical.choice (exists_graph n)
  obtain ⟨n, a, b, c, d, ab, bc, cd, dn, e⟩ := bounded_triples (finiteColor k)
    fun n i j l => color k (sframe (Γ n) (Rec i (region (Γ n) (low j l))))
  let V := region (Γ n) (highCut b c d)
  obtain ⟨L⟩ := slide_step (Γ := Γ n) (a := a) bc cd
  obtain ⟨P⟩ := power_step (Γ := Γ n) ab (by omega) (highCut b c d) (cut_zero b c d)
  obtain ⟨S⟩ := sorted_sets (X := Rec a V) V.V Rec.cover
  refine ⟨sorted (X := Rec a V) V.V Rec.cover, ?_⟩
  have p := P.colorEq k
  rw [cut_next bc] at p
  exact ((L.colorEq k).symm.trans e).trans (p.symm.trans (S.colorEq k).symm)
end ExactMac.Internal
