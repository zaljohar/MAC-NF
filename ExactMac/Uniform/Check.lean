import ExactMac.Uniform.Lemma7
import ExactMac.Internal.Mac

/-!
# Two checks of the statement of Lemma 7

First, the towers assumed in Lemma 7 exist at every standard height, so the
lemma is not empty. Second, Lemma 7 alone gives back the comparisons from
which NF was obtained, so its statement is strong enough for its use.
-/

namespace ExactMac.Internal.Uniform
open StrictHomogeneity StrictHomogeneity.DefinableMaps StrictHomogeneity.BoundedBoffa ZFF.EF
variable [G : Gnd]

theorem power2 (u : M) : ∃ w, ∀ z, E z w ↔ ∀ y, E y z → ∀ v, E v y → E v u := by
  obtain ⟨p, hp⟩ := G.h.power u
  obtain ⟨w, hw⟩ := G.h.power p
  exact ⟨w, fun z => (hw z).trans (forall_congr' fun y => imp_congr_right fun _ => hp y)⟩

theorem add (F p : M) : ∃ F', ∀ z, E z F' ↔ E z F ∨ z = p := by
  obtain ⟨F', h⟩ := G.h.union (pair G.h.pair F (pair G.h.pair p p))
  refine ⟨F', fun z => (h z).trans ⟨?_, ?_⟩⟩
  · rintro ⟨y, hy, hz⟩
    rcases (pair_mem G.h.pair _ _ _).mp hy with rfl | rfl
    · exact .inl hz
    · exact .inr (((pair_mem G.h.pair _ _ _).mp hz).elim id id)
  · rintro (hz | rfl)
    · exact ⟨_, (pair_mem G.h.pair _ _ _).mpr (.inl rfl), hz⟩
    · exact ⟨_, (pair_mem G.h.pair _ _ _).mpr (.inr rfl), (pair_mem G.h.pair _ _ _).mpr (.inl rfl)⟩

theorem towers (m : ℕ) : ∃ (F : M) (t : N → M),
    (∀ i x, E (ord (Int.el i) x) F ↔ LE i (num m) ∧ x = t i) ∧
    (∀ z, E z (t zero) ↔ ∀ y, E y z → E y (Int.set N)) ∧
    ∀ i, LT i (num m) → ∀ z, E z (t (S i)) ↔ ∀ y, E y z → ∀ u, E u y → E u (t i) := by
  induction m with
  | zero =>
    obtain ⟨w, hw⟩ := G.h.power (Int.set N)
    obtain ⟨e, he⟩ := G.h.empty
    obtain ⟨F, hF⟩ := add e (ord (Int.el zero) w)
    have z0 : ∀ i, LE i zero → i = zero := fun i h => by
      rcases h.cases with h | ⟨c, h, _⟩
      · exact h.symm
      · exact absurd h.symm (S_ne c)
    refine ⟨F, fun _ => w, fun i x => (hF _).trans ⟨?_, ?_⟩, hw, fun i h => ?_⟩
    · rintro (h | h)
      · exact (he _ h).elim
      · obtain ⟨h1, h2⟩ := ord_inj h
        obtain rfl := Int.inj h1
        exact ⟨.refl _, h2⟩
    · rintro ⟨h, rfl⟩; rw [z0 i h]; exact .inr rfl
    · exact absurd (z0 _ h) (S_ne i)
  | succ m ih =>
    classical
    obtain ⟨F, t, h1, h2, h3⟩ := ih
    obtain ⟨w, hw⟩ := power2 (t (num m))
    obtain ⟨F', hF⟩ := add F (ord (Int.el (S (num m))) w)
    let t' : N → M := fun i => if i = S (num m) then w else t i
    have old : ∀ i, LE i (num m) → t' i = t i := fun i h => if_neg fun e => LT.irrefl _ (e ▸ h)
    have new : t' (S (num m)) = w := if_pos rfl
    refine ⟨F', t', fun i x => (hF _).trans ⟨?_, ?_⟩, ?_, fun i h => ?_⟩
    · rintro (h | h)
      · obtain ⟨a, b⟩ := (h1 _ _).mp h; exact ⟨a.succ, b.trans (old i a).symm⟩
      · obtain ⟨a, b⟩ := ord_inj h
        obtain rfl := Int.inj a
        exact ⟨.refl _, b.trans new.symm⟩
    · rintro ⟨h, rfl⟩
      rcases h.cases with e | ⟨c, e, l⟩
      · obtain rfl : i = S (num m) := e.symm
        rw [new]; exact .inr rfl
      · obtain rfl := S_inj (show S (num m) = S c from e)
        rw [old i l]; exact .inl ((h1 _ _).mpr ⟨l, rfl⟩)
    · rw [old _ (zero_le _)]; exact h2
    · have h : LE i (num m) := LT.of_S h
      rw [old i h]
      rcases h.cases with e | ⟨c, e, l⟩
      · obtain rfl : i = num m := e.symm
        rw [new]; exact hw
      · have l' : LT i (num m) := e ▸ l.S'
        rw [old _ l']; exact h3 i l'

/-- Towers of every standard height exist in every model of Mac. -/
theorem tower_exists (k : ℕ) : ∃ F t, IsTower (num k) F t := by
  obtain ⟨F, t, h1, h2, h3⟩ := towers (k+1)
  exact ⟨F, t, fun i hi x => (h1 i x).trans (and_iff_right hi), h2, fun i hi => h3 i hi.S'⟩

/-! ## Reading the sets of the model as frames -/

def IFr.out {Y : Type} [Int Y] (A : IFr Y) : Frame.{0,0} :=
  ⟨{y // A.pts y}, {s // A.rel s}, fun s x y => s.1 (x.1, y.1)⟩

theorem Iso.out {Y Z : Type} [Int Y] [Int Z] {A : IFr Y} {B : IFr Z} (h : Iso A B) :
    Nonempty (Transport A.out B.out) := by
  obtain ⟨I, h1, h2, h3, h4, h5, h6⟩ := h
  choose f hf using h2
  have g : ∀ x : {y // A.pts y}, I (x.1, f x.1 x.2) := fun x => hf _ _
  refine ⟨{ f := fun x => ⟨f x.1 x.2, (h1 _ _ (hf _ _)).2⟩
            inject := fun x y e => Subtype.ext ((h4 _ _ _ _ (g x) (g y)).mpr (congrArg Subtype.val e))
            onto := fun y => ?_, forward := ?_, backward := ?_ }⟩
  · obtain ⟨x, hx⟩ := h3 y.1 y.2
    exact ⟨⟨x, (h1 _ _ hx).1⟩, Subtype.ext ((h4 _ _ _ _ (hf _ _) hx).mp rfl)⟩
  · rintro ⟨r, hr⟩
    obtain ⟨s, hs, k⟩ := h5 r hr
    exact ⟨⟨s, hs⟩, fun x y => k _ _ _ _ (g x) (g y)⟩
  · rintro ⟨s, hs⟩
    obtain ⟨r, hr, k⟩ := h6 s hs
    exact ⟨⟨r, hr⟩, fun x y => k _ _ _ _ (g x) (g y)⟩

/-- A closed system of the model is a closed system. -/
theorem ISys.out {X : Type} [Int X] (s : ISys X) : ∃ σ : GraphLimit.Sorted,
    Nonempty (Transport s.points.out σ.points) ∧ Nonempty (Transport s.sets.out σ.sets) := by
  let B : (X → Prop) → Prop := fun b => ∃ u, s.B u ∧ ∀ x, u x ↔ b x
  let R : (X → X → Prop) → Prop := fun r => ∃ u, s.R u ∧ ∀ x y, u (x, y) ↔ r x y
  have dB : ∀ b : {b // B b}, Dp b.1 := fun b => by
    obtain ⟨u, _, h⟩ := b.2; exact u.ok.congr fun x => (h x).symm
  let c : {b // B b} → Pow X := fun b => ⟨b.1, dB b⟩
  have cB : ∀ b, s.B (c b) := fun b => by
    obtain ⟨u, k, h⟩ := b.2; exact (show u = c b from Pow.ext h) ▸ k
  let i : ∀ u, s.B u → {b // B b} := fun u h => ⟨fun x => u x, u, h, fun _ => Iff.rfl⟩
  let Q : ({b // B b} → {b // B b} → Prop) → Prop := fun q =>
    ∃ u, s.Q u ∧ ∀ b b', u (c b, c b') ↔ q b b'
  let σ : GraphLimit.Sorted := {
    X := X, B := B, R := R, Q := Q
    stroke := by
      rintro a ⟨u, hu, h⟩ b ⟨v, hv, k⟩
      obtain ⟨w, hw, l⟩ := s.stroke u hu v hv
      exact ⟨w, hw, fun x => (l x).trans (not_congr (and_congr (h x) (k x)))⟩
    single := s.single
    loops := by
      rintro r ⟨u, hu, h⟩
      obtain ⟨w, hw, l⟩ := s.loops u hu
      exact ⟨w, hw, fun x => (l x).trans (h x x)⟩
    diagonal := by
      rintro b ⟨u, hu, h⟩
      obtain ⟨w, hw, l⟩ := s.diagonal u hu
      exact ⟨_, ⟨w, hw, fun _ _ => Iff.rfl⟩, fun x => (l x).trans (h x)⟩
    union := by
      rintro q ⟨u, hu, h⟩
      obtain ⟨w, hw, l⟩ := s.union u hu
      exact ⟨w, hw, fun x => (l x).trans ⟨fun ⟨d, h1, h2⟩ =>
        ⟨i d (s.on _ hu _ _ h1).1, (h _ _).mp h1, h2⟩, fun ⟨d, h1, h2⟩ => ⟨c d, (h _ _).mpr h1, h2⟩⟩⟩
    comp := by
      rintro q ⟨u, hu, h⟩ q' ⟨v, hv, k⟩
      obtain ⟨w, hw, l⟩ := s.comp u hu v hv
      refine ⟨_, ⟨w, hw, fun _ _ => Iff.rfl⟩, fun b => (l _ (cB b)).trans ⟨?_, ?_⟩⟩
      · rintro ⟨x, y, z, d, e, h1, h2, h3, h4, h5⟩
        exact ⟨x, y, z, i d (s.on _ hu _ _ h4).1, i e (s.on _ hv _ _ h5).1, h1, h2, h3,
          (h _ _).mp h4, (k _ _).mp h5⟩
      · rintro ⟨x, y, z, d, e, h1, h2, h3, h4, h5⟩
        exact ⟨x, y, z, c d, c e, h1, h2, h3, (h _ _).mpr h4, (k _ _).mpr h5⟩
    overlap := by
      obtain ⟨w, hw, l⟩ := s.overlap
      exact ⟨_, ⟨w, hw, fun _ _ => Iff.rfl⟩, fun a b => l _ _ (cB a) (cB b)⟩
    hat := by
      rintro r ⟨u, hu, h⟩
      obtain ⟨w, hw, l⟩ := s.hat u hu
      exact ⟨_, ⟨w, hw, fun _ _ => Iff.rfl⟩, fun b => (l _ (cB b)).trans
        (exists_congr fun x => exists_congr fun y => and_congr Iff.rfl (h x y))⟩ }
  refine ⟨σ, ⟨{ f := fun x => x.1, inject := fun _ _ => Subtype.ext, onto := fun x => ⟨⟨x, trivial⟩, rfl⟩
                forward := ?_, backward := ?_ }⟩,
    ⟨{ f := fun b => i b.1 b.2, inject := fun a b e => Subtype.ext (Pow.ext fun x => ?_)
       onto := fun b => ⟨⟨c b, cB b⟩, rfl⟩, forward := ?_, backward := ?_ }⟩⟩
  · rintro ⟨r, hr⟩; exact ⟨⟨fun x y => r (x, y), r, hr, fun _ _ => Iff.rfl⟩, fun _ _ => Iff.rfl⟩
  · rintro ⟨r, u, hu, h⟩; exact ⟨⟨u, hu⟩, fun x y => h _ _⟩
  · exact iff_of_eq (congrFun (congrArg Subtype.val e) x)
  · rintro ⟨q, hq⟩
    exact ⟨⟨fun b b' => q (c b, c b'), q, hq, fun _ _ => Iff.rfl⟩, fun _ _ => Iff.rfl⟩
  · rintro ⟨q, u, hu, h⟩; exact ⟨⟨u, hu⟩, fun x y => h (i x.1 x.2) (i y.1 y.2)⟩

theorem num_le {i j : ℕ} (h : i ≤ j) : LE (num i) (num j) := by
  induction h with
  | refl => exact .refl _
  | step _ ih => exact ih.succ

/-- The finite comparisons, obtained from Lemma 7 and nothing else about graphs. -/
theorem comparisons_of (h7 : Lemma7) (k : ℕ) :
    ∃ A : GraphLimit.Sorted, color k A.points = color k A.sets := by
  choose F t ht using tower_exists
  choose Y iY P R hF using fun n => h7 (num n) (F n) (t n) (ht n)
  obtain ⟨n, a, b, c, d, ab, bc, cd, dn, e⟩ := bounded_triples (finiteColor k)
    fun n i j l => color k (@IFr.out _ (Y n) (iY n) (fam (P n) (R n) (num i, num j, num l)))
  letI := iY n
  obtain ⟨X, iX, s, h1, h2⟩ := hF n (num a) (num b) (num c) (num d) (num_le ab) (num_le bc)
    (num_le cd) (num_le dn)
  obtain ⟨σ, ⟨u⟩, ⟨v⟩⟩ := s.out
  obtain ⟨u'⟩ := h1.out
  obtain ⟨v'⟩ := h2.out
  exact ⟨σ, (u.colorEq k).symm.trans ((u'.colorEq k).trans (e.trans
    ((v'.colorEq k).symm.trans (v.colorEq k))))⟩
end ExactMac.Internal.Uniform

namespace ExactMac
open StrictHomogeneity
/-- Every model of Mac satisfies Lemma 7 for all of its numbers n. -/
theorem lemma7 {M : Type} {E : M → M → Prop} (h : MacLane.BaseProperties E) :
    @Internal.Uniform.Lemma7 ⟨M, E, h⟩ := @Internal.Uniform.lemma7 ⟨M, E, h⟩

/-- NF from a model of Mac again, this time through Lemma 7. -/
theorem nf_of_lemma7 {M : Type} {E : M → M → Prop} (h : MacLane.BaseProperties E) :
    BoffaF.HasNF := by
  letI : Internal.Gnd := ⟨M, E, h⟩
  exact GraphLimit.nf_of_comparisons (Internal.Uniform.comparisons_of Internal.Uniform.lemma7)
end ExactMac
