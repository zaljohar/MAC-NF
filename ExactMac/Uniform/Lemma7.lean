import ExactMac.Uniform.Statement
import ExactMac.Uniform.Regions

/-! # Proof of Lemma 7, for all numbers n of the model at once -/

namespace ExactMac.Internal.Uniform
variable [G : Gnd] [H : Twr] {Γ : Graph}
open Graph Act ZFF.EF

theorem Iso.symm {Y Z : Type} [Int Y] [Int Z] {A : IFr Y} {B : IFr Z} (h : Iso A B) : Iso B A := by
  obtain ⟨I, h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨⟨fun p => I (p.2, p.1), by df⟩, fun x y h => (h1 y x h).symm, h3, h2,
    fun x y x' y' h h' => (h4 _ _ _ _ h h').symm, fun s hs => ?_, fun r hr => ?_⟩
  · obtain ⟨r, a, b⟩ := h6 s hs; exact ⟨r, a, fun x y x' y' h h' => (b _ _ _ _ h h').symm⟩
  · obtain ⟨s, a, b⟩ := h5 r hr; exact ⟨s, a, fun x y x' y' h h' => (b _ _ _ _ h h').symm⟩

section
variable {X Y : Type} [Int X] [Int Y] [Act Γ X] [Act Γ Y]

/-- Finitely supported symmetric relations on a set of points. -/
def Rl (Γ : Graph) [Act Γ Y] (P : Y → Prop) (s : Pow (Y × Y)) : Prop :=
  (∀ y z, s (y, z) → P y ∧ P z) ∧ (∀ y z, s (y, z) ↔ s (z, y)) ∧
    ∃ E : Pow Γ.W, Finite E ∧ ∀ g : Γ.Aut, Fix g E → ∀ y z, P y → P z →
      (s (act g y, act g z) ↔ s (y, z))

/-- The frame A on Y is a copy of the supported relations on X. -/
structure Rep (Γ : Graph) [Act Γ X] (e : X → Y) (A : IFr Y) : Prop where
  de : Df e
  inj : ∀ {a b}, e a = e b → a = b
  pts : ∀ y, A.pts y ↔ ∃ x, e x = y
  fwd : ∀ s, A.rel s → SG Γ fun x x' => s (e x, e x')
  bwd : ∀ R : X → X → Prop, SG Γ R → ∃ s, A.rel s ∧ ∀ x x', s (e x, e x') ↔ R x x'

theorem rep_of {e : X → Y} (de : Df e) (inj : ∀ {a b}, e a = e b → a = b)
    (eq : ∀ (g : Γ.Aut) x, e (act g x) = act g (e x)) {A : IFr Y}
    (pts : ∀ y, A.pts y ↔ ∃ x, e x = y) (rel : ∀ s, A.rel s ↔ Rl Γ (fun y => A.pts y) s) :
    Rep Γ e A := by
  refine ⟨de, inj, pts, fun s h => ?_, fun R h => ?_⟩
  · obtain ⟨_, h2, E, fE, h3⟩ := (rel s).mp h
    refine ⟨fun _ _ => h2 _ _, by df, E, fE, fun g hg x y => ?_⟩
    beta_reduce; rw [eq, eq]
    exact h3 g hg _ _ ((pts _).mpr ⟨x, rfl⟩) ((pts _).mpr ⟨y, rfl⟩)
  · obtain ⟨h1, h2, E, fE, h3⟩ := h
    let s : Pow (Y × Y) := ⟨fun p => ∃ x x', e x = p.1 ∧ e x' = p.2 ∧ R x x', by df⟩
    have key : ∀ x x', s (e x, e x') ↔ R x x' := fun x x' =>
      ⟨fun ⟨a, b, h, k, r⟩ => inj h ▸ inj k ▸ r, fun r => ⟨x, x', rfl, rfl, r⟩⟩
    refine ⟨s, (rel s).mpr ⟨?_, ?_, E, fE, ?_⟩, key⟩
    · rintro y z ⟨x, x', h, h', _⟩; exact ⟨(pts _).mpr ⟨x, h⟩, (pts _).mpr ⟨x', h'⟩⟩
    · exact fun y z => ⟨fun ⟨a, b, h, k, r⟩ => ⟨b, a, k, h, (h1 a b).mp r⟩,
        fun ⟨a, b, h, k, r⟩ => ⟨b, a, k, h, (h1 a b).mp r⟩⟩
    · intro g hg y z hy hz
      obtain ⟨x, rfl⟩ := (pts _).mp hy; obtain ⟨x', rfl⟩ := (pts _).mp hz
      rw [← eq, ← eq, key, key]; exact h3 g hg x x'
end

theorem iso_of {X X' Y Y' : Type} [Int X] [Int X'] [Int Y] [Int Y'] [Act Γ X] [Act Γ X']
    (h : DT Γ X X') {e : X → Y} {e' : X' → Y'} {A : IFr Y} {A' : IFr Y'} (r : Rep Γ e A)
    (r' : Rep Γ e' A') : Iso A A' := by
  obtain ⟨t, dt⟩ := h
  let f : X → X' := t.f
  have df' : Df f := dt
  have fi : ∀ {a b}, f a = f b → a = b := fun h => t.inject h
  have fo : ∀ b, ∃ a, f a = b := t.onto
  have d1 := r.de; have d2 := r'.de
  refine ⟨⟨fun p => ∃ x, e x = p.1 ∧ e' (f x) = p.2, by df⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ _ ⟨x, h, h'⟩; exact ⟨(r.pts _).mpr ⟨x, h⟩, (r'.pts _).mpr ⟨_, h'⟩⟩
  · intro y hy; obtain ⟨x, rfl⟩ := (r.pts _).mp hy; exact ⟨_, x, rfl, rfl⟩
  · intro y hy; obtain ⟨x, rfl⟩ := (r'.pts _).mp hy; obtain ⟨x, rfl⟩ := fo x; exact ⟨_, x, rfl, rfl⟩
  · rintro x y x' y' ⟨u, h1, h2⟩ ⟨v, h3, h4⟩
    dsimp only at h1 h2 h3 h4; subst h1 h2 h3 h4
    exact ⟨fun h => by rw [r.inj h], fun h => by rw [fi (r'.inj h)]⟩
  · intro s hs
    obtain ⟨⟨Q, hQ⟩, k⟩ := t.forward ⟨_, r.fwd s hs⟩
    obtain ⟨s', a, b⟩ := r'.bwd Q hQ
    refine ⟨s', a, ?_⟩
    rintro x y x' y' ⟨u, h1, h2⟩ ⟨v, h3, h4⟩
    dsimp only at h1 h2 h3 h4; subst h1 h2 h3 h4
    exact (k u v).trans (b _ _).symm
  · intro s hs
    obtain ⟨⟨Q, hQ⟩, k⟩ := t.backward ⟨_, r'.fwd s hs⟩
    obtain ⟨s', a, b⟩ := r.bwd Q hQ
    refine ⟨s', a, ?_⟩
    rintro x y x' y' ⟨u, h1, h2⟩ ⟨v, h3, h4⟩
    dsimp only at h1 h2 h3 h4; subst h1 h2 h3 h4
    exact (b _ _).trans (k u v)

/-! ## The closed system of a set of records -/

section
variable {X : Type} [Int X] [Act Γ X]

def Fs (Γ : Graph) [Act Γ X] (b : Pow X) : Prop := ∃ E : Pow Γ.W, Finite E ∧ Supp b E
theorem dFs : Dp fun b : Pow X => Fs Γ b := by unfold Fs; df

theorem system (V : Pow Γ.W) (cov : Cover X V) : ∃ s : ISys X,
    Rep Γ (fun x : X => x) s.points ∧ Rep Γ (fun b : Sup Γ X => b.1) s.sets := by
  let σ := sorted V cov
  have dF : Dp fun b : Pow X => Fs Γ b := dFs
  let A : IFr X := ⟨⟨fun _ => True, .const _⟩, ⟨fun s => Rl Γ (fun _ => True) s, by unfold Rl; df⟩⟩
  let B : IFr (Pow X) := ⟨⟨fun b => Fs Γ b, dF⟩, ⟨fun s => Rl Γ (fun b => Fs Γ b) s, by unfold Rl; df⟩⟩
  have rA : Rep Γ (fun x : X => x) A := rep_of .id' id (fun _ _ => rfl)
    (fun y => ⟨fun _ => ⟨y, rfl⟩, fun _ => trivial⟩) fun _ => Iff.rfl
  have rB : Rep Γ (fun b : Sup Γ X => b.1) B := rep_of (Sup.dval .id') (fun h => Subtype.ext h)
    (fun _ _ => rfl) (fun b => ⟨fun h => ⟨⟨b, h⟩, rfl⟩, fun ⟨x, h⟩ => h ▸ x.2⟩) fun _ => Iff.rfl
  have mk : ∀ {b : X → Prop}, σ.B b → ∃ s, B.pts s ∧ ∀ x, s x ↔ b x := fun {b} h =>
    ⟨⟨b, h.1⟩, h.2, fun _ => Iff.rfl⟩
  have un : ∀ b, B.pts b → σ.B fun x => b x := fun b h => ⟨b.ok, h⟩
  have inR : ∀ r, A.rel r → σ.R fun x y => r (x, y) := fun r h => rA.fwd r h
  have inQ : ∀ q, B.rel q → σ.Q fun (b c : {b : X → Prop // IsS Γ b}) => q ((toS b).1, (toS c).1) := fun q h =>
    ⟨fun u v => q (u.1, v.1), rB.fwd q h, fun _ _ => Iff.rfl⟩
  have outQ : ∀ q, σ.Q q → ∃ s, B.rel s ∧ ∀ b c (hb : B.pts b) (hc : B.pts c),
      s (b, c) ↔ q ⟨_, un b hb⟩ ⟨_, un c hc⟩ := by
    rintro q ⟨Q, hQ, h⟩
    obtain ⟨s, h1, h2⟩ := rB.bwd Q hQ
    exact ⟨s, h1, fun b c hb hc => (h2 ⟨b, hb⟩ ⟨c, hc⟩).trans (h ⟨_, un b hb⟩ ⟨_, un c hc⟩).symm⟩
  refine ⟨{ B := B.pts, R := A.rel, Q := B.rel, on := fun q h => h.1, stroke := ?_, single := ?_,
            loops := ?_, diagonal := ?_, union := ?_, comp := ?_, overlap := ?_, hat := ?_ }, rA, rB⟩
  · exact fun a ha b hb => mk (σ.stroke _ (un a ha) _ (un b hb))
  · exact fun a => mk (σ.single a)
  · exact fun r hr => mk (σ.loops _ (inR r hr))
  · intro b hb
    obtain ⟨r, h1, h2⟩ := σ.diagonal _ (un b hb)
    obtain ⟨s, h3, h4⟩ := rA.bwd r h1
    exact ⟨s, h3, fun x => (h4 x x).trans (h2 x)⟩
  · intro q hq
    obtain ⟨s, h1, h2⟩ := mk (σ.union _ (inQ q hq))
    exact ⟨s, h1, fun x => (h2 x).trans ⟨fun ⟨c, h, k⟩ => ⟨(⟨c.1, c.2.1⟩ : Pow X), h, k⟩, fun ⟨c, h, k⟩ =>
      ⟨⟨_, un c (hq.1 _ _ h).1⟩, h, k⟩⟩⟩
  · intro q hq q' hq'
    obtain ⟨p, h1, h2⟩ := σ.comp _ (inQ q hq) _ (inQ q' hq')
    obtain ⟨s, h3, h4⟩ := outQ p h1
    refine ⟨s, h3, fun c hc => (h4 c c hc hc).trans ((h2 _).trans ?_)⟩
    constructor
    · rintro ⟨x, y, z, d, e, k1, k2, k3, k4, k5⟩
      exact ⟨x, y, z, (⟨d.1, d.2.1⟩ : Pow X), (⟨e.1, e.2.1⟩ : Pow X), k1, k2, k3, k4, k5⟩
    · rintro ⟨x, y, z, d, e, k1, k2, k3, k4, k5⟩
      exact ⟨x, y, z, ⟨_, un d (hq.1 _ _ k4).1⟩, ⟨_, un e (hq'.1 _ _ k5).1⟩, k1, k2, k3, k4, k5⟩
  · obtain ⟨p, h1, h2⟩ := σ.overlap
    obtain ⟨s, h3, h4⟩ := outQ p h1
    exact ⟨s, h3, fun b c hb hc => (h4 b c hb hc).trans (h2 _ _)⟩
  · intro r hr
    obtain ⟨p, h1, h2⟩ := σ.hat _ (inR r hr)
    obtain ⟨s, h3, h4⟩ := outQ p h1
    exact ⟨s, h3, fun b hb => (h4 b b hb hb).trans (h2 _)⟩
end

/-! ## The family of frames, given by two sets of the model -/

abbrev Raw (Γ : Graph) : Type := RawRec Γ (S ht)

/-- y is, in the ambient set, a record at level i over the region of (j,l). -/
def Pt (Γ : Graph) (i j l : N) (y : Raw Γ) : Prop :=
  (∀ e x, y.2 (e, x) → y.1 e ∧ Lv i x.1) ∧ ∃ L : Pow Γ.W, Finite L ∧
    (∀ w, L w → ¬ ∃ k, k < 3 ∧ (k < low j l (Γ.col w).1 ∧ (Γ.col w).2.1 = num k)) ∧
    ∀ e, y.1 e → ∀ m w, e (m, w) → L w
theorem dPt : Dp fun p : (N × N × N) × Raw Γ => Pt Γ p.1.1 p.1.2.1 p.1.2.2 p.2 := by
  have dv : Df fun a : T (S ht) => a.1 := T.dv
  have h : Dp fun q : (N × N) × Γ.W =>
      ∃ k, k < 3 ∧ (k < low q.1.1 q.1.2 (Γ.col q.2).1 ∧ (Γ.col q.2).2.1 = num k) :=
    Dp.fin (fun k => (dlow (by df) (by df) (by df) k).and (by df)) 3
  let V : (N × N) × Γ.W → Prop := fun q =>
    ∃ k, k < 3 ∧ (k < low q.1.1 q.1.2 (Γ.col q.2).1 ∧ (Γ.col q.2).2.1 = num k)
  have h : Dp V := h
  have : Dp fun p : (N × N × N) × Raw Γ =>
      (∀ e x, p.2.2 (e, x) → p.2.1 e ∧ Lv p.1.1 x.1) ∧ ∃ L : Pow Γ.W, Finite L ∧
        (∀ w, L w → ¬ V ((p.1.2.1, p.1.2.2), w)) ∧ ∀ e, p.2.1 e → ∀ m w, e (m, w) → L w := by
    df [h]
  exact this

/-- Records at level i, put in the common ambient set. -/
noncomputable def emb {i : N} {V : Reg Γ} (r : Rec i V) : Raw Γ :=
  (r.1.1, r.1.2.map (fun p => (p.1, inc i p.2)) (by have := dinc i; df))
theorem demb {i : N} {V : Reg Γ} : Df (emb (i := i) (V := V)) := by
  have h : Df fun r : Rec i V => r.1 := Rec.dval .id'
  have := dinc i
  exact h.fst.pair (Df.map (hf := by df) h.snd)
theorem emb_iff {i : N} {V : Reg Γ} (r : Rec i V) (e : Name Γ) (x : T i) :
    (emb r).2 (e, inc i x) ↔ r.1.2 (e, x) := by
  constructor
  · rintro ⟨⟨e', x'⟩, h, q⟩
    obtain ⟨rfl, q2⟩ := Prod.mk.inj (show (e', inc i x') = (e, inc i x) from q)
    exact inc_inj q2 ▸ h
  · exact fun h => ⟨(e, x), h, rfl⟩
theorem emb_inj {i : N} {V : Reg Γ} {r r' : Rec i V} (h : emb r = emb r') : r = r' := by
  refine Subtype.ext (Prod.ext (congrArg (fun y : Raw Γ => y.1) h) (Pow.ext fun ⟨e, x⟩ => ?_))
  rw [← emb_iff, h, emb_iff]
theorem emb_act {i : N} {V : Reg Γ} (g : Γ.Aut) (r : Rec i V) : emb (act g r) = act g (emb r) := by
  refine Prod.ext rfl (Pow.ext fun ⟨e, x⟩ => ⟨?_, ?_⟩)
  · rintro ⟨_, ⟨⟨e', x'⟩, h, rfl⟩, q⟩; exact ⟨(e', inc i x'), ⟨_, h, rfl⟩, q⟩
  · rintro ⟨_, ⟨⟨e', x'⟩, h, rfl⟩, q⟩; exact ⟨(act g e', x'), ⟨_, h, rfl⟩, q⟩
theorem emb_pts {i j l : N} (y : Raw Γ) :
    Pt Γ i j l y ↔ ∃ r : Rec i (region Γ _ (cut_low j l)), emb r = y := by
  constructor
  · rintro ⟨h, L, fL, LV, hL⟩
    let r : RawRec Γ i := (y.1, ⟨fun p => y.2 (p.1, inc i p.2), by have := dinc i; df⟩)
    refine ⟨⟨r, fun e x k => (h _ _ k).1, L, fL, LV, hL⟩, Prod.ext rfl (Pow.ext fun ⟨e, x⟩ => ⟨?_, ?_⟩)⟩
    · rintro ⟨⟨e', x'⟩, k, q⟩; exact q ▸ k
    · exact fun k => ⟨(e, ⟨x.1, (h _ _ k).2⟩), k, rfl⟩
  · rintro ⟨r, rfl⟩
    obtain ⟨h1, L, fL, LV, hL⟩ := r.2
    refine ⟨?_, L, fL, LV, hL⟩
    rintro e x ⟨⟨e', x'⟩, k, q⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj q
    exact ⟨h1 _ _ k, x'.2⟩

/-- The family F. -/
def ptsF (Γ : Graph) : Pow ((N × N × N) × Raw Γ) := ⟨_, dPt⟩
theorem dRel : Dp fun p : (N × N × N) × Pow (Raw Γ × Raw Γ) =>
    Rl Γ (fun y => ptsF Γ (p.1, y)) p.2 := by unfold Rl; df
def relF (Γ : Graph) : Pow ((N × N × N) × Pow (Raw Γ × Raw Γ)) := ⟨_, dRel⟩

theorem rep_fam (i j l : N) :
    Rep Γ (emb (i := i) (V := region Γ _ (cut_low j l))) (fam (ptsF Γ) (relF Γ) (i, j, l)) :=
  rep_of demb emb_inj emb_act emb_pts fun _ => Iff.rfl
end ExactMac.Internal.Uniform

namespace ExactMac.Internal.Uniform
/-- Lemma 7, in any model of Mac, for every number n of the model. -/
theorem lemma7 [G : Gnd] : Lemma7 := by
  intro n F t ht'
  letI : Twr := ⟨n, F, t, ht'⟩
  obtain ⟨Γ⟩ := exists_graph
  refine ⟨Raw Γ, inferInstance, ptsF Γ, relF Γ, fun a b c d ab bc cd dn => ?_⟩
  let V := region Γ _ (cut_high b c d)
  obtain ⟨s, h1, h2⟩ := system (X := Rec a V) V.V Rec.cover
  refine ⟨Rec a V, inferInstance, s, (iso_of (slide_step bc cd) (rep_fam a b c) h1).symm, ?_⟩
  have p := power_step (Γ := Γ) ab ((LT.le bc).trans ((LT.le cd).trans dn)) (cut_high b c d) (high_zero b c d)
  have e : region Γ _ (cut_high b c d).pred = region Γ _ (cut_low c d) := by
    congr 1; exact high_next bc
  rw [e] at p
  exact iso_of p h2 (rep_fam b c d)
end ExactMac.Internal.Uniform
