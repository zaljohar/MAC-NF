import ExactMac.Internal.Frames
import ExactMac.Internal.Upper
import ExactMac.Internal.Lower

/-!
# Change of colours away from the visible heights

An isomorphism of two visible regions changing some colours need not be an
automorphism. It still transports every supported relation, since a motion
of two given records can be conjugated on finitely many vertices.
-/

namespace ExactMac.Internal
variable [G : Gnd] {n : ℕ} {Γ : Graph n}
open Graph Act ZFF.EF

section
variable {a : ℕ}

/-- Names moved along a relation of vertices. -/
def mv (θ : Pow (Γ.W × Γ.W)) (e : Name Γ) : Name Γ := ⟨fun p => ∃ x, e (p.1, x) ∧ θ (x, p.2), by df⟩
@[dfn] theorem dmv {A : Type} [Int A] {θ : A → Pow (Γ.W × Γ.W)} {e : A → Name Γ} (h : Df θ) (k : Df e) :
    Df fun a => mv (θ a) (e a) := by unfold mv; df
noncomputable def mvr (θ : Pow (Γ.W × Γ.W)) (r : RawRec Γ a) : RawRec Γ a :=
  (r.1.map (mv θ) (by df), r.2.map (fun p => (mv θ p.1, p.2)) (by df))

structure Shift (V1 V2 E1 E2 : Reg Γ) (R : Col n → Col n → Prop) (θ : Pow (Γ.W × Γ.W)) : Prop where
  sh : Γ.Shades R
  mt : Γ.Match R θ
  tot : ∀ x, E1.V x → ∃ y, θ (x, y)
  cot : ∀ y, E2.V y → ∃ x, θ (x, y)
  vis : ∀ x y, θ (x, y) → (V1.V x ↔ V2.V y)
  ext : ∀ x y, θ (x, y) → (E1.V x ↔ E2.V y)
  nr1 : ∀ w, Near V1.V w → E1.V w
  nr2 : ∀ w, Near V2.V w → E2.V w

variable {V1 V2 E1 E2 : Reg Γ} {R : Col n → Col n → Prop} {θ : Pow (Γ.W × Γ.W)}

theorem Shift.flip (h : Shift V1 V2 E1 E2 R θ) :
    Shift V2 V1 E2 E1 (fun a b => R b a) (Γ.tr θ) :=
  ⟨h.sh.flip, h.mt.flip, h.cot, h.tot, fun x y k => (h.vis y x k).symm,
    fun x y k => (h.ext y x k).symm, h.nr2, h.nr1⟩

theorem mv_back (h : Shift V1 V2 E1 E2 R θ) {e : Name Γ} (he : ∀ i w, e (i, w) → V1.V w) :
    mv (Γ.tr θ) (mv θ e) = e := by
  refine Pow.ext fun ⟨i, x⟩ => ⟨?_, fun hx => ?_⟩
  · rintro ⟨y, ⟨x', h1, h2⟩, h3⟩
    have q : x' = x := (h.mt.one h2 h3).mpr rfl
    exact q ▸ h1
  · obtain ⟨y, hy⟩ := h.tot x (h.nr1 x (.inl (he i x hx)))
    exact ⟨y, ⟨x, hx, hy⟩, hy⟩

theorem mvr_ok (h : Shift V1 V2 E1 E2 R θ) (r : Rec a V1) : IsRec V2.V (mvr θ r.1) := by
  obtain ⟨h1, L, fL, LV, hL⟩ := r.2
  let t : Pow (Γ.W × Γ.W) := ⟨fun p => L p.1 ∧ θ p, by df⟩
  have ft : Finite t := fL.graph (r := t) (fun _ _ h => h.1) fun _ _ _ k l => (h.mt.one k.2 l.2).mp rfl
  refine ⟨?_, t.map (fun p => p.2) (by df), ft.map _, ?_, ?_⟩
  · rintro _ i ⟨⟨e, i'⟩, k, p⟩; exact ⟨e, h1 _ _ k, congrArg Prod.fst p⟩
  · rintro _ ⟨⟨x, y⟩, ⟨k, l⟩, rfl⟩; exact (h.vis x y l).mp (LV x k)
  · rintro _ ⟨e, k, rfl⟩ i w ⟨x, l, m⟩; exact ⟨(x, w), ⟨hL e k i x l, m⟩, rfl⟩

noncomputable def mvR (h : Shift V1 V2 E1 E2 R θ) (r : Rec a V1) : Rec a V2 := ⟨mvr θ r.1, mvr_ok h r⟩
theorem dmvR (h : Shift V1 V2 E1 E2 R θ) : Df (mvR (a := a) h) := by
  have : Df fun r : Rec a V1 => r.1 := Rec.dval Df.id'
  have d1 : Df fun e : Name Γ => mv θ e := by df
  have d2 : Df fun p : Name Γ × T a => (mv θ p.1, p.2) := by df
  exact Rec.dinto ((Df.map (hf := d1) this.fst).pair (Df.map (hf := d2) this.snd))

theorem rec_verts (r : Rec a V1) {e : Name Γ} (k : r.1.1 e) : ∀ i w, e (i, w) → V1.V w := by
  obtain ⟨_, L, _, LV, hL⟩ := r.2; exact fun i w l => LV w (hL e k i w l)

theorem mvR_back (h : Shift V1 V2 E1 E2 R θ) (r : Rec a V1) : mvR h.flip (mvR h r) = r := by
  refine Subtype.ext (Prod.ext (Pow.ext fun e => ⟨?_, fun k => ?_⟩) (Pow.ext fun ⟨e, i⟩ => ⟨?_, fun k => ?_⟩))
  · rintro ⟨_, ⟨e', k, rfl⟩, rfl⟩
    rw [mv_back h (rec_verts r k)]; exact k
  · exact ⟨_, ⟨e, k, rfl⟩, mv_back h (rec_verts r k)⟩
  · rintro ⟨_, ⟨⟨e', i'⟩, k, rfl⟩, p⟩
    obtain ⟨p, rfl⟩ := Prod.mk.inj p
    have q := mv_back h (rec_verts r (r.2.1 _ _ k))
    rw [← p]; change r.1.2 (mv (Γ.tr θ) (mv θ e'), i')
    rw [q]; exact k
  · exact ⟨_, ⟨(e, i), k, rfl⟩, Prod.ext (mv_back h (rec_verts r (r.2.1 _ _ k))) rfl⟩

/-- A motion of the image is matched on any finite set by an automorphism. -/
theorem conj (h : Shift V1 V2 E1 E2 R θ) {L : Pow Γ.W} (fL : Finite L) (LV : ∀ w, L w → E1.V w)
    (g : Γ.Aut) : ∃ k : Γ.Aut, ∀ x y, L x → θ (x, y) → θ (k.f x, g.f y) := by
  let t : Pow (Γ.W × Γ.W) := ⟨fun p => L p.1 ∧ ∃ y, θ (p.1, y) ∧ θ (p.2, g.f y), by df⟩
  have ft : Finite t := fL.graph (r := t) (fun _ _ h => h.1) (by
    rintro x u v ⟨_, y, k, l⟩ ⟨_, y', k', l'⟩
    obtain rfl := (h.mt.one k k').mp rfl
    exact (h.mt.one l l').mpr rfl)
  obtain ⟨k, hk⟩ := homogeneous ft (by
      rintro x u ⟨_, y, k, l⟩
      have a := h.mt.colors k; have b := h.mt.colors l
      rw [g.col] at b; exact h.sh.inj a b) (by
      rintro x u z v ⟨_, y, k, l⟩ ⟨_, y', k', l'⟩
      rw [h.mt.one k k', h.mt.one l l']; exact ⟨congrArg _, g.inj⟩) (by
      rintro x u z v ⟨_, y, k, l⟩ ⟨_, y', k', l'⟩
      rw [h.mt.adj k k', h.mt.adj l l', g.edge])
  refine ⟨k, fun x y hx hy => ?_⟩
  obtain ⟨u, hu⟩ := h.cot (g.f y) (E2.cl g y ((h.ext x y hy).mp (LV x hx)))
  rw [hk x u ⟨hx, y, hy, hu⟩]; exact hu

theorem mvR_act (h : Shift V1 V2 E1 E2 R θ) (r : Rec a V1) {L : Pow Γ.W}
    (hL : ∀ e, r.1.1 e → ∀ i w, e (i, w) → L w) {k g : Γ.Aut}
    (hk : ∀ x y, L x → θ (x, y) → θ (k.f x, g.f y)) : mvR h (act k r) = act g (mvR h r) := by
  have nm : ∀ e, r.1.1 e → mv θ (act k e) = act g (mv θ e) := by
    intro e he
    refine Pow.ext fun ⟨i, y⟩ => ⟨?_, ?_⟩
    · rintro ⟨_, ⟨⟨i', x⟩, l, p⟩, m⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj p
      obtain ⟨y', hy'⟩ := h.tot x (h.nr1 x (.inl (rec_verts r he _ _ l)))
      have := (h.mt.one (hk x y' (hL e he _ _ l) hy') m).mp rfl
      exact ⟨(i', y'), ⟨x, l, hy'⟩, Prod.ext rfl this⟩
    · rintro ⟨⟨i', y'⟩, ⟨x, l, m⟩, p⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj p
      exact ⟨k.f x, ⟨(i', x), l, rfl⟩, hk x y' (hL e he _ _ l) m⟩
  refine Subtype.ext (Prod.ext (Pow.ext fun e => ⟨?_, ?_⟩) (Pow.ext fun ⟨e, i⟩ => ⟨?_, ?_⟩))
  · rintro ⟨_, ⟨e', l, rfl⟩, rfl⟩; exact ⟨_, ⟨e', l, rfl⟩, (nm e' l).symm⟩
  · rintro ⟨_, ⟨e', l, rfl⟩, rfl⟩; exact ⟨_, ⟨e', l, rfl⟩, nm e' l⟩
  · rintro ⟨_, ⟨⟨e', i'⟩, l, rfl⟩, p⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj p
    exact ⟨_, ⟨(e', i'), l, rfl⟩, Prod.ext (nm e' (r.2.1 _ _ l)).symm rfl⟩
  · rintro ⟨_, ⟨⟨e', i'⟩, l, rfl⟩, p⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj p
    exact ⟨_, ⟨(e', i'), l, rfl⟩, Prod.ext (nm e' (r.2.1 _ _ l)) rfl⟩

theorem mvR_sg (h : Shift V1 V2 E1 E2 R θ) {Q : Rec a V1 → Rec a V1 → Prop} (hQ : SG Γ Q) :
    ∃ Q' : Rec a V2 → Rec a V2 → Prop, SG Γ Q' ∧ ∀ x y, Q x y ↔ Q' (mvR h x) (mvR h y) := by
  obtain ⟨h1, h2, D, fD, h3⟩ := hQ
  have db := dmvR (a := a) h.flip
  let S0 : Pow (Rec a V1 × Rec a V1) := ⟨fun p => Q p.1 p.2, h2⟩
  have sD : Supp S0 D := fun g hg p => h3 g hg p.1 p.2
  obtain ⟨fE, sE⟩ := lsup_spec fD sD
  have EV : ∀ w, lsup Γ S0 w → E1.V w := fun w k =>
    h.nr1 w (lsup_near fD sD (Rec.cover.prod Rec.cover) V1.cl w k)
  let E' : Pow (Γ.W × Γ.W) := ⟨fun p => lsup Γ S0 p.1 ∧ θ p, by df⟩
  have fE' : Finite E' := fE.graph (r := E') (fun _ _ h => h.1) fun _ _ _ k l => (h.mt.one k.2 l.2).mp rfl
  have key : ∀ x y, Q x y ↔ Q (mvR h.flip (mvR h x)) (mvR h.flip (mvR h y)) := fun x y => by
    rw [mvR_back, mvR_back]
  refine ⟨fun u v => Q (mvR h.flip u) (mvR h.flip v), ⟨fun u v => h1 _ _, by df,
    E'.map (fun p => p.2) (by df), fE'.map _, fun g hg u v => ?_⟩, key⟩
  have hu := mvR_back h.flip u
  have hv := mvR_back h.flip v
  let x := mvR h.flip u
  let y := mvR h.flip v
  change mvR h x = u at hu
  change mvR h y = v at hv
  beta_reduce
  rw [← hu, ← hv]
  obtain ⟨Lx, f1, V1x, H1⟩ := x.2.2
  obtain ⟨Ly, f2, V1y, H2⟩ := y.2.2
  obtain ⟨k, hk⟩ := conj h (fE.un (f1.un f2)) (by
    rintro w (l | l | l)
    · exact EV w l
    · exact h.nr1 w (.inl (V1x w l))
    · exact h.nr1 w (.inl (V1y w l))) g
  have kx : mvR h (act k x) = act g (mvR h x) :=
    mvR_act h x H1 fun p q l => hk p q (.inr (.inl l))
  have ky : mvR h (act k y) = act g (mvR h y) :=
    mvR_act h y H2 fun p q l => hk p q (.inr (.inr l))
  rw [← kx, ← ky, ← key, ← key]
  refine sE k (fun w hw => ?_) (x, y)
  obtain ⟨z, hz⟩ := h.tot w (EV w hw)
  have := hk w z (.inl hw) hz
  rw [hg z ⟨(w, z), ⟨hw, hz⟩, rfl⟩] at this
  exact (h.mt.one this hz).mpr rfl

theorem shift_transport (h : Shift V1 V2 E1 E2 R θ) :
    Nonempty (Transport (sframe Γ (Rec a V1)) (sframe Γ (Rec a V2))) := by
  refine ⟨{
    f := mvR h
    inject := fun x y e => by rw [← mvR_back h x, e, mvR_back]
    onto := fun y => ⟨mvR h.flip y, mvR_back h.flip y⟩
    forward := ?_, backward := ?_ }⟩
  · rintro ⟨Q, hQ⟩
    obtain ⟨Q', h1, h2⟩ := mvR_sg h hQ
    exact ⟨⟨Q', h1⟩, h2⟩
  · rintro ⟨Q, hQ⟩
    obtain ⟨Q', h1, h2⟩ := mvR_sg h.flip hQ
    refine ⟨⟨Q', h1⟩, fun x y => ?_⟩
    have := h2 (mvR h x) (mvR h y)
    rw [show mvR h.flip (mvR h x) = x from mvR_back h x,
      show mvR h.flip (mvR h y) = y from mvR_back h y] at this
    exact this.symm
end

/-- One supported power, up to an equivariant bijection. -/
theorem power {a k : ℕ} (hk : k + 1 ≤ n) (ak : a ≤ k) {V V' : Reg Γ}
    (near : ∀ w, Near V.V w → V'.V w)
    (vis : ∀ w, V.V w → ∃ s : T (k+1), (Γ.col w).2.2 = Γ.j (k+1) s)
    (up : ∀ w, V'.V w → ∀ z, Γ.col z = ((Γ.col w).1, S (Γ.col w).2.1, Γ.j 0 Γ.a0) → V.V z)
    (tips : ∀ (α : T (k+1)) v, Γ.col v = (num (k+1), zero, Γ.j (k+1) α) → V.V v) :
    Nonempty (Transport (sframe Γ (Sup Γ (Rec a V))) (sframe Γ (Rec (k+1) V'))) := by
  obtain ⟨U, d1, i1, e1⟩ := upper hk ak near vis
  obtain ⟨L, d2, i2, e2⟩ := lower (a := a) hk up tips
  obtain ⟨f, df', h1, h2, h3⟩ := cantor_bernstein d1 d2 i1 i2 e1 e2
  exact equi df' h1 h2 h3
end ExactMac.Internal
