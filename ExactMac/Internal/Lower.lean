import ExactMac.Internal.Record

/-!
# The second injection

A record over the enlarged region is recovered from the records whose names
point at its names along edges. A fresh name isolates any given name, and
vertices with tips on ray b report the values.
-/

namespace ExactMac.Internal
variable [G : Gnd] {n : ℕ} {Γ : Graph n}
open Graph Act

/-- z points at t along edges, index by index and onto. -/
def Sim (z t : Name Γ) : Prop := (∀ i x, z (i, x) → ∃ v, t (i, v) ∧ Γ.edge x v) ∧
  ∀ i v, t (i, v) → ∃ x, z (i, x) ∧ Γ.edge x v
@[dfn] theorem dsim {A : Type} [Int A] {z t : A → Name Γ} (h : Df z) (k : Df t) :
    Dp fun a => Sim (z a) (t a) := by unfold Sim; df
theorem sim_act (g : Γ.Aut) (z t : Name Γ) : Sim (act g z) (act g t) ↔ Sim z t := by
  have onA : ∀ {P : Γ.W → Prop}, (∀ w, P w) ↔ ∀ w, P (g.f w) := fun {P} =>
    ⟨fun h w => h _, fun h w => by obtain ⟨w, rfl⟩ := onto g w; exact h w⟩
  have onE : ∀ {P : Γ.W → Prop}, (∃ w, P w) ↔ ∃ w, P (g.f w) := fun {P} =>
    ⟨fun ⟨w, h⟩ => by obtain ⟨w, rfl⟩ := onto g w; exact ⟨w, h⟩, fun ⟨w, h⟩ => ⟨_, h⟩⟩
  unfold Sim
  refine and_congr (forall_congr' fun i => ?_) (forall_congr' fun i => ?_)
  · rw [onA]; refine forall_congr' fun x => imp_congr (name_iff g z i x) ?_
    rw [onE]; exact exists_congr fun v => and_congr (name_iff g t i v) (g.edge x v)
  · rw [onA]; refine forall_congr' fun x => imp_congr (name_iff g t i x) ?_
    rw [onE]; exact exists_congr fun v => and_congr (name_iff g z i v) (g.edge v x)

/-- One name can be isolated from all names over a finite set. -/
theorem isolate {V V' L : Pow Γ.W} (fL : Finite L) (LV : ∀ w, L w → V' w)
    (up : ∀ w, V' w → ∀ z, Γ.col z = ((Γ.col w).1, S (Γ.col w).2.1, Γ.j 0 Γ.a0) → V z)
    {t : Name Γ} (ht : ∀ i w, t (i, w) → L w) :
    ∃ z : Name Γ, (∃ Z, Finite Z ∧ (∀ w, Z w → V w) ∧ ∀ i w, z (i, w) → Z w) ∧ Sim z t ∧
      ∀ s : Name Γ, (∀ i w, s (i, w) → L w) → Sim z s → s = t := by
  obtain ⟨r, fr, r1, r2⟩ := fL.choice
    (R := fun v x => V x ∧ ∀ w, L w → (Γ.edge x w ↔ w = v)) (by df) (by
      intro v hv
      obtain ⟨i, hi, ei⟩ := Γ.ok_ray _ (Γ.col_ok v)
      have hc : Γ.ok ((Γ.col v).1, S (Γ.col v).2.1, Γ.j 0 Γ.a0) := by
        rw [ei]; exact (Γ.ok_high i hi _ _).mpr rfl
      obtain ⟨z, cz, _, _, hz⟩ := Γ.fresh fL hc ⟨fun w => w = v, by df⟩ zero
      refine ⟨z, up v (LV v hv) z cz, fun w hw => (hz w hw).trans ⟨fun h => h.2, ?_⟩⟩
      rintro rfl; exact ⟨⟨rfl, .inl rfl⟩, rfl⟩)
  let z : Name Γ := ⟨fun p => ∃ v, t (p.1, v) ∧ r (v, p.2), by df⟩
  refine ⟨z, ⟨r.map (fun p => p.2) (by df), fr.map _, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · rintro _ ⟨⟨v, x⟩, h, rfl⟩; exact (r2 v x h).2.1
  · rintro i x ⟨v, h, h'⟩; exact ⟨(v, x), h', rfl⟩
  · rintro i x ⟨v, h, h'⟩; exact ⟨v, h, ((r2 v x h').2.2 v (ht i v h)).mpr rfl⟩
  · intro i v h
    obtain ⟨x, hx⟩ := r1 v (ht i v h)
    exact ⟨x, ⟨v, h, hx⟩, ((r2 v x hx).2.2 v (ht i v h)).mpr rfl⟩
  · intro s hs ⟨h1, h2⟩
    refine Pow.ext fun ⟨i, v⟩ => ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨x, ⟨u, hu, hx⟩, e⟩ := h2 i v h
      exact ((r2 u x hx).2.2 v (hs i v h)).mp e ▸ hu
    · obtain ⟨x, hx⟩ := r1 v (ht i v h)
      obtain ⟨u, hu, e⟩ := h1 i x ⟨v, h, hx⟩
      exact ((r2 v x hx).2.2 u (hs i u hu)).mp e ▸ hu

def sg (v : Γ.W) : Name Γ := ⟨fun p => p.1 = zero ∧ p.2 = v, by df⟩
@[dfn] theorem dsg {A : Type} [Int A] {v : A → Γ.W} (h : Df v) : Df fun a => sg (v a) := by
  unfold sg; df
theorem sg_inj {v w : Γ.W} (h : sg v = sg w) : v = w := by
  have : (sg w) (zero, v) := h ▸ (⟨rfl, rfl⟩ : (sg v) (zero, v)); exact this.2
theorem sg_act (g : Γ.Aut) (v : Γ.W) : act g (sg v) = sg (g.f v) := by
  refine Pow.ext fun ⟨i, y⟩ => ⟨?_, ?_⟩
  · rintro ⟨⟨i', x⟩, ⟨h, h'⟩, p⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj p
    exact ⟨h, congrArg g.f h'⟩
  · rintro ⟨h, h'⟩; exact ⟨(i, v), ⟨h, rfl⟩, Prod.ext rfl h'.symm⟩

section
variable {a : ℕ}
noncomputable def i0 (a : ℕ) : T a := (RT a).nu zero
noncomputable def p0 (a : ℕ) (z : Name Γ) : RawRec Γ a := (⟨fun e => e = z, by df⟩, .em)
noncomputable def p1 (a : ℕ) (z : Name Γ) (v : Γ.W) : RawRec Γ a :=
  (⟨fun e => e = z ∨ e = sg v, by df⟩, ⟨fun x => x.1 = sg v ∧ x.2 = i0 a, by df⟩)
theorem dp0 {A : Type} [Int A] {z : A → Name Γ} (h : Df z) : Df fun x => p0 a (z x) := by
  unfold p0; df
theorem dp1 {A : Type} [Int A] {z : A → Name Γ} {v : A → Γ.W} (h : Df z) (k : Df v) :
    Df fun x => p1 a (z x) (v x) := by unfold p1; df

theorem p0_act (g : Γ.Aut) (z : Name Γ) : act g (p0 a z) = p0 a (act g z) := by
  refine Prod.ext (Pow.ext fun e => ?_) (Pow.ext fun e => ?_)
  · exact ⟨fun ⟨_, h, q⟩ => q.symm.trans (congrArg _ h), fun h => ⟨z, rfl, h.symm⟩⟩
  · exact ⟨fun ⟨_, h, _⟩ => h, False.elim⟩
theorem p1_act (g : Γ.Aut) (z : Name Γ) (v : Γ.W) :
    act g (p1 a z v) = p1 a (act g z) (g.f v) := by
  refine Prod.ext (Pow.ext fun e => ⟨?_, ?_⟩) (Pow.ext fun ⟨e, i⟩ => ⟨?_, ?_⟩)
  · rintro ⟨_, rfl | rfl, rfl⟩
    · exact .inl rfl
    · exact .inr (sg_act g v)
  · rintro (rfl | rfl)
    · exact ⟨z, .inl rfl, rfl⟩
    · exact ⟨sg v, .inr rfl, sg_act g v⟩
  · rintro ⟨⟨e', i'⟩, ⟨h, h'⟩, p⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj p
    exact ⟨(congrArg _ h).trans (sg_act g v), h'⟩
  · rintro ⟨h, h'⟩
    exact ⟨(sg v, i), ⟨rfl, h'⟩, Prod.ext ((sg_act g v).trans h.symm) rfl⟩

theorem p01 {z z' : Name Γ} {v : Γ.W} : p0 a z ≠ p1 a z' v := by
  intro h
  have h := congrArg Prod.snd h
  have : (p1 a z' v).2 (sg v, i0 a) := ⟨rfl, rfl⟩
  rw [← h] at this; exact this
theorem p0_inj {z z' : Name Γ} (h : p0 a z = p0 a z') : z = z' := by
  have h := congrArg Prod.fst h
  have : (p0 a z).1 z := rfl
  rw [h] at this; exact this
theorem p1_inj {z z' : Name Γ} {v v' : Γ.W} (h : p1 a z v = p1 a z' v') : z = z' ∧ v = v' := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  have e : v = v' := by
    have : (p1 a z v).2 (sg v, i0 a) := ⟨rfl, rfl⟩
    rw [h2] at this; exact sg_inj this.1
  subst e
  refine ⟨?_, rfl⟩
  have k1 : (p1 a z v).1 z := .inl rfl
  have k2 : (p1 a z' v).1 z' := .inl rfl
  rw [h1] at k1; rw [← h1] at k2
  rcases k1 with k | k
  · exact k
  · rcases k2 with l | l
    · exact l.symm
    · exact k.trans l.symm
end

/-- Records over the enlarged region give supported sets of lower records. -/
theorem lower {a b : ℕ} (hb : b ≤ n) {V V' : Reg Γ}
    (up : ∀ w, V'.V w → ∀ z, Γ.col z = ((Γ.col w).1, S (Γ.col w).2.1, Γ.j 0 Γ.a0) → V.V z)
    (tips : ∀ (α : T b) v, Γ.col v = (num b, zero, Γ.j b α) → V.V v) :
    ∃ U : Rec b V' → Sup Γ (Rec a V), Df U ∧ (∀ {q q'}, U q = U q' → q = q') ∧
      ∀ (g : Γ.Aut) q, U (act g q) = act g (U q) := by
  have djb := Γ.dj b hb
  have dq : Df fun q : Rec b V' => q.1 := Rec.dval Df.id'
  have dr : Df fun p : Rec a V => p.1 := Rec.dval Df.id'
  let R : Rec b V' → Rec a V → Prop := fun q p =>
    (∃ z t, q.1.1 t ∧ Sim z t ∧ p.1 = p0 a z) ∨
      ∃ z v t α, q.1.2 (t, α) ∧ Sim z t ∧ Γ.col v = (num b, zero, Γ.j b α) ∧ p.1 = p1 a z v
  have dR : Dp fun x : Rec b V' × Rec a V => R x.1 x.2 := by
    have h0 : Df fun z : Name Γ => p0 a z := dp0 Df.id'
    have h1 : Df fun x : Name Γ × Γ.W => p1 a x.1 x.2 := dp1 (by df) (by df)
    dsimp only [R]; df
  have fwd : ∀ (g : Γ.Aut) q p, R q p → R (act g q) (act g p) := by
    rintro g q p (⟨z, t, h1, h2, h3⟩ | ⟨z, v, t, α, h1, h2, h3, h4⟩)
    · exact .inl ⟨act g z, act g t, ⟨t, h1, rfl⟩, (sim_act g z t).mpr h2,
        (congrArg (act g) h3).trans (p0_act g z)⟩
    · exact .inr ⟨act g z, g.f v, act g t, α, ⟨(t, α), h1, rfl⟩, (sim_act g z t).mpr h2,
        (g.col v).trans h3, (congrArg (act g) h4).trans (p1_act g z v)⟩
  have both : ∀ (g : Γ.Aut) q p, R (act g q) (act g p) ↔ R q p := by
    refine fun g q p => ⟨fun h => ?_, fwd g q p⟩
    obtain ⟨l, _, _, l3, _⟩ := Act.inv (X := Rec b V' × Rec a V) g
    have := fwd l _ _ h
    rw [show act l (act g q) = q from congrArg Prod.fst (l3 (q, p)),
      show act l (act g p) = p from congrArg Prod.snd (l3 (q, p))] at this
    exact this
  let U0 : Rec b V' → Pow (Rec a V) := fun q => ⟨R q, dR.slice q⟩
  have ok : ∀ q, ∃ E : Pow Γ.W, Finite E ∧ Supp (U0 q) E := by
    intro q
    obtain ⟨L, fL, _, sL⟩ := Rec.cover q
    refine ⟨L, fL, fun g hg p => ?_⟩
    have := both g q p
    rw [sL g hg] at this; exact this
  refine ⟨fun q => ⟨U0 q, ok q⟩, Sup.dinto (Df.lam dR), ?_, ?_⟩
  · -- recovery
    have half : ∀ q q' : Rec b V', U0 q = U0 q' →
        (∀ t, q.1.1 t → q'.1.1 t) ∧ ∀ t α, q.1.2 (t, α) → q'.1.2 (t, α) := by
      intro q q' e
      obtain ⟨L1, f1, V1, h1⟩ := q.2.2
      obtain ⟨L2, f2, V2, h2⟩ := q'.2.2
      have iso := fun t (ht : q.1.1 t) => isolate (V := V.V) (f1.un f2)
        (fun w h => h.elim (V1 w) (V2 w)) up (t := t) fun i w h => .inl (h1 t ht i w h)
      have sub : ∀ p, R q p → R q' p := fun p h => by
        have : U0 q p := h
        rw [e] at this; exact this
      constructor
      · intro t ht
        obtain ⟨z, ⟨Z, fZ, ZV, hZ⟩, sz, uz⟩ := iso t ht
        have ok : IsRec V.V (p0 a z) := ⟨fun _ _ h => h.elim, Z, fZ, ZV, by
          rintro _ rfl; exact hZ⟩
        rcases sub ⟨_, ok⟩ (.inl ⟨z, t, ht, sz, rfl⟩) with ⟨z', t', h3, h4, h5⟩ | ⟨_, _, _, _, _, _, _, h5⟩
        · obtain rfl := p0_inj h5
          exact uz t' (fun i w h => .inr (h2 t' h3 i w h)) h4 ▸ h3
        · exact absurd h5 p01
      · intro t α hα
        have ht := q.2.1 _ _ hα
        obtain ⟨z, ⟨Z, fZ, ZV, hZ⟩, sz, uz⟩ := iso t ht
        obtain ⟨v, cv, _⟩ := Γ.fresh Finite.em (Γ.ok_tip b hb α) .em zero
        have ok : IsRec V.V (p1 a z v) := by
          refine ⟨fun e i h => .inr h.1, Z.ins v, fZ.ins v, ?_, ?_⟩
          · rintro w (rfl | h)
            · exact tips α w cv
            · exact ZV w h
          · rintro _ (rfl | rfl) i w h
            · exact .inr (hZ i w h)
            · exact .inl h.2
        rcases sub ⟨_, ok⟩ (.inr ⟨z, v, t, α, hα, sz, cv, rfl⟩) with
          ⟨_, _, _, _, h5⟩ | ⟨z', v', t', α', h3, h4, h5, h6⟩
        · exact absurd h5.symm p01
        · obtain ⟨rfl, rfl⟩ := p1_inj h6
          have ea := Γ.j_inj b hb (Prod.mk.inj (Prod.mk.inj (cv.symm.trans h5)).2).2
          rw [ea, ← uz t' (fun i w h => .inr (h2 t' (q'.2.1 _ _ h3) i w h)) h4]; exact h3
    intro q q' e
    have e : U0 q = U0 q' := congrArg Subtype.val e
    obtain ⟨a1, a2⟩ := half q q' e
    obtain ⟨b1, b2⟩ := half q' q e.symm
    exact Subtype.ext (Prod.ext (Pow.ext fun t => ⟨a1 t, b1 t⟩)
      (Pow.ext fun ⟨t, α⟩ => ⟨a2 t α, b2 t α⟩))
  · intro g q
    refine Subtype.ext (Pow.ext fun p => ?_)
    obtain ⟨p, rfl⟩ := onto g p
    exact (both g q p).trans (push_iff g (U0 q) p).symm
end ExactMac.Internal
