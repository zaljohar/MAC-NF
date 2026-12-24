import ExactMac.Uniform.Record

/-!
# The first injection

A supported set of records is described at every numbering of its least
support, by the numbered pictures of its members over that numbering.
-/

namespace ExactMac.Internal.Uniform
variable [G : Gnd] [H : Twr] {Γ : Graph}
open Graph Act

abbrev NN [Gnd] := Pow (N × N)
abbrev Pic (a k : N) := Pow NN × Pow (NN × T a) × NN × NN × NN × NN × NN × Pow (N × Q k)

def hat (φ e : Name Γ) : NN := ⟨fun p => ∃ w, e (p.1, w) ∧ φ (p.2, w), by df⟩
@[dfn] theorem dhat {A : Type} [Int A] {φ e : A → Name Γ} (h : Df φ) (k : Df e) :
    Df fun a => hat (φ a) (e a) := by unfold hat; df

theorem dj {k : N} (hk : LE (S k) ht) {A : Type} [Int A] {f : A → T (S k)} (h : Df f) :
    Df fun x => Γ.j (S k) (f x) := Df.comp (Γ.dj _ hk) h
@[dfn] theorem dopn {k : N} {A : Type} [Int A] {f : A → T (S k)} (h : Df f) :
    Df fun x => opn (f x) := Df.comp Df.opn0 h

section
variable {a k : N} (hk : LE (S k) ht)

def pic (φ e : Name Γ) (r : RawRec Γ a) : Pic a k :=
  (⟨fun x => ∃ e1, r.1 e1 ∧ x = hat φ e1, by df⟩,
   ⟨fun x => ∃ e1, r.2 (e1, x.2) ∧ x.1 = hat φ e1, by df⟩,
   hat φ e,
   ⟨fun x => ∃ w w', φ (x.1, w) ∧ φ (x.2, w') ∧ Γ.edge w w', by df⟩,
   ⟨fun x => ∃ w, φ (x.1, w) ∧ x.2 = (Γ.col w).1, by df⟩,
   ⟨fun x => ∃ w, φ (x.1, w) ∧ x.2 = (Γ.col w).2.1, by df⟩,
   hat φ φ,
   ⟨fun x => ∃ w s, φ (x.1, w) ∧ (Γ.col w).2.2 = Γ.j (S k) s ∧ (opn s) x.2, by
      have := Γ.dj _ hk; df⟩)

theorem dpic {A : Type} [Int A] {φ e : A → Name Γ} {r : A → RawRec Γ a} (h : Df φ) (h' : Df e)
    (h2 : Df r) : Df fun x => pic hk (φ x) (e x) (r x) := by
  have := Γ.dj _ hk; unfold pic; df

theorem hat_act (g : Γ.Aut) (φ e : Name Γ) : hat (act g φ) (act g e) = hat φ e := by
  refine Pow.ext fun ⟨i, m⟩ => ⟨?_, ?_⟩
  · rintro ⟨w, h, h'⟩
    obtain ⟨w, rfl⟩ := onto g w
    exact ⟨w, (name_iff g e i w).mp h, (name_iff g φ m w).mp h'⟩
  · rintro ⟨w, h, h'⟩; exact ⟨g.f w, (name_iff g e i w).mpr h, (name_iff g φ m w).mpr h'⟩

theorem pic_act (g : Γ.Aut) (φ e : Name Γ) (r : RawRec Γ a) :
    pic hk (act g φ) (act g e) (act g r) = pic hk φ e r := by
  have on : ∀ {P : Γ.W → Prop}, (∃ w, P w) ↔ ∃ w, P (g.f w) := fun {P} =>
    ⟨fun ⟨w, h⟩ => by obtain ⟨w, rfl⟩ := onto g w; exact ⟨w, h⟩, fun ⟨w, h⟩ => ⟨_, h⟩⟩
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext (hat_act g φ e) (Prod.ext ?_ (Prod.ext ?_
    (Prod.ext ?_ (Prod.ext (hat_act g φ φ) ?_))))))
  · refine Pow.ext fun x => ⟨?_, ?_⟩
    · rintro ⟨_, ⟨e1, h, rfl⟩, rfl⟩; exact ⟨e1, h, hat_act g φ e1⟩
    · rintro ⟨e1, h, rfl⟩; exact ⟨_, ⟨e1, h, rfl⟩, (hat_act g φ e1).symm⟩
  · refine Pow.ext fun ⟨x, i⟩ => ⟨?_, ?_⟩
    · rintro ⟨_, ⟨⟨e1, i'⟩, h, q⟩, e⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj q
      exact ⟨e1, h, e.trans (hat_act g φ e1)⟩
    · rintro ⟨e1, h, e⟩; exact ⟨_, ⟨(e1, i), h, rfl⟩, e.trans (hat_act g φ e1).symm⟩
  · refine Pow.ext fun ⟨x, y⟩ => ?_
    change (∃ w w', _) ↔ ∃ w w', _
    rw [on]; refine exists_congr fun w => ?_
    rw [on]; refine exists_congr fun w' => ?_
    exact and_congr (name_iff g φ x w) (and_congr (name_iff g φ y w') (g.edge w w'))
  · refine Pow.ext fun ⟨x, y⟩ => ?_
    change (∃ w, _) ↔ ∃ w, _
    rw [on]; refine exists_congr fun w => and_congr (name_iff g φ x w) ?_
    rw [g.col]
  · refine Pow.ext fun ⟨x, y⟩ => ?_
    change (∃ w, _) ↔ ∃ w, _
    rw [on]; refine exists_congr fun w => and_congr (name_iff g φ x w) ?_
    rw [g.col]
  · refine Pow.ext fun ⟨x, y⟩ => ?_
    change (∃ w, _) ↔ ∃ w, _
    rw [on]; refine exists_congr fun w => exists_congr fun s => and_congr (name_iff g φ x w) ?_
    rw [g.col]

/-- A functional relation on a finite set has a finite graph. -/
theorem _root_.ExactMac.Internal.Finite.graph1 {A B : Type} [Int A] [Int B] {s : Pow A} (h : Finite s) {r : Pow (A × B)}
    (d : ∀ a b, r (a, b) → s a) (u : ∀ a b c, r (a, b) → r (a, c) → b = c) : Finite r := by
  have hs : Finite (⟨fun a => s a ∧ ∃ b, r (a, b), by df⟩ : Pow A) := h.sub fun _ h => h.1
  obtain ⟨t, ft, h1, h2⟩ := hs.choice (R := fun a b => r (a, b)) (by df) fun a h => h.2
  refine ft.sub fun ⟨a, b⟩ h => ?_
  obtain ⟨c, hc⟩ := h1 a ⟨d a b h, b, h⟩
  exact u a b c h (h2 a c hc).2 ▸ hc

/-- Equal pictures over one numbering come from an automorphism fixing it. -/
theorem pic_eq {M M' : Pow Γ.W} (fM : Finite M) {φ φ' e : Name Γ}
    (nφ : Numbers M φ) (nφ' : Numbers M' φ') (ne : ∀ i v w, e (i, v) → e (i, w) → v = w)
    (vis : ∀ w, M w ∨ M' w → (∃ s : T (S k), (Γ.col w).2.2 = Γ.j (S k) s) ∨ ∃ i, e (i, w))
    {r r' : RawRec Γ a} (h1 : ∀ e i, r.2 (e, i) → r.1 e) (h1' : ∀ e i, r'.2 (e, i) → r'.1 e)
    (hr : ∀ e, r.1 e → ∀ i w, e (i, w) → M w) (hr' : ∀ e, r'.1 e → ∀ i w, e (i, w) → M' w)
    (he : ∀ i w, e (i, w) → M w)
    (E : pic hk φ e r = pic hk φ' e r') :
    ∃ g : Γ.Aut, (∀ i w, e (i, w) → g.f w = w) ∧ act g r = r' := by
  have E1 := congrArg (fun p : Pic a k => p.1) E
  have E2 := congrArg (fun p : Pic a k => p.2.1) E
  have E3 := congrArg (fun p : Pic a k => p.2.2.1) E
  have E4 := congrArg (fun p : Pic a k => p.2.2.2.1) E
  have E5 := congrArg (fun p : Pic a k => p.2.2.2.2.1) E
  have E6 := congrArg (fun p : Pic a k => p.2.2.2.2.2.1) E
  have E8 := congrArg (fun p : Pic a k => p.2.2.2.2.2.2.2) E
  have via : ∀ {A : Type} [Int A] {s t : Pow A}, s = t → ∀ x, s x ↔ t x := by
    rintro A _ s t rfl x; exact Iff.rfl
  have dom : ∀ m w, φ (m, w) → ∃ w', φ' (m, w') := fun m w h =>
    ((via E5 (m, _)).mp ⟨w, h, rfl⟩).imp fun _ h => h.1
  have dom' : ∀ m w, φ' (m, w) → ∃ w', φ (m, w') := fun m w h =>
    ((via E5 (m, _)).mpr ⟨w, h, rfl⟩).imp fun _ h => h.1
  let t : Pow (Γ.W × Γ.W) := ⟨fun p => ∃ m, φ (m, p.1) ∧ φ' (m, p.2), by df⟩
  have ft : Finite t := fM.graph1 (r := t) (fun x y ⟨m, h, _⟩ => (nφ.2.1 x).mpr ⟨m, h⟩)
    fun x y z ⟨m, h, k⟩ ⟨m', h', k'⟩ => by
      obtain rfl := nφ.2.2 _ _ _ h h'; exact nφ'.1 _ _ _ k k'
  obtain ⟨g, hg⟩ := homogeneous ft (by
      rintro x y ⟨m, h, h'⟩
      have u : ∀ z, φ' (m, z) → z = y := fun z k => nφ'.1 _ _ _ k h'
      obtain ⟨z, hz, e1⟩ := (via E5 (m, _)).mp ⟨x, h, rfl⟩
      obtain rfl := u z hz
      obtain ⟨z', hz', e2⟩ := (via E6 (m, _)).mp ⟨x, h, rfl⟩
      obtain rfl := u z' hz'
      rcases vis x (.inl ((nφ.2.1 x).mpr ⟨m, h⟩)) with ⟨s, hs⟩ | ⟨i, hi⟩
      swap
      · obtain ⟨v, hv, hm⟩ := (via E3 (i, m)).mp ⟨x, hi, h⟩
        exact congrArg Γ.col ((ne _ _ _ hi hv).trans (u v hm))
      rcases vis z' (.inr ((nφ'.2.1 z').mpr ⟨m, h'⟩)) with ⟨s', hs'⟩ | ⟨i, hi⟩
      swap
      · obtain ⟨v, hv, hm⟩ := (via E3 (i, m)).mpr ⟨z', hi, h'⟩
        exact congrArg Γ.col ((nφ.1 _ _ _ h hm).trans (ne _ _ _ hv hi))
      have st : s = s' := by
        refine opn_inj ((LE.step k).trans hk) (Pow.ext fun q => ⟨fun hq => ?_, fun hq => ?_⟩)
        · obtain ⟨z, s1, hz, e3, h3⟩ := (via E8 (m, q)).mp ⟨x, s, h, hs, hq⟩
          obtain rfl := u z hz
          rwa [← Γ.j_inj _ hk (hs'.symm.trans e3)] at h3
        · obtain ⟨z, s1, hz, e3, h3⟩ := (via E8 (m, q)).mpr ⟨z', s', h', hs', hq⟩
          obtain rfl := nφ.1 _ _ _ hz h
          rwa [← Γ.j_inj _ hk (hs.symm.trans e3)] at h3
      exact Prod.ext e1 (Prod.ext e2 (hs.trans (st ▸ hs'.symm)))) (by
      rintro x y z w ⟨m, h, h'⟩ ⟨m', l, l'⟩
      constructor
      · rintro rfl; obtain rfl := nφ.2.2 _ _ _ h l; exact nφ'.1 _ _ _ h' l'
      · rintro rfl; obtain rfl := nφ'.2.2 _ _ _ h' l'; exact nφ.1 _ _ _ h l) (by
      rintro x y z w ⟨m, h, h'⟩ ⟨m', l, l'⟩
      constructor
      · intro q
        obtain ⟨u, v, hu, hv, q⟩ := (via E4 (m, m')).mp ⟨x, z, h, l, q⟩
        obtain rfl := nφ'.1 _ _ _ hu h'; obtain rfl := nφ'.1 _ _ _ hv l'; exact q
      · intro q
        obtain ⟨u, v, hu, hv, q⟩ := (via E4 (m, m')).mpr ⟨y, w, h', l', q⟩
        obtain rfl := nφ.1 _ _ _ hu h; obtain rfl := nφ.1 _ _ _ hv l; exact q)
  have hg : ∀ m x y, φ (m, x) → φ' (m, y) → g.f x = y := fun m x y h h' => hg x y ⟨m, h, h'⟩
  -- transport of names
  have nm : ∀ e1 e2 : Name Γ, (∀ i w, e1 (i, w) → M w) → (∀ i w, e2 (i, w) → M' w) →
      hat φ e1 = hat φ' e2 → act g e1 = e2 := by
    intro e1 e2 v1 v2 q
    refine Pow.ext fun ⟨i, y⟩ => ⟨?_, fun h => ?_⟩
    · rintro ⟨⟨i', x⟩, h, p⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj p
      obtain ⟨m, hm⟩ := (nφ.2.1 x).mp (v1 _ _ h)
      obtain ⟨y, h', hy⟩ := (via q (i', m)).mp ⟨x, h, hm⟩
      change e2 (i', g.f x)
      rw [hg m x y hm hy]; exact h'
    · obtain ⟨m, hm⟩ := (nφ'.2.1 y).mp (v2 _ _ h)
      obtain ⟨x, h', hx⟩ := (via q (i, m)).mpr ⟨y, h, hm⟩
      exact ⟨(i, x), h', Prod.ext rfl (hg m x y hx hm)⟩
  refine ⟨g, fun i w h => ?_, Prod.ext (Pow.ext fun x => ⟨?_, ?_⟩) (Pow.ext fun ⟨x, i⟩ => ⟨?_, ?_⟩)⟩
  · obtain ⟨m, hm⟩ := (nφ.2.1 w).mp (he i w h)
    obtain ⟨w', h', hw⟩ := (via E3 (i, m)).mp ⟨w, h, hm⟩
    rw [hg m w w' hm hw]; exact ne _ _ _ h' h
  · rintro ⟨e1, h, rfl⟩
    obtain ⟨e2, h', q⟩ := (via E1 _).mp ⟨e1, h, rfl⟩
    change r'.1 (act g e1)
    rw [nm e1 e2 (hr _ h) (hr' _ h') q]; exact h'
  · intro h'
    obtain ⟨e1, h, q⟩ := (via E1 _).mpr ⟨x, h', rfl⟩
    exact ⟨e1, h, nm e1 x (hr _ h) (hr' _ h') q.symm⟩
  · rintro ⟨⟨e1, i'⟩, h, p⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj p
    obtain ⟨e2, h', q⟩ := (via E2 (_, i')).mp ⟨e1, h, rfl⟩
    change r'.2 (act g e1, i')
    rw [nm e1 e2 (hr _ (h1 _ _ h)) (hr' _ (h1' _ _ h')) q]; exact h'
  · intro h'
    obtain ⟨e1, h, q⟩ := (via E2 (_, i)).mpr ⟨x, h', rfl⟩
    exact ⟨(e1, i), h, Prod.ext (nm e1 x (hr _ (h1 _ _ h)) (hr' _ (h1' _ _ h')) q.symm) rfl⟩
end

theorem code_pic {a k : N} (hk : LE k ht) (h : LE a k) : Emb (Pic a k) (T (S k)) := by
  have hn : Emb N (T k) := Emb.nat (RT k)
  have h2 : Emb NN (Q k) := (Emb.prod (RT k) hn hn).pow
  have hq : Emb N (Q k) := Emb.nat (RQ k)
  have h3 : Emb (N × N) (Q k) := Emb.prod (RQ k) hq hq
  exact code8 hk h2 (Emb.prod (RQ k) h2 ((Emb.le h).trans Emb.sing)) h3 h3 h3 h3 h3
    (Emb.prod (RQ k) hq .refl)

theorem numbers_act (g : Γ.Aut) {M M' : Pow Γ.W} (h : ∀ w, M' (g.f w) ↔ M w) (φ : Name Γ) :
    Numbers M' (act g φ) ↔ Numbers M φ := by
  have on : ∀ {P : Γ.W → Prop}, (∀ w, P w) ↔ ∀ w, P (g.f w) := fun {P} =>
    ⟨fun h w => h _, fun h w => by obtain ⟨w, rfl⟩ := onto g w; exact h w⟩
  unfold Numbers
  refine and_congr ?_ (and_congr ?_ ?_)
  · refine forall_congr' fun i => ?_
    rw [on]; refine forall_congr' fun v => ?_
    rw [on]; refine forall_congr' fun w => ?_
    rw [name_iff, name_iff]
    exact imp_congr Iff.rfl (imp_congr Iff.rfl ⟨g.inj, congrArg _⟩)
  · rw [on]; refine forall_congr' fun w => ?_
    rw [h]; exact iff_congr Iff.rfl (exists_congr fun i => name_iff g φ i w)
  · refine forall_congr' fun i => forall_congr' fun j => ?_
    rw [on]; refine forall_congr' fun w => ?_
    rw [name_iff, name_iff]

/-- All supported sets of records are named by records at a higher level. -/
theorem upper {a k : N} (hk : LE (S k) ht) (ak : LE a k) {V V' : Reg Γ}
    (near : ∀ w, Near V.V w → V'.V w)
    (vis : ∀ w, V.V w → ∃ s : T (S k), (Γ.col w).2.2 = Γ.j (S k) s) :
    ∃ U : Sup Γ (Rec a V) → Rec (S k) V', Df U ∧ (∀ {S S'}, U S = U S' → S = S') ∧
      ∀ (g : Γ.Aut) S, U (act g S) = act g (U S) := by
  obtain ⟨c, dc, ci⟩ := code_pic (a := a) (k := k) ((LE.step k).trans hk) ak
  let L : Sup Γ (Rec a V) → Pow Γ.W := fun S => lsup Γ S.1
  have fL : ∀ S, Finite (L S) := fun S => S.2.elim fun E h => (lsup_spec h.1 h.2).1
  have sL : ∀ S : Sup Γ (Rec a V), Supp S.1 (L S) := fun S => S.2.elim fun E h => (lsup_spec h.1 h.2).2
  have LV : ∀ S w, L S w → V'.V w := fun S w h => S.2.elim fun E k =>
    near w (lsup_near k.1 k.2 Rec.cover V.cl w h)
  have Lact : ∀ (g : Γ.Aut) S w, L (act g S) (g.f w) ↔ L S w := fun g S w => lsup_push g w
  let Ok : Sup Γ (Rec a V) → Rec a V → Pow Γ.W → Name Γ → Prop := fun S p M φ =>
    Finite M ∧ (∀ w, M w → V.V w ∨ L S w) ∧ Numbers M φ ∧
      (∀ e1, p.1.1 e1 → ∀ i w, e1 (i, w) → M w) ∧ ∀ w, L S w → M w
  let TT : Sup Γ (Rec a V) → Name Γ → T (S k) → Prop := fun S e τ =>
    Numbers (L S) e ∧ ∃ p : Rec a V, S.1 p ∧ ∃ M φ, Ok S p M φ ∧ τ = c (pic hk φ e p.1)
  have dv : Df fun S : Sup Γ (Rec a V) => S.1 := Sup.dval Df.id'
  have dr : Df fun p : Rec a V => p.1 := Rec.dval Df.id'
  have dp : Df fun x : Name Γ × Name Γ × RawRec Γ a => pic (k := k) hk x.1 x.2.1 x.2.2 :=
    dpic hk (by df) (by df) (by df)
  have dT : Dp fun x : Sup Γ (Rec a V) × Name Γ × T (S k) => TT x.1 x.2.1 x.2.2 := by
    dsimp only [TT, Ok, L]; df
  let U0 : Sup Γ (Rec a V) → RawRec Γ (S k) := fun S =>
    (⟨fun e => Numbers (L S) e, by df⟩, ⟨fun x => TT S x.1 x.2, by df⟩)
  have ok : ∀ S, IsRec V'.V (U0 S) := fun S =>
    ⟨fun e i h => h.1, L S, fL S, LV S, fun e h i w k => (h.2.1 w).mpr ⟨i, k⟩⟩
  have good : ∀ S (p : Rec a V), ∃ M φ, Ok S p M φ := by
    intro S p
    obtain ⟨K, fK, KV, hK⟩ := p.2.2
    have f := (fL S).un fK
    obtain ⟨φ, hφ⟩ := f.numbers
    exact ⟨_, φ, f, fun w h => h.elim .inr fun h => .inl (KV w h), hφ,
      fun e h i w l => .inr (hK e h i w l), fun w h => .inl h⟩
  have read : ∀ S e, Numbers (L S) e → ∀ p M φ, Ok S p M φ →
      (S.1 p ↔ TT S e (c (pic hk φ e p.1))) := by
    intro S e he p M φ h
    refine ⟨fun k => ⟨he, p, k, M, φ, h, rfl⟩, ?_⟩
    rintro ⟨_, p', hp', M', φ', h', q⟩
    obtain ⟨g, g1, g2⟩ := pic_eq hk h'.1 h'.2.2.1 h.2.2.1 he.1
      (fun w x => (x.elim (h'.2.1 w) (h.2.1 w)).imp (vis w) (he.2.1 w).mp) p'.2.1 p.2.1 h'.2.2.2.1 h.2.2.2.1
      (fun i w x => h'.2.2.2.2 w ((he.2.1 w).mpr ⟨i, x⟩)) (ci q).symm
    have : act g p' = p := Subtype.ext g2
    rw [← this]
    refine (sL S g (fun w hw => ?_) p').mpr hp'
    obtain ⟨i, hi⟩ := (he.2.1 w).mp hw
    exact g1 i w hi
  refine ⟨fun S => ⟨U0 S, ok S⟩, Rec.dinto (by dsimp only [U0, L]; df), ?_, ?_⟩
  · intro S S' q
    have q := congrArg Subtype.val q
    have q1 := congrArg Prod.fst q
    have q2 := congrArg Prod.snd q
    obtain ⟨e, he⟩ := (fL S).numbers
    have he' : Numbers (L S') e := by
      have : (U0 S).1 e := he
      rw [show (U0 S).1 = (U0 S').1 from q1] at this; exact this
    have LL : ∀ w, L S w ↔ L S' w := fun w => (he.2.1 w).trans (he'.2.1 w).symm
    refine Subtype.ext (Pow.ext fun p => ?_)
    obtain ⟨M, φ, h⟩ := good S p
    have h' : Ok S' p M φ := ⟨h.1, fun w l => (h.2.1 w l).imp id (LL w).mp, h.2.2.1, h.2.2.2.1, fun w l => h.2.2.2.2 w ((LL w).mpr l)⟩
    rw [read S e he p M φ h, read S' e he' p M φ h']
    change (U0 S).2 (e, _) ↔ (U0 S').2 (e, _)
    rw [show (U0 S).2 = (U0 S').2 from q2]
  · intro g S
    have fwd : ∀ (g : Γ.Aut) S e τ, TT S e τ → TT (act g S) (act g e) τ := by
      rintro g S e τ ⟨he, p, hp, M, φ, h, rfl⟩
      have hM : ∀ w, (M.map g.f (by df)) (g.f w) ↔ M w := fun w =>
        ⟨fun ⟨v, h, q⟩ => g.inj q ▸ h, fun h => ⟨w, h, rfl⟩⟩
      refine ⟨(numbers_act g (Lact g S) e).mpr he, act g p, (Sup.act_iff g S p).mpr hp,
        M.map g.f (by df), act g φ, ⟨h.1.map _, ?_, (numbers_act g hM φ).mpr h.2.2.1, ?_, ?_⟩,
        congrArg c (pic_act hk g φ e p.1).symm⟩
      · rintro w ⟨v, hv, rfl⟩; exact (h.2.1 v hv).imp (V.cl g v) (Lact g S v).mpr
      · rintro _ ⟨e1, h1, rfl⟩ i w ⟨⟨i', v⟩, h2, r⟩
        exact ⟨v, h.2.2.2.1 e1 h1 _ _ h2, congrArg Prod.snd r⟩
      · intro w hw
        obtain ⟨v, rfl⟩ := onto g w
        exact ⟨v, h.2.2.2.2 v ((Lact g S v).mp hw), rfl⟩
    refine Subtype.ext (Prod.ext (Pow.ext fun e => ?_) (Pow.ext fun ⟨e, τ⟩ => ?_))
    · obtain ⟨e, rfl⟩ := onto g e
      exact (numbers_act g (Lact g S) e).trans (pow_iff g (U0 S).1 e).symm
    · obtain ⟨e, rfl⟩ := onto g e
      refine Iff.trans ?_ (pow_iff g (U0 S).2 (e, τ)).symm
      refine ⟨fun h => ?_, fwd g S e τ⟩
      obtain ⟨l, _, _, l3, _⟩ := Act.inv (X := Name Γ) g
      obtain ⟨l', l1', _, l3', _⟩ := Act.inv (X := Sup Γ (Rec a V)) g
      have := fwd l' _ _ _ h
      rw [l3'] at this
      have e' : act l' (act g e) = e := by
        obtain ⟨m, hm⟩ := Aut.mul l' g
        rw [← Act.comp hm, Act.one fun w => (hm w).trans (l1' w)]
      rw [e'] at this; exact this
end ExactMac.Internal.Uniform
