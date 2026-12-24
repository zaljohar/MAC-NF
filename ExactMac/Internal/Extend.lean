import ExactMac.Internal.Graph

/-!
# Extension by stages

A correspondence of colours that preserves compatibility lifts to an
isomorphism of the induced graphs extending any finite partial one. All new
partners of one birth stage are described at once, from birth lists and one
numbering of the seed. The invariant says that earlier neighbours of a
matched vertex are matched, except at the seed.
-/

namespace ExactMac.Internal
variable [G : Gnd] {n : ℕ} (Γ : Graph n)

noncomputable instance : Int Γ.W := Γ.int

namespace Graph
def edge (v w : Γ.W) : Prop := (∃ k, Γ.nb v (k, w)) ∨ ∃ k, Γ.nb w (k, v)
end Graph

section
variable {X : Type} [Int X]
@[dfn] theorem Df.col {f : X → Γ.W} (h : Df f) : Df fun x => Γ.col (f x) := Df.comp Γ.dcol h
@[dfn] theorem Df.birth {f : X → Γ.W} (h : Df f) : Df fun x => Γ.birth (f x) := Df.comp Γ.dbirth h
@[dfn] theorem Df.nb {f : X → Γ.W} (h : Df f) : Df fun x => Γ.nb (f x) := Df.comp Γ.dnb h
@[dfn] theorem Df.lab {f : X → Γ.W} (h : Df f) : Df fun x => Γ.lab (f x) := Df.comp Γ.dlab h
@[dfn] theorem Df.ix {f : X → Γ.W} (h : Df f) : Df fun x => Γ.ix (f x) := Df.comp Γ.dix h
@[dfn] theorem Dp.ok {f : X → Col n} (h : Df f) : Dp fun x => Γ.ok (f x) := Dp.comp Γ.dok h
@[dfn] theorem Dp.edge {f g : X → Γ.W} (h : Df f) (k : Df g) : Dp fun x => Γ.edge (f x) (g x) := by
  unfold Graph.edge; df
@[dfn] theorem Df.nu {k : ℕ} {f : X → N} (h : Df f) : Df fun x => (RQ k).nu (f x) :=
  Df.comp (RQ k).dnu h
@[dfn] theorem Df.pr {k : ℕ} {f g : X → Q k} (h : Df f) (h' : Df g) :
    Df fun x => (RQ k).pr (f x) (g x) := Df.comp2 (RQ k).dpr h h'
end

namespace Graph
theorem edge_symm {v w : Γ.W} (h : Γ.edge v w) : Γ.edge w v := h.symm
theorem edge_fit {v w : Γ.W} (h : Γ.edge v w) : Fit (Γ.col v) (Γ.col w) :=
  h.elim (fun ⟨_, h⟩ => (Γ.nb_ok _ _ _ h).2) fun ⟨_, h⟩ => (Γ.nb_ok _ _ _ h).2.symm
theorem edge_earlier {v w : Γ.W} (h : Γ.edge v w) (l : LE (Γ.birth w) (Γ.birth v)) :
    ∃ k, Γ.nb v (k, w) := h.resolve_right fun ⟨_, h⟩ =>
  LT.irrefl _ (LE.trans (Γ.nb_ok _ _ _ h).1 l)
theorem edge_same {v w : Γ.W} (e : Γ.birth v = Γ.birth w) : ¬ Γ.edge v w := by
  rintro (⟨k, h⟩ | ⟨k, h⟩)
  · exact LT.irrefl _ (e ▸ (Γ.nb_ok _ _ _ h).1)
  · exact LT.irrefl _ (e ▸ (Γ.nb_ok _ _ _ h).1)

/-- A fresh vertex of a given colour with a given pattern on a finite set. -/
theorem fresh {s : Pow Γ.W} (hs : Finite s) {c : Col n} (hc : Γ.ok c) (P : Pow Γ.W) (m0 : N) :
    ∃ v, Γ.col v = c ∧ LT m0 (Γ.birth v) ∧ ¬ s v ∧
      ∀ w, s w → (Γ.edge v w ↔ Fit c (Γ.col w) ∧ P w) := by
  obtain ⟨m, hm⟩ := hs.bound Γ.dbirth
  obtain ⟨e, h1, h2, h3⟩ := hs.numbers
  obtain ⟨t, l1, l2⟩ : ∃ t, LE m t ∧ LT m0 t := by
    rcases LE.total m (S m0) with h | h
    · exact ⟨_, h, .refl _⟩
    · exact ⟨m, .refl _, h.le⟩
  let L : Pow (Q n × Γ.W) := ⟨fun p => ∃ i, p.1 = (RQ n).nu i ∧ e (i, p.2) ∧
    Fit c (Γ.col p.2) ∧ P p.2, by df⟩
  obtain ⟨v, b, hv, _, nb⟩ := Γ.node t c (Γ.j 0 Γ.a0) L hc (by
    rintro k x y ⟨i, rfl, h, _⟩ ⟨i', e', h', _⟩
    obtain rfl := (RQ n).nu_inj e'
    exact h1 _ _ _ h h') (by
    rintro k x ⟨i, _, h, f, _⟩
    exact ⟨(hm x ((h2 x).mpr ⟨i, h⟩)).trans l1, f⟩)
  have later : ∀ w, s w → LT (Γ.birth w) (Γ.birth v) := fun w h => b ▸ (hm w h).trans l1
  refine ⟨v, hv, b ▸ l2, fun h => LT.irrefl _ (later v h), fun w hw => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨k, h⟩ := Γ.edge_earlier h (later w hw).le
    rw [nb] at h
    obtain ⟨_, _, _, h⟩ := h; exact h
  · obtain ⟨i, hi⟩ := (h2 w).mp hw
    exact .inl ⟨_, by rw [nb]; exact ⟨i, rfl, hi, h⟩⟩

/-! ## Correspondences -/

/-- An injective partial map of colours preserving compatibility. -/
structure Shades (R : Col n → Col n → Prop) : Prop where
  d : Dp fun p : Col n × Col n => R p.1 p.2
  okl : ∀ {a b}, R a b → Γ.ok a
  okr : ∀ {a b}, R a b → Γ.ok b
  uniq : ∀ {a b c}, R a b → R a c → b = c
  inj : ∀ {a b c}, R a c → R b c → a = b
  fit : ∀ {a b c d}, R a b → R c d → (Fit a c ↔ Fit b d)

theorem Shades.flip {R : Col n → Col n → Prop} (h : Γ.Shades R) : Γ.Shades fun a b => R b a where
  d := by have := h.d; df
  okl := h.okr
  okr := h.okl
  uniq := h.inj
  inj := h.uniq
  fit h1 h2 := (h.fit h1 h2).symm

def tr (P : Pow (Γ.W × Γ.W)) : Pow (Γ.W × Γ.W) := ⟨fun p => P (p.2, p.1), by df⟩

structure Match (R : Col n → Col n → Prop) (P : Pow (Γ.W × Γ.W)) : Prop where
  colors : ∀ {x y}, P (x, y) → R (Γ.col x) (Γ.col y)
  one : ∀ {x y z w}, P (x, y) → P (z, w) → (x = z ↔ y = w)
  adj : ∀ {x y z w}, P (x, y) → P (z, w) → (Γ.edge x z ↔ Γ.edge y w)

def adv (R : Col n → Col n → Prop) (hR : Γ.Shades R) (σ : Pow (N × (Γ.W × Γ.W))) (k m : N)
    (P : Pow (Γ.W × Γ.W)) : Pow (Γ.W × Γ.W) :=
  ⟨fun p => P p ∨ (Γ.birth p.1 = k ∧ (¬ ∃ z, P (p.1, z)) ∧ Γ.birth p.2 = m ∧
    R (Γ.col p.1) (Γ.col p.2) ∧ Γ.lab p.2 = Γ.ix p.1 ∧
    ∀ q w', Γ.nb p.2 (q, w') ↔
      (∃ i w, q = (RQ n).pr ((RQ n).nu (num 0)) i ∧ Γ.nb p.1 (i, w) ∧ P (w, w')) ∨
      ∃ i w u, q = (RQ n).pr ((RQ n).nu (num 1)) ((RQ n).nu i) ∧ σ (i, (w, u)) ∧
        Γ.edge p.1 w ∧ P (w, w')), by have := hR.d; df⟩

structure Inv (R : Col n → Col n → Prop) (T : Pow (Γ.W × Γ.W)) (m : N) (P : Pow (Γ.W × Γ.W)) :
    Prop where
  mt : Γ.Match R P
  seed : ∀ p, T p → P p
  bd : ∀ x y, P (x, y) → LT (Γ.birth x) m ∧ LT (Γ.birth y) m
  cl : ∀ x y k w, P (x, y) → Γ.nb x (k, w) → (∃ d, R (Γ.col w) d) →
    (∃ y', P (w, y')) ∨ ∃ z, T (x, z)
  cr : ∀ x y k w, P (x, y) → Γ.nb y (k, w) → (∃ d, R d (Γ.col w)) →
    (∃ x', P (x', w)) ∨ ∃ z, T (z, y)

def Cov (R : Col n → Col n → Prop) (k : N) (P : Pow (Γ.W × Γ.W)) : Prop :=
  ∀ x, LT (Γ.birth x) k → (∃ d, R (Γ.col x) d) → ∃ y, P (x, y)

variable {Γ}
theorem Match.flip {R : Col n → Col n → Prop} {P} (h : Γ.Match R P) :
    Γ.Match (fun a b => R b a) (Γ.tr P) :=
  ⟨fun a => h.colors a, fun a b => (h.one a b).symm, fun a b => (h.adj a b).symm⟩
theorem Inv.flip {R : Col n → Col n → Prop} {T m P} (h : Γ.Inv R T m P) :
    Γ.Inv (fun a b => R b a) (Γ.tr T) m (Γ.tr P) :=
  ⟨h.mt.flip, fun p => h.seed (p.2, p.1), fun x y a => (h.bd y x a).symm,
    fun x y k w a => h.cr y x k w a, fun x y k w a => h.cl y x k w a⟩

theorem adv_inv {R : Col n → Col n → Prop} (hR : Γ.Shades R) {T : Pow (Γ.W × Γ.W)}
    {σ : Pow (N × (Γ.W × Γ.W))} (hσ : Numbers T σ) {k m : N} {P : Pow (Γ.W × Γ.W)}
    (I : Γ.Inv R T m P) (le : LE k m) (cv : Γ.Cov R k P) :
    Γ.Inv R T (S m) (Γ.adv R hR σ k m P) ∧ Γ.Cov R (S k) (Γ.adv R hR σ k m P) ∧
      ∀ p, P p → Γ.adv R hR σ k m P p := by
  have inc : ∀ p, P p → Γ.adv R hR σ k m P p := fun p h => .inl h
  -- matched neighbours of a new vertex are visible in its list or in the seed
  have see : ∀ x w w', Γ.birth x = k → (¬ ∃ z, P (x, z)) → R (Γ.col x) (Γ.col x) ∨ True →
      (∃ d, R (Γ.col x) d) → P (w, w') → Γ.edge x w → (∃ i, Γ.nb x (i, w)) ∨ ∃ i u, σ (i, (w, u)) := by
    intro x w w' _ un _ sel hw e
    refine e.imp id fun ⟨i, h⟩ => ?_
    rcases I.cl w w' i x hw h sel with h | ⟨z, h⟩
    · exact absurd h un
    · obtain ⟨i, h⟩ := (hσ.2.1 _).mp h; exact ⟨i, z, h⟩
  have key : ∀ x y w w', Γ.adv R hR σ k m P (x, y) → ¬ P (x, y) → P (w, w') →
      (Γ.edge x w ↔ Γ.edge y w') := by
    rintro x y w w' (h | ⟨b, un, b', hc, _, hn⟩) no hw
    · exact absurd h no
    have ly : LT (Γ.birth w') (Γ.birth y) := b' ▸ (I.bd _ _ hw).2
    constructor
    · intro e
      rcases see x w w' b un (.inr trivial) ⟨_, hc⟩ hw e with ⟨i, h⟩ | ⟨i, u, h⟩
      · exact .inl ⟨_, (hn _ _).mpr (.inl ⟨i, w, rfl, h, hw⟩)⟩
      · exact .inl ⟨_, (hn _ _).mpr (.inr ⟨i, w, u, rfl, h, e, hw⟩)⟩
    · intro e
      obtain ⟨q, h⟩ := Γ.edge_earlier e ly.le
      rcases (hn _ _).mp h with ⟨i, z, _, h, hz⟩ | ⟨i, z, u, _, _, h, hz⟩
      · obtain rfl := (I.mt.one hz hw).mpr rfl; exact .inl ⟨i, h⟩
      · obtain rfl := (I.mt.one hz hw).mpr rfl; exact h
  have mt : Γ.Match R (Γ.adv R hR σ k m P) := by
    refine ⟨?_, ?_, ?_⟩
    · rintro x y (h | h)
      · exact I.mt.colors h
      · exact h.2.2.2.1
    · rintro x y z w (h | h) (l | l)
      · exact I.mt.one h l
      · refine iff_of_false (fun e => l.2.1 ⟨y, e ▸ h⟩) fun e => ?_
        have a := (I.bd _ _ h).2; have b : Γ.birth w = m := l.2.2.1
        rw [e, b] at a; exact LT.irrefl m a
      · refine iff_of_false (fun e => h.2.1 ⟨w, e ▸ l⟩) fun e => ?_
        have a := (I.bd _ _ l).2; have b : Γ.birth y = m := h.2.2.1
        rw [← e, b] at a; exact LT.irrefl m a
      · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h
        obtain ⟨b1, b2, b3, b4, b5, b6⟩ := l
        constructor
        · rintro rfl
          refine Γ.ext _ _ (a3.trans b3.symm) (hR.uniq a4 b4) (a5.trans b5.symm) (Pow.ext ?_)
          exact fun ⟨q, w'⟩ => (a6 q w').trans (b6 q w').symm
        · rintro rfl; exact Γ.ix_inj (a5.symm.trans b5)
    · intro x y z w h l
      by_cases hp : P (x, y)
      · by_cases lp : P (z, w)
        · exact I.mt.adj hp lp
        · have := key z w x y l lp hp
          exact ⟨fun e => (this.mp e.symm).symm, fun e => (this.mpr e.symm).symm⟩
      · by_cases lp : P (z, w)
        · exact key x y z w h hp lp
        · have h := h.resolve_left hp; have l := l.resolve_left lp
          exact iff_of_false (Γ.edge_same (h.1.trans l.1.symm))
            (Γ.edge_same (h.2.2.1.trans l.2.2.1.symm))
  refine ⟨⟨mt, fun p h => inc p (I.seed p h), ?_, ?_, ?_⟩, ?_, inc⟩
  · rintro x y (h | h)
    · exact ⟨(I.bd _ _ h).1.succ, (I.bd _ _ h).2.succ⟩
    · exact ⟨h.1 ▸ le.S', h.2.2.1 ▸ .refl _⟩
  · rintro x y i w (h | h) l s
    · exact (I.cl x y i w h l s).imp (fun ⟨z, h⟩ => ⟨z, inc _ h⟩) id
    · obtain ⟨z, hz⟩ := cv w (h.1 ▸ (Γ.nb_ok _ _ _ l).1) s
      exact .inl ⟨z, inc _ hz⟩
  · rintro x y i w (h | h) l s
    · exact (I.cr x y i w h l s).imp (fun ⟨z, h⟩ => ⟨z, inc _ h⟩) id
    · rcases (h.2.2.2.2.2 _ _).mp l with ⟨_, z, _, _, h⟩ | ⟨_, z, _, _, _, _, h⟩ <;>
        exact .inl ⟨z, inc _ h⟩
  · intro x hx ⟨d, hd⟩
    rcases hx.of_S.cases with e | ⟨c, e, l⟩
    · by_cases un : ∃ z, P (x, z)
      · obtain ⟨z, h⟩ := un; exact ⟨z, inc _ h⟩
      let L : Pow (Q n × Γ.W) := ⟨fun p =>
        (∃ i w, p.1 = (RQ n).pr ((RQ n).nu (num 0)) i ∧ Γ.nb x (i, w) ∧ P (w, p.2)) ∨
        ∃ i w u, p.1 = (RQ n).pr ((RQ n).nu (num 1)) ((RQ n).nu i) ∧ σ (i, (w, u)) ∧
          Γ.edge x w ∧ P (w, p.2), by df⟩
      obtain ⟨y, h1, h2, h3, h4⟩ := Γ.node m d (Γ.ix x) L (hR.okr hd) (by
        rintro q a b (⟨i, w, rfl, h, k⟩ | ⟨i, w, u, rfl, h, _, k⟩) (⟨i', w', e, h', k'⟩ | ⟨i', w', u', e, h', _, k'⟩)
        · obtain rfl := ((RQ n).pr_inj e).2
          obtain rfl := Γ.nb_fun _ _ _ _ h h'
          exact (I.mt.one k k').mp rfl
        · exact absurd (num_inj ((RQ n).nu_inj ((RQ n).pr_inj e).1)) (by decide)
        · exact absurd (num_inj ((RQ n).nu_inj ((RQ n).pr_inj e).1)) (by decide)
        · obtain rfl := (RQ n).nu_inj ((RQ n).pr_inj e).2
          obtain rfl := (Prod.mk.inj (hσ.1 _ _ _ h h')).1
          exact (I.mt.one k k').mp rfl) (by
        have main : ∀ w a, Γ.edge x w → P (w, a) → LT (Γ.birth a) m ∧ Fit d (Γ.col a) :=
          fun w a e h => ⟨(I.bd _ _ h).2, (hR.fit hd (I.mt.colors h)).mp (Γ.edge_fit e)⟩
        rintro q a (⟨i, w, rfl, h, k⟩ | ⟨i, w, u, rfl, h, e, k⟩)
        · exact main w a (.inl ⟨i, h⟩) k
        · exact main w a e k)
      exact ⟨y, .inr ⟨e.symm, un, h1, h2 ▸ hd, h3, fun q w' => by rw [h4]⟩⟩
    · obtain ⟨z, h⟩ := cv x (e ▸ l.S') ⟨d, hd⟩
      exact ⟨z, inc _ h⟩
end Graph
end ExactMac.Internal
