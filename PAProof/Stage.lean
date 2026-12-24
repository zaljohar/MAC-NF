import PAProof.Game

/-!
# A closed system with r moves gives the laws for positions

`Pres` presents a relational structure by the points, subsets and relations of a
closed system, and by the positions of the comparison.
-/

namespace ExactMac.Internal.Game
open Uniform ExactMac.GraphLimit
variable [G : Gnd] {I Y X : Type} [Int I] [Int Y] [Int X]

/-- Each number belongs to at most one object. -/
def Fn (c : Cf I Y) : Prop := (∀ a x x', c.2.1 (a, x) → c.2.1 (a, x') → x = x') ∧
  ∀ a s s', c.2.2 (a, s) → c.2.2 (a, s') → s = s'
/-- The number a is unused. -/
def Un (c : Cf I Y) (a : N) : Prop := (∀ x, ¬ c.2.1 (a, x)) ∧ ∀ s, ¬ c.2.2 (a, s)
theorem Fn.t2 {c : Cf I Y} (h : Fn c) {a b x y} (k : c.2.1 (a, x)) (l : c.2.1 (b, y)) : T2 c a b ↔ x = y :=
  ⟨fun ⟨w, h1, h2⟩ => (h.1 _ _ _ k h1).trans (h.1 _ _ _ h2 l), fun e => ⟨x, k, e ▸ l⟩⟩
theorem Fn.t3 {c : Cf I Y} (h : Fn c) {l s a b x y} (j : c.2.2 (l, s)) (k : c.2.1 (a, x)) (k' : c.2.1 (b, y)) :
    T3 c l a b ↔ s (x, y) := by
  constructor
  · rintro ⟨s', x', y', h0, h1, h2, h3⟩
    rwa [h.2 _ _ _ j h0, h.1 _ _ _ k h1, h.1 _ _ _ k' h2]
  · exact fun e => ⟨s, x, y, j, k, k', e⟩
theorem Fn.pt {c : Cf I Y} (h : Fn c) {a} (u : Un c a) (x : Y) : Fn (pt a x c) := by
  refine ⟨fun b y y' k k' => ?_, h.2⟩
  rcases k with k | k <;> rcases k' with k' | k'
  · obtain ⟨_, rfl⟩ := Prod.mk.inj k; obtain ⟨_, rfl⟩ := Prod.mk.inj k'; rfl
  · obtain ⟨rfl, _⟩ := Prod.mk.inj k; exact (u.1 _ k').elim
  · obtain ⟨rfl, _⟩ := Prod.mk.inj k'; exact (u.1 _ k).elim
  · exact h.1 _ _ _ k k'
theorem Fn.rl {c : Cf I Y} (h : Fn c) {a} (u : Un c a) (x : Pow (Y × Y)) : Fn (rl a x c) := by
  refine ⟨h.1, fun b y y' k k' => ?_⟩
  rcases k with k | k <;> rcases k' with k' | k'
  · obtain ⟨_, rfl⟩ := Prod.mk.inj k; obtain ⟨_, rfl⟩ := Prod.mk.inj k'; rfl
  · obtain ⟨rfl, _⟩ := Prod.mk.inj k; exact (u.2 _ k').elim
  · obtain ⟨rfl, _⟩ := Prod.mk.inj k'; exact (u.2 _ k).elim
  · exact h.2 _ _ _ k k'
theorem Un.pt {c : Cf I Y} {a b : N} (h : Un c a) (e : a ≠ b) (y : Y) : Un (pt b y c) a :=
  ⟨fun x k => k.elim (fun k => e (Prod.mk.inj k).1) (h.1 x), h.2⟩
theorem Un.rl {c : Cf I Y} {a b : N} (h : Un c a) (e : a ≠ b) (y : Pow (Y × Y)) : Un (rl b y c) a :=
  ⟨h.1, fun x k => k.elim (fun k => e (Prod.mk.inj k).1) (h.2 x)⟩

/-- J is an isomorphism from A to B. -/
structure Is {Y Z : Type} [Int Y] [Int Z] (J : Pow (Y × Z)) (A : IFr Y) (B : IFr Z) : Prop where
  on : ∀ x y, J (x, y) → A.pts x ∧ B.pts y
  tot : ∀ x, A.pts x → ∃ y, J (x, y)
  onto : ∀ y, B.pts y → ∃ x, J (x, y)
  eq : ∀ x y x' y', J (x, y) → J (x', y') → (x = x' ↔ y = y')
  go : ∀ r, A.rel r → ∃ s, B.rel s ∧ ∀ x y x' y', J (x, y) → J (x', y') → (r (x, x') ↔ s (y, y'))
  come : ∀ s, B.rel s → ∃ r, A.rel r ∧ ∀ x y x' y', J (x, y) → J (x', y') → (r (x, x') ↔ s (y, y'))
theorem is_of {Y Z : Type} [Int Y] [Int Z] {A : IFr Y} {B : IFr Z} (h : Iso A B) : ∃ J, Is J A B := by
  obtain ⟨J, h1, h2, h3, h4, h5, h6⟩ := h; exact ⟨J, h1, h2, h3, h4, h5, h6⟩

variable (P : Pow (I × Y)) (R : Pow (I × Pow (Y × Y))) (z : Pow (N × Cf I Y × Cf I Y)) (p p' : I)
/-- A usable position with l moves left. -/
structure Ps (l : N) (c c' : Cf I Y) : Prop where
  hz : z (l, c, c')
  e : c.1 = p
  e' : c'.1 = p'
  fn : Fn c
  fn' : Fn c'
  lo : ∀ a, LT a l → Un c a ∧ Un c' a

variable (s : ISys X) (J : Pow (X × Y)) (J' : Pow (Pow X × Y))
def MP (c c' : Cf I Y) (x : X) (b : Pow X) : Prop := ∃ a u v, c.2.1 (a, u) ∧ c'.2.1 (a, v) ∧ J (x, u) ∧ J' (b, v)
def MR (c c' : Cf I Y) (r : Pow (X × X)) (q : Pow (Pow X × Pow X)) : Prop :=
  s.R r ∧ s.Q q ∧ ∃ l t t', c.2.2 (l, t) ∧ c'.2.2 (l, t') ∧
    (∀ x y x' y', J (x, y) → J (x', y') → (r (x, x') ↔ t (y, y'))) ∧
    ∀ x y x' y', J' (x, y) → J' (x', y') → (q (x, x') ↔ t' (y, y'))

variable {P R z p p' s J J'} {n : N} (g : Good P R z n) (h1 : Is J s.points (fam P R p)) (h2 : Is J' s.sets (fam P R p'))
section
variable {l : N} (hl : LE l n) {c c' : Cf I Y} (k : Ps z p p' l c c')
include g h1 h2 hl k
theorem Ps.same {x b x' b'} (m : MP J J' c c' x b) (m' : MP J J' c c' x' b') : x = x' ↔ b = b' := by
  obtain ⟨a, u, v, m1, m2, m3, m4⟩ := m
  obtain ⟨a', u', v', n1, n2, n3, n4⟩ := m'
  rw [h1.eq _ _ _ _ m3 n3, h2.eq _ _ _ _ m4 n4, ← k.fn.t2 m1 n1, ← k.fn'.t2 m2 n2]
  exact (g.tab hl k.hz).1 a a'
theorem Ps.test {r q x b x' b'} (o : MR s J J' c c' r q) (m : MP J J' c c' x b) (m' : MP J J' c c' x' b') :
    r (x, x') ↔ q (b, b') := by
  obtain ⟨_, _, d, t, t', o1, o2, o3, o4⟩ := o
  obtain ⟨a, u, v, m1, m2, m3, m4⟩ := m
  obtain ⟨a', u', v', n1, n2, n3, n4⟩ := m'
  rw [o3 _ _ _ _ m3 n3, o4 _ _ _ _ m4 n4, ← k.fn.t3 o1 m1 n1, ← k.fn'.t3 o2 m2 n2]
  exact (g.tab hl k.hz).2 d a a'

variable {j : N} (hj : LT j l)
include hj
omit h1 h2 g hl in
theorem Ps.addP {u v} (hz : z (j, pt j u c, pt j v c')) : Ps z p p' j (pt j u c) (pt j v c') :=
  ⟨hz, k.e, k.e', k.fn.pt (k.lo j hj).1 u, k.fn'.pt (k.lo j hj).2 v, fun a ha =>
    have ne : a ≠ j := fun e => LT.irrefl j (e ▸ ha)
    have hk := k.lo a (ha.trans hj.le)
    ⟨hk.1.pt ne u, hk.2.pt ne v⟩⟩
omit h1 h2 g hl in
theorem Ps.addR {u v} (hz : z (j, rl j u c, rl j v c')) : Ps z p p' j (rl j u c) (rl j v c') :=
  ⟨hz, k.e, k.e', k.fn.rl (k.lo j hj).1 u, k.fn'.rl (k.lo j hj).2 v, fun a ha =>
    have ne : a ≠ j := fun e => LT.irrefl j (e ▸ ha)
    have hk := k.lo a (ha.trans hj.le)
    ⟨hk.1.rl ne u, hk.2.rl ne v⟩⟩
/-- All matches of c, c' are matches of d, d'. -/
def Keep (s : ISys X) (J : Pow (X × Y)) (J' : Pow (Pow X × Y)) (c c' d d' : Cf I Y) : Prop :=
  (∀ x b, MP J J' c c' x b → MP J J' d d' x b) ∧ ∀ r q, MR s J J' c c' r q → MR s J J' d d' r q
omit [Int I] [Int Y] [Int X] g h1 h2 hl k hj in
theorem keepP {I Y X : Type} [Int I] [Int Y] [Int X] {s : ISys X} {J : Pow (X × Y)} {J' : Pow (Pow X × Y)} {j : N} {c c' : Cf I Y} (u v) :
    Keep s J J' c c' (pt j u c) (pt j v c') :=
  ⟨fun _ _ ⟨a, u, v, m1, m2, m⟩ => ⟨a, u, v, .inr m1, .inr m2, m⟩, fun _ _ h => h⟩
omit [Int I] [Int Y] [Int X] g h1 h2 hl k hj in
theorem keepR {I Y X : Type} [Int I] [Int Y] [Int X] {s : ISys X} {J : Pow (X × Y)} {J' : Pow (Pow X × Y)} {j : N} {c c' : Cf I Y} (u v) :
    Keep s J J' c c' (rl j u c) (rl j v c') :=
  ⟨fun _ _ h => h, fun _ _ ⟨o, o', a, u, v, m1, m2, m⟩ => ⟨o, o', a, u, v, .inr m1, .inr m2, m⟩⟩

theorem Ps.forthP (x : X) : ∃ d d' b, s.B b ∧ Ps z p p' j d d' ∧ MP J J' d d' x b ∧ Keep s J J' c c' d d' := by
  obtain ⟨u, hu⟩ := h1.tot x trivial
  obtain ⟨v, hv, w⟩ := (g.mv hl hj k.hz).1 u (by rw [k.e]; exact (h1.on _ _ hu).2)
  rw [k.e'] at hv
  obtain ⟨b, hb⟩ := h2.onto v hv
  exact ⟨_, _, b, (h2.on _ _ hb).1, k.addP hj w, ⟨j, u, v, .inl rfl, .inl rfl, hu, hb⟩, keepP u v⟩
theorem Ps.backP (b : Pow X) (hb : s.B b) : ∃ d d' x, Ps z p p' j d d' ∧ MP J J' d d' x b ∧ Keep s J J' c c' d d' := by
  obtain ⟨v, hv⟩ := h2.tot b hb
  obtain ⟨u, hu, w⟩ := (g.mv hl hj k.hz).2.1 v (by rw [k.e']; exact (h2.on _ _ hv).2)
  rw [k.e] at hu
  obtain ⟨x, hx⟩ := h1.onto u hu
  exact ⟨_, _, x, k.addP hj w, ⟨j, u, v, .inl rfl, .inl rfl, hx, hv⟩, keepP u v⟩
theorem Ps.forthR (r) (hr : s.R r) : ∃ d d' q, s.Q q ∧ Ps z p p' j d d' ∧ MR s J J' d d' r q ∧ Keep s J J' c c' d d' := by
  obtain ⟨u, hu, eu⟩ := h1.go r hr
  obtain ⟨v, hv, w⟩ := (g.mv hl hj k.hz).2.2.1 u (by rw [k.e]; exact hu)
  rw [k.e'] at hv
  obtain ⟨q, hq, ev⟩ := h2.come v hv
  exact ⟨_, _, q, hq, k.addR hj w, ⟨hr, hq, j, u, v, .inl rfl, .inl rfl, eu, ev⟩, keepR u v⟩
theorem Ps.backR (q) (hq : s.Q q) : ∃ d d' r, s.R r ∧ Ps z p p' j d d' ∧ MR s J J' d d' r q ∧ Keep s J J' c c' d d' := by
  obtain ⟨v, hv, ev⟩ := h2.go q hq
  obtain ⟨u, hu, w⟩ := (g.mv hl hj k.hz).2.2.2 v (by rw [k.e']; exact hv)
  rw [k.e] at hu
  obtain ⟨r, hr, eu⟩ := h1.come u hu
  exact ⟨_, _, r, hr, k.addR hj w, ⟨hr, hq, j, u, v, .inl rfl, .inl rfl, eu, ev⟩, keepR u v⟩
end

/-- A presentation of the relational structure H by the closed system s. -/
structure Pres {U : Type} (H : Rels U) (s : ISys X) (ip : X → U) (is : Pow X → U) (ir : Pow (X × X) → U)
    (iq : Pow (Pow X × Pow X) → U) : Prop where
  s0 : ∀ u, H.S 0 u ↔ ∃ x, u = ip x
  s1 : ∀ u, H.S 1 u ↔ ∃ b, s.B b ∧ u = is b
  s2 : ∀ u, H.S 2 u ↔ ∃ r, s.R r ∧ u = ir r
  s3 : ∀ u, H.S 3 u ↔ ∃ q, s.Q q ∧ u = iq q
  i0 : ∀ x y, ip x = ip y → x = y
  i1 : ∀ x y, is x = is y → x = y
  t1 : ∀ b x, H.T (is b) (ip x) (ip x) ↔ b x
  t2 : ∀ r x y, H.T (ir r) (ip x) (ip y) ↔ r (x, y)
  t3 : ∀ q b c, H.T (iq q) (is b) (is c) ↔ q (b, c)
  apart : ∀ x, ¬ (H.S 0 x ∧ H.S 2 x) ∧ ¬ (H.S 1 x ∧ H.S 3 x)
section
variable {U : Type} {H : Rels U} {s : ISys X} {ip : X → U} {is : Pow X → U} {ir : Pow (X × X) → U}
  {iq : Pow (Pow X × Pow X) → U} (h : Pres H s ip is ir iq)
include h
theorem Pres.two (b x y) : H.Pr (is b) (ip x) (ip y) ↔ Two b x y := by
  constructor
  · intro k t
    have := k (ip t) ((h.s0 _).mpr ⟨t, rfl⟩)
    rw [h.t1] at this
    exact this.trans (or_congr ⟨h.i0 _ _, congrArg _⟩ ⟨h.i0 _ _, congrArg _⟩)
  · intro k t ht
    obtain ⟨t, rfl⟩ := (h.s0 _).mp ht
    rw [h.t1]
    exact (k t).trans (or_congr ⟨congrArg _, h.i0 _ _⟩ ⟨congrArg _, h.i0 _ _⟩)
theorem Pres.core (st : ∃ p, H.G 0 p) : H.Core where
  ext := by
    intro a ha0 b hb0 e
    obtain ⟨a, _, rfl⟩ := (h.s1 _).mp ha0; obtain ⟨b, _, rfl⟩ := (h.s1 _).mp hb0
    refine congrArg _ (Pow.ext fun x => ?_)
    have := e (ip x) ((h.s0 _).mpr ⟨x, rfl⟩); rwa [h.t1, h.t1] at this
  stroke := by
    intro a ha0 b hb0
    obtain ⟨a, ha, rfl⟩ := (h.s1 _).mp ha0; obtain ⟨b, hb, rfl⟩ := (h.s1 _).mp hb0
    obtain ⟨c, hc, k⟩ := s.stroke a ha b hb
    refine ⟨is c, (h.s1 _).mpr ⟨c, hc, rfl⟩, fun x hx => ?_⟩
    obtain ⟨x, rfl⟩ := (h.s0 _).mp hx; rw [h.t1, h.t1, h.t1]; exact k x
  single := by
    intro a ha0
    obtain ⟨a, rfl⟩ := (h.s0 _).mp ha0
    obtain ⟨c, hc, k⟩ := s.single a
    refine ⟨is c, (h.s1 _).mpr ⟨c, hc, rfl⟩, fun x hx => ?_⟩
    obtain ⟨x, rfl⟩ := (h.s0 _).mp hx; rw [h.t1, k]; exact ⟨congrArg _, h.i0 _ _⟩
  loops := by
    intro r hr0
    obtain ⟨r, hr, rfl⟩ := (h.s2 _).mp hr0
    obtain ⟨c, hc, k⟩ := s.loops r hr
    refine ⟨is c, (h.s1 _).mpr ⟨c, hc, rfl⟩, fun x hx => ?_⟩
    obtain ⟨x, rfl⟩ := (h.s0 _).mp hx; rw [h.t1, h.t2]; exact k x
  diagonal := by
    intro c hc0
    obtain ⟨c, hc, rfl⟩ := (h.s1 _).mp hc0
    obtain ⟨r, hr, k⟩ := s.diagonal c hc
    refine ⟨ir r, (h.s2 _).mpr ⟨r, hr, rfl⟩, fun x hx => ?_⟩
    obtain ⟨x, rfl⟩ := (h.s0 _).mp hx; rw [h.t1, h.t2]; exact k x
  union := by
    intro q hq0
    obtain ⟨q, hq, rfl⟩ := (h.s3 _).mp hq0
    obtain ⟨b, hb, k⟩ := s.union q hq
    refine ⟨is b, (h.s1 _).mpr ⟨b, hb, rfl⟩, fun x hx => ?_⟩
    obtain ⟨x, rfl⟩ := (h.s0 _).mp hx; rw [h.t1, k]
    constructor
    · rintro ⟨c, k1, k2⟩
      exact ⟨is c, (h.s1 _).mpr ⟨c, (s.on q hq _ _ k1).1, rfl⟩, (h.t3 _ _ _).mpr k1, (h.t1 _ _).mpr k2⟩
    · rintro ⟨c, hc0, k1, k2⟩
      obtain ⟨c, _, rfl⟩ := (h.s1 _).mp hc0
      exact ⟨c, (h.t3 _ _ _).mp k1, (h.t1 _ _).mp k2⟩
  comp := by
    intro q hq0 q' hq'0
    obtain ⟨q, hq, rfl⟩ := (h.s3 _).mp hq0; obtain ⟨q', hq', rfl⟩ := (h.s3 _).mp hq'0
    obtain ⟨w, hw, k⟩ := s.comp q hq q' hq'
    refine ⟨iq w, (h.s3 _).mpr ⟨w, hw, rfl⟩, fun c hc0 => ?_⟩
    obtain ⟨c, hc, rfl⟩ := (h.s1 _).mp hc0
    rw [h.t3, k c hc]
    constructor
    · rintro ⟨x, y, z, d, e, k1, k2, k3, k4, k5⟩
      exact ⟨ip x, (h.s0 _).mpr ⟨_, rfl⟩, ip y, (h.s0 _).mpr ⟨_, rfl⟩, ip z, (h.s0 _).mpr ⟨_, rfl⟩,
        is d, (h.s1 _).mpr ⟨d, (s.on q hq _ _ k4).1, rfl⟩, is e, (h.s1 _).mpr ⟨e, (s.on q' hq' _ _ k5).1, rfl⟩,
        (h.two _ _ _).mpr k1, (h.two _ _ _).mpr k2, (h.two _ _ _).mpr k3, (h.t3 _ _ _).mpr k4, (h.t3 _ _ _).mpr k5⟩
    · rintro ⟨x, hx, y, hy, z, hz, d, hd0, e, he0, k1, k2, k3, k4, k5⟩
      obtain ⟨x, rfl⟩ := (h.s0 _).mp hx; obtain ⟨y, rfl⟩ := (h.s0 _).mp hy; obtain ⟨z, rfl⟩ := (h.s0 _).mp hz
      obtain ⟨d, _, rfl⟩ := (h.s1 _).mp hd0; obtain ⟨e, _, rfl⟩ := (h.s1 _).mp he0
      exact ⟨x, y, z, d, e, (h.two _ _ _).mp k1, (h.two _ _ _).mp k2, (h.two _ _ _).mp k3, (h.t3 _ _ _).mp k4, (h.t3 _ _ _).mp k5⟩
  overlap := by
    obtain ⟨q, hq, k⟩ := s.overlap
    refine ⟨iq q, (h.s3 _).mpr ⟨q, hq, rfl⟩, fun b hb0 c hc0 => ?_⟩
    obtain ⟨b, hb, rfl⟩ := (h.s1 _).mp hb0; obtain ⟨c, hc, rfl⟩ := (h.s1 _).mp hc0
    rw [h.t3, k b c hb hc]
    constructor
    · rintro ⟨x, k1, k2⟩; exact ⟨ip x, (h.s0 _).mpr ⟨_, rfl⟩, (h.t1 _ _).mpr k1, (h.t1 _ _).mpr k2⟩
    · rintro ⟨x, hx, k1, k2⟩
      obtain ⟨x, rfl⟩ := (h.s0 _).mp hx; exact ⟨x, (h.t1 _ _).mp k1, (h.t1 _ _).mp k2⟩
  hat := by
    intro r hr0
    obtain ⟨r, hr, rfl⟩ := (h.s2 _).mp hr0
    obtain ⟨q, hq, k⟩ := s.hat r hr
    refine ⟨iq q, (h.s3 _).mpr ⟨q, hq, rfl⟩, fun b hb0 => ?_⟩
    obtain ⟨b, hb, rfl⟩ := (h.s1 _).mp hb0
    rw [h.t3, k b hb]
    constructor
    · rintro ⟨x, y, k1, k2⟩
      exact ⟨ip x, (h.s0 _).mpr ⟨_, rfl⟩, ip y, (h.s0 _).mpr ⟨_, rfl⟩, (h.two _ _ _).mpr k1, (h.t2 _ _ _).mpr k2⟩
    · rintro ⟨x, hx, y, hy, k1, k2⟩
      obtain ⟨x, rfl⟩ := (h.s0 _).mp hx; obtain ⟨y, rfl⟩ := (h.s0 _).mp hy
      exact ⟨x, y, (h.two _ _ _).mp k1, (h.t2 _ _ _).mp k2⟩
  start := st
  apart := h.apart
end

section
variable {U : Type} {H : Rels U} {ip : X → U} {is : Pow X → U} {ir : Pow (X × X) → U}
  {iq : Pow (Pow X × Pow X) → U} (h : Pres H s ip is ir iq) (ic : Cf I Y × Cf I Y → U)
include g h1 h2 h
/-- One move. -/
theorem Pres.step {l j : N} (hl : LE l n) (hj : LT j l)
    (g0 : ∀ u, H.G 0 u ↔ ∃ c c', Ps z p p' l c c' ∧ u = ic (c, c'))
    (g1 : ∀ u, H.G 1 u ↔ ∃ c c', Ps z p p' j c c' ∧ u = ic (c, c'))
    (m : ∀ c c' u v, H.M (ic (c, c')) u v ↔ (∃ x b, s.B b ∧ u = ip x ∧ v = is b ∧ MP J J' c c' x b) ∨
      ∃ r q, u = ir r ∧ v = iq q ∧ MR s J J' c c' r q) : H.Step 0 := by
  have m0 : ∀ {c c' u v}, H.M (ic (c, c')) u v → H.S 0 u → ∃ x b, u = ip x ∧ v = is b ∧ MP J J' c c' x b := by
    intro c c' u v k hu
    rcases (m _ _ _ _).mp k with ⟨x, b, _, k⟩ | ⟨r, q, rfl, _, k⟩
    · exact ⟨x, b, k⟩
    · exact ((h.apart _).1 ⟨hu, (h.s2 _).mpr ⟨r, k.1, rfl⟩⟩).elim
  have m2 : ∀ {c c' u v}, H.M (ic (c, c')) u v → H.S 2 u → ∃ r q, u = ir r ∧ v = iq q ∧ MR s J J' c c' r q := by
    intro c c' u v k hu
    rcases (m _ _ _ _).mp k with ⟨x, b, _, rfl, _, k⟩ | k
    · exact ((h.apart _).1 ⟨(h.s0 _).mpr ⟨x, rfl⟩, hu⟩).elim
    · exact k
  have keep : ∀ {c c' d d'}, Keep s J J' c c' d d' → ∀ a b, H.M (ic (c, c')) a b → H.M (ic (d, d')) a b := by
    intro c c' d d' k a b q
    rcases (m _ _ _ _).mp q with ⟨x, b, hb, e1, e2, q⟩ | ⟨r, t, e1, e2, q⟩
    · exact (m _ _ _ _).mpr (.inl ⟨x, b, hb, e1, e2, k.1 _ _ q⟩)
    · exact (m _ _ _ _).mpr (.inr ⟨r, t, e1, e2, k.2 _ _ q⟩)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro w hw x y kk
    obtain ⟨c, c', _, rfl⟩ := (g0 w).mp hw
    rcases (m _ _ _ _).mp kk with ⟨x, b, hb, rfl, rfl, _⟩ | ⟨r, q, rfl, rfl, k⟩
    · exact .inl ⟨(h.s0 _).mpr ⟨_, rfl⟩, (h.s1 _).mpr ⟨_, hb, rfl⟩⟩
    · exact .inr ⟨(h.s2 _).mpr ⟨_, k.1, rfl⟩, (h.s3 _).mpr ⟨_, k.2.1, rfl⟩⟩
  · intro w hw x y kk x' y' kk' hx hx'
    obtain ⟨c, c', q, rfl⟩ := (g0 w).mp hw
    obtain ⟨x, b, rfl, rfl, k⟩ := m0 kk hx
    obtain ⟨x', b', rfl, rfl, k'⟩ := m0 kk' hx'
    have := q.same g h1 h2 hl k k'
    exact ⟨fun e => congrArg _ (this.mp (h.i0 _ _ e)), fun e => congrArg _ (this.mpr (h.i1 _ _ e))⟩
  · intro w hw r t oo x y kk x' y' kk' hr hx hx'
    obtain ⟨c, c', q, rfl⟩ := (g0 w).mp hw
    obtain ⟨r, t, rfl, rfl, o⟩ := m2 oo hr
    obtain ⟨x, b, rfl, rfl, k⟩ := m0 kk hx
    obtain ⟨x', b', rfl, rfl, k'⟩ := m0 kk' hx'
    rw [h.t2, h.t3]; exact q.test g h1 h2 hl o k k'
  · intro w hw u hu
    obtain ⟨c, c', q, rfl⟩ := (g0 w).mp hw
    rcases hu with hu | hu
    · obtain ⟨x, rfl⟩ := (h.s0 _).mp hu
      obtain ⟨d, d', b, hb, k1, k2, k3⟩ := q.forthP g h1 h2 hl hj x
      exact ⟨ic (d, d'), is b, (g1 _).mpr ⟨_, _, k1, rfl⟩, (m _ _ _ _).mpr (.inl ⟨x, b, hb, rfl, rfl, k2⟩), keep k3⟩
    · obtain ⟨r, hr, rfl⟩ := (h.s2 _).mp hu
      obtain ⟨d, d', b, hb, k1, k2, k3⟩ := q.forthR g h1 h2 hl hj r hr
      exact ⟨ic (d, d'), iq b, (g1 _).mpr ⟨_, _, k1, rfl⟩, (m _ _ _ _).mpr (.inr ⟨r, b, rfl, rfl, k2⟩), keep k3⟩
  · intro w hw u hu
    obtain ⟨c, c', q, rfl⟩ := (g0 w).mp hw
    rcases hu with hu | hu
    · obtain ⟨b, hb, rfl⟩ := (h.s1 _).mp hu
      obtain ⟨d, d', x, k1, k2, k3⟩ := q.backP g h1 h2 hl hj b hb
      exact ⟨ic (d, d'), ip x, (g1 _).mpr ⟨_, _, k1, rfl⟩, (m _ _ _ _).mpr (.inl ⟨x, b, hb, rfl, rfl, k2⟩), keep k3⟩
    · obtain ⟨b, hb, rfl⟩ := (h.s3 _).mp hu
      obtain ⟨d, d', r, hr, k1, k2, k3⟩ := q.backR g h1 h2 hl hj b hb
      exact ⟨ic (d, d'), ir r, (g1 _).mpr ⟨_, _, k1, rfl⟩, (m _ _ _ _).mpr (.inr ⟨r, b, rfl, rfl, k2⟩), keep k3⟩
end
end ExactMac.Internal.Game
