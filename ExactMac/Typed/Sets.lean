import ExactMac.Typed.Tactic

/-!
# Finite sets and comparison of sizes

Finiteness is defined inside the model. Sizes of sets at different levels are
compared by injections whose graphs are internal.
-/

namespace ExactMac.Typed
variable [G : Gnd]
section
variable {A B C X : Type} [Int A] [Int B] [Int C] [Int X]

/-! ## Finite sets -/

namespace Pow
def em : Pow A := ⟨fun _ => False, Dp.const _⟩
def ins (x : A) (s : Pow A) : Pow A := ⟨fun a => a = x ∨ s a, by dt⟩
def un (s t : Pow A) : Pow A := ⟨fun a => s a ∨ t a, by dt⟩
def del (s : Pow A) (x : A) : Pow A := ⟨fun a => s a ∧ a ≠ x, by dt⟩
def map (f : A → B) (hf : Df f) (s : Pow A) : Pow B := ⟨fun b => ∃ a, s a ∧ f a = b, by dt [hf]⟩
end Pow

theorem Df.ins {f : X → A} {s : X → Pow A} (hf : Df f) (hs : Df s) :
    Df fun x => Pow.ins (f x) (s x) :=
  Df.comp (g := fun p : A × Pow A => Pow.ins p.1 p.2) (by unfold Pow.ins; dt) (hf.pair hs)
theorem Df.un {f : X → Pow A} {s : X → Pow A} (hf : Df f) (hs : Df s) :
    Df fun x => Pow.un (f x) (s x) :=
  Df.comp (g := fun p : Pow A × Pow A => Pow.un p.1 p.2) (by unfold Pow.un; dt) (hf.pair hs)
theorem Df.del {f : X → A} {s : X → Pow A} (hs : Df s) (hf : Df f) :
    Df fun x => Pow.del (s x) (f x) :=
  Df.comp (g := fun p : Pow A × A => Pow.del p.1 p.2) (by unfold Pow.del; dt) (hs.pair hf)
theorem Df.map {f : A → B} {hf : Df f} {s : X → Pow A} (hs : Df s) :
    Df fun x => Pow.map f hf (s x) :=
  Df.comp (g := fun p : Pow A => Pow.map f hf p) (by unfold Pow.map; dt [hf]) hs
attribute [tfn] Df.ins
attribute [tfn] Df.un
attribute [tfn] Df.del
attribute [tfn] Df.map

/-- Finiteness as understood by the model. -/
def Finite (s : Pow A) : Prop :=
  ∀ F : Pow (Pow A), F .em → (∀ t x, F t → F (.ins x t)) → F s
theorem Dp.finite {s : X → Pow A} (hs : Df s) : Dp fun x => Finite (s x) :=
  Dp.comp (P := Finite) (by unfold Finite; dt) hs
attribute [tfn] Dp.finite

theorem Finite.em : Finite (.em : Pow A) := fun _ h _ => h
theorem Finite.ins {s : Pow A} (h : Finite s) (x : A) : Finite (.ins x s) :=
  fun F a b => b _ _ (h F a b)
theorem Finite.ind {P : Pow A → Prop} (d : Dp P) (h0 : P .em)
    (hs : ∀ t x, Finite t → P t → P (.ins x t)) {s : Pow A} (h : Finite s) : P s :=
  (h ⟨fun s => Finite s ∧ P s, by dt [d]⟩ ⟨.em, h0⟩
    fun t x k => ⟨k.1.ins x, hs t x k.1 k.2⟩).2

theorem Finite.sub {s t : Pow A} (h : Finite s) (k : ∀ a, t a → s a) : Finite t := by
  refine h.ind (P := fun s => ∀ t : Pow A, (∀ a, t a → s a) → Finite t) (by dt) ?_ ?_ t k
  · intro t k; rw [show t = .em from Pow.ext fun a => ⟨k a, False.elim⟩]; exact .em
  · intro s x _ ih t k
    have h1 := ih (t.del x) fun a h => (k a h.1).resolve_left h.2
    by_cases hx : t x
    · rw [show t = .ins x (t.del x) from Pow.ext fun a => ?_]
      · exact h1.ins x
      · by_cases e : a = x
        · subst e; exact iff_of_true hx (.inl rfl)
        · exact ⟨fun h => .inr ⟨h, e⟩, fun h => (h.resolve_left e).1⟩
    · rw [show t = t.del x from Pow.ext fun a => ⟨fun h => ⟨h, fun e => hx (e ▸ h)⟩, fun h => h.1⟩]
      exact h1

theorem Finite.un {s t : Pow A} (h : Finite s) (k : Finite t) : Finite (s.un t) := by
  refine h.ind (P := fun s => Finite (s.un t)) (by dt) ?_ ?_
  · exact k.sub fun a h => h.resolve_left id
  · intro s x _ ih; exact (ih.ins x).sub fun a h => by
      rcases h with (h | h) | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr h)

theorem Finite.map {s : Pow A} (h : Finite s) {f : A → B} (hf : Df f) : Finite (s.map f hf) := by
  refine h.ind (P := fun s => Finite (s.map f hf)) (by dt) ?_ ?_
  · exact Finite.em.sub fun b ⟨a, h, _⟩ => h
  · rintro s x _ ih; exact (ih.ins (f x)).sub fun b ⟨a, h, e⟩ => by
      rcases h with rfl | h
      · exact .inl e.symm
      · exact .inr ⟨a, h, e⟩

theorem Finite.one (a : A) : Finite (.ins a .em : Pow A) := Finite.em.ins a


/-! ## Injections -/

/-- r is the graph of an injection of a into b. -/
def Emb (a : Pow A) (b : Pow B) (r : Pow (A × B)) : Prop :=
  (∀ x y, r (x, y) → a x ∧ b y) ∧ (∀ x, a x → ∃ y, r (x, y)) ∧
    (∀ x y z, r (x, y) → r (x, z) → y = z) ∧ ∀ x y z, r (x, z) → r (y, z) → x = y
def Le (a : Pow A) (b : Pow B) : Prop := ∃ r, Emb a b r
/-- An injection that omits a member of b. -/
def Lt (a : Pow A) (b : Pow B) : Prop := ∃ r, Emb a b r ∧ ∃ z, b z ∧ ∀ x, ¬ r (x, z)
def Eqv (a : Pow A) (b : Pow B) : Prop := ∃ r, Emb a b r ∧ ∀ z, b z → ∃ x, r (x, z)

section
variable {f : X → Pow A} {g : X → Pow B} (hf : Df f) (hg : Df g)
include hf hg
theorem Dp.sle : Dp fun x => Le (f x) (g x) :=
  Dp.comp (P := fun p : Pow A × Pow B => Le p.1 p.2) (by unfold Le Emb; dt) (hf.pair hg)
theorem Dp.slt : Dp fun x => Lt (f x) (g x) :=
  Dp.comp (P := fun p : Pow A × Pow B => Lt p.1 p.2) (by unfold Lt Emb; dt) (hf.pair hg)
theorem Dp.eqv : Dp fun x => Eqv (f x) (g x) :=
  Dp.comp (P := fun p : Pow A × Pow B => Eqv p.1 p.2) (by unfold Eqv Emb; dt) (hf.pair hg)
end
attribute [tfn] Dp.sle
attribute [tfn] Dp.slt
attribute [tfn] Dp.eqv

def Pow.comp (r : Pow (A × B)) (s : Pow (B × C)) : Pow (A × C) :=
  ⟨fun p => ∃ y, r (p.1, y) ∧ s (y, p.2), by dt⟩
def Pow.inv (r : Pow (A × B)) : Pow (B × A) := ⟨fun p => r (p.2, p.1), by dt⟩
/-- The graph of a function on a set. -/
def Pow.graph (a : Pow A) (f : A → B) (hf : Df f) : Pow (A × B) :=
  ⟨fun p => a p.1 ∧ f p.1 = p.2, by dt [hf]⟩

variable {a : Pow A} {b : Pow B} {c : Pow C}
theorem Emb.comp {r s} (h : Emb a b r) (k : Emb b c s) : Emb a c (r.comp s) := by
  obtain ⟨h1, h2, h3, h4⟩ := h; obtain ⟨k1, k2, k3, k4⟩ := k
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro x z ⟨y, p, q⟩; exact ⟨(h1 _ _ p).1, (k1 _ _ q).2⟩
  · intro x hx
    obtain ⟨y, p⟩ := h2 x hx; obtain ⟨z, q⟩ := k2 y (h1 _ _ p).2
    exact ⟨z, y, p, q⟩
  · rintro x y z ⟨u, p, q⟩ ⟨v, p', q'⟩
    obtain rfl := h3 _ _ _ p p'; exact k3 _ _ _ q q'
  · rintro x y z ⟨u, p, q⟩ ⟨v, p', q'⟩
    obtain rfl := k4 _ _ _ q q'; exact h4 _ _ _ p p'
theorem Emb.graph {f : A → B} (hf : Df f) (i : ∀ x y, a x → a y → f x = f y → x = y)
    (m : ∀ x, a x → b (f x)) : Emb a b (.graph a f hf) := by
  refine ⟨?_, fun x h => ⟨f x, h, rfl⟩, ?_, ?_⟩
  · rintro x y ⟨h, e⟩; exact ⟨h, by have e : f x = y := e; exact e ▸ m x h⟩
  · rintro x y z ⟨_, e⟩ ⟨_, e'⟩; exact e.symm.trans e'
  · rintro x y z ⟨h, e⟩ ⟨h', e'⟩; exact i x y h h' (e.trans e'.symm)
theorem Emb.inv {r} (h : Emb a b r) (o : ∀ z, b z → ∃ x, r (x, z)) : Emb b a r.inv :=
  ⟨fun x y k => (h.1 _ _ k).symm, o, fun x y z k l => h.2.2.2 _ _ _ k l,
    fun x y z k l => h.2.2.1 _ _ _ k l⟩
theorem Le.trans (h : Le a b) (k : Le b c) : Le a c := by
  obtain ⟨_, h⟩ := h; obtain ⟨_, k⟩ := k; exact ⟨_, h.comp k⟩
theorem Lt.trans_le (h : Lt a b) (k : Le b c) : Lt a c := by
  obtain ⟨r, h, z, hz, m⟩ := h; obtain ⟨s, k⟩ := k
  obtain ⟨w, hw⟩ := k.2.1 z hz
  refine ⟨_, h.comp k, w, (k.1 _ _ hw).2, ?_⟩
  rintro x ⟨y, p, q⟩; exact m x (k.2.2.2 _ _ _ q hw ▸ p)
theorem Le.trans_lt (h : Le a b) (k : Lt b c) : Lt a c := by
  obtain ⟨r, h⟩ := h; obtain ⟨s, k, w, hw, m⟩ := k
  exact ⟨_, h.comp k, w, hw, fun x ⟨y, _, q⟩ => m y q⟩
theorem Lt.le (h : Lt a b) : Le a b := h.imp fun _ h => h.1
theorem Eqv.le (h : Eqv a b) : Le a b := h.imp fun _ h => h.1
theorem Eqv.symm (h : Eqv a b) : Eqv b a := by
  obtain ⟨r, h, o⟩ := h; exact ⟨_, h.inv o, fun x hx => h.2.1 x hx⟩
theorem Eqv.trans (h : Eqv a b) (k : Eqv b c) : Eqv a c := by
  obtain ⟨r, h, o⟩ := h; obtain ⟨s, k, o'⟩ := k
  refine ⟨_, h.comp k, fun z hz => ?_⟩
  obtain ⟨y, q⟩ := o' z hz; obtain ⟨x, p⟩ := o y (k.1 _ _ q).1
  exact ⟨x, y, p, q⟩
theorem Eqv.graph {f : A → B} (hf : Df f) (i : ∀ x y, a x → a y → f x = f y → x = y)
    (m : ∀ y, b y ↔ ∃ x, a x ∧ f x = y) : Eqv a b :=
  ⟨_, Emb.graph hf i fun x h => (m _).mpr ⟨x, h, rfl⟩, fun z h => (m z).mp h⟩
theorem Eqv.refl (a : Pow A) : Eqv a a :=
  .graph Df.id' (fun _ _ _ _ h => h) fun y => ⟨fun h => ⟨y, h, rfl⟩, fun ⟨_, h, e⟩ => e ▸ h⟩
theorem Le.of_sub {a b : Pow A} (h : ∀ x, a x → b x) : Le a b :=
  ⟨_, Emb.graph Df.id' (fun _ _ _ _ h => h) h⟩
/-- An injection is onto its range. -/
theorem Le.range (h : Le a b) : ∃ d : Pow B, (∀ x, d x → b x) ∧ Eqv a d := by
  obtain ⟨r, h⟩ := h
  exact ⟨⟨fun y => ∃ x, r (x, y), by dt⟩, fun y ⟨x, k⟩ => (h.1 _ _ k).2,
    r, ⟨fun x y k => ⟨(h.1 _ _ k).1, x, k⟩, h.2⟩, fun _ h => h⟩

theorem Emb.extend {r} (h : Emb a b r) {x : A} {y : B} (hx : ¬ a x) (hy : ∀ x, ¬ r (x, y)) :
    Emb (a.ins x) (b.ins y) (r.ins (x, y)) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro u v (e | k)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e; exact ⟨.inl rfl, .inl rfl⟩
    · exact ⟨.inr (h1 _ _ k).1, .inr (h1 _ _ k).2⟩
  · rintro u (rfl | k)
    · exact ⟨y, .inl rfl⟩
    · exact (h2 u k).imp fun _ => .inr
  · rintro u v w (e | k) (e' | k')
    · exact (Prod.mk.inj e).2.trans (Prod.mk.inj e').2.symm
    · exact absurd (h1 _ _ k').1 ((Prod.mk.inj e).1 ▸ hx)
    · exact absurd (h1 _ _ k).1 ((Prod.mk.inj e').1 ▸ hx)
    · exact h3 _ _ _ k k'
  · rintro u v w (e | k) (e' | k')
    · exact (Prod.mk.inj e).1.trans (Prod.mk.inj e').1.symm
    · exact absurd k' ((Prod.mk.inj e).2 ▸ hy v)
    · exact absurd k ((Prod.mk.inj e').2 ▸ hy u)
    · exact h4 _ _ _ k k'

theorem ins_old {s : Pow A} {x : A} (h : s x) : s.ins x = s :=
  Pow.ext fun a => ⟨fun k => k.elim (fun e => e ▸ h) id, .inr⟩

/-- No finite set receives an injection from a set with one more element. -/
theorem Finite.no_emb {s : Pow A} (h : Finite s) : ∀ x, ¬ s x → ¬ Le (s.ins x) s := by
  refine h.ind (P := fun s => ∀ x, ¬ s x → ¬ Le (s.ins x) s) (by dt) ?_ ?_
  · rintro x _ ⟨r, h⟩
    obtain ⟨y, k⟩ := h.2.1 x (.inl rfl); exact (h.1 _ _ k).2
  · rintro s y _ ih x hx
    by_cases hy : s y
    · rw [ins_old hy] at hx ⊢; exact ih x hx
    rintro ⟨r, h1, h2, h3, h4⟩
    have xy : x ≠ y := fun e => hx (.inl e)
    refine ih x (fun h => hx (.inr h)) ⟨⟨fun p => (s.ins x) p.1 ∧
      ((r p ∧ p.2 ≠ y) ∨ (r (p.1, y) ∧ r (y, p.2))), by dt⟩, ?_, ?_, ?_, ?_⟩
    · rintro u v ⟨hu, ⟨k, n⟩ | ⟨k, l⟩⟩
      · exact ⟨hu, (h1 _ _ k).2.resolve_left n⟩
      · refine ⟨hu, (h1 _ _ l).2.resolve_left fun e => ?_⟩
        have : u = y := h4 _ _ _ k (show r (y, y) from e ▸ l)
        exact hu.elim (fun e => xy (e.symm.trans this)) fun h => hy (this ▸ h)
    · intro u hu
      obtain ⟨v, k⟩ := h2 u (hu.imp id .inr)
      by_cases e : v = y
      · obtain ⟨w, l⟩ := h2 y (.inr (.inl rfl)); exact ⟨w, hu, .inr ⟨e ▸ k, l⟩⟩
      · exact ⟨v, hu, .inl ⟨k, e⟩⟩
    · rintro u v w ⟨hu, ⟨k, n⟩ | ⟨k, l⟩⟩ ⟨_, ⟨k', n'⟩ | ⟨k', l'⟩⟩
      · exact h3 _ _ _ k k'
      · exact absurd (h3 _ _ _ k k') n
      · exact absurd (h3 _ _ _ k' k) n'
      · exact h3 _ _ _ l l'
    · have ne : ∀ u, (s.ins x) u → u ≠ y := fun u hu e =>
        hu.elim (fun e' => xy (e'.symm.trans e)) fun h => hy (e ▸ h)
      rintro u v w ⟨hu, ⟨k, n⟩ | ⟨k, l⟩⟩ ⟨hv, ⟨k', n'⟩ | ⟨k', l'⟩⟩
      · exact h4 _ _ _ k k'
      · exact absurd (h4 _ _ _ k l') (ne u hu)
      · exact absurd (h4 _ _ _ k' l) (ne v hv)
      · exact h4 _ _ _ k k'

theorem Finite.not_lt {s : Pow A} (h : Finite s) : ¬ Lt s s := by
  rintro ⟨r, k, z, hz, m⟩
  refine (h.sub (t := s.del z) fun _ h => h.1).no_emb z (fun h => h.2 rfl) ⟨r, ?_⟩
  rw [show (s.del z).ins z = s from Pow.ext fun a => ⟨fun h => h.elim (fun e => e ▸ hz) fun h => h.1,
    fun h => (Classical.em (a = z)).imp id fun e => ⟨h, e⟩⟩]
  exact ⟨fun x y l => ⟨(k.1 _ _ l).1, (k.1 _ _ l).2, fun e => m x (e ▸ l)⟩, k.2⟩

/-- A finite set can be compared with any other set. -/
theorem Finite.compare {a : Pow A} (h : Finite a) : ∀ b : Pow B, Le a b ∨ Lt b a := by
  refine h.ind (P := fun a => ∀ b : Pow B, Le a b ∨ Lt b a) (by dt) ?_ ?_
  · exact fun b => .inl ⟨.em, fun _ _ h => h.elim, fun _ h => h.elim, fun _ _ _ h => h.elim,
      fun _ _ _ h => h.elim⟩
  · intro s x _ ih b
    by_cases hx : s x
    · rw [ins_old hx]; exact ih b
    have sub : Lt s (s.ins x) := ⟨_, Emb.graph Df.id' (fun _ _ _ _ h => h) (fun _ => .inr),
      x, .inl rfl, fun y ⟨h, e⟩ => hx ((show y = x from e) ▸ h)⟩
    rcases ih b with ⟨r, h⟩ | h
    · by_cases o : ∀ z, b z → ∃ x, r (x, z)
      · exact .inr (Le.trans_lt ⟨_, h.inv o⟩ sub)
      · push Not at o
        obtain ⟨z, hz, m⟩ := o
        have := h.extend hx m
        rw [ins_old hz] at this; exact .inl ⟨_, this⟩
    · exact .inr (h.trans_le sub.le)

/-! ## Power sets -/

def pw (a : Pow A) : Pow (Pow A) := ⟨fun s => ∀ x, s x → a x, by dt⟩
theorem Df.pw {f : X → Pow A} (hf : Df f) : Df fun x => pw (f x) :=
  Df.comp (g := fun a : Pow A => Typed.pw a) (by unfold Typed.pw; dt) hf
attribute [tfn] Df.pw

def img (r : Pow (A × B)) (s : Pow A) : Pow B := ⟨fun y => ∃ x, s x ∧ r (x, y), by dt⟩
theorem Df.img {r : Pow (A × B)} : Df (img r) := by unfold Typed.img; dt

theorem Emb.img_inj {r} (h : Emb a b r) {s t : Pow A} (hs : ∀ x, s x → a x) (ht : ∀ x, t x → a x)
    (e : img r s = img r t) : s = t := by
  have key : ∀ {s t : Pow A}, (∀ x, s x → a x) → img r s = img r t → ∀ x, s x → t x := by
    intro s t hs e x hx
    obtain ⟨y, k⟩ := h.2.1 x (hs x hx)
    have : (img r t) y := e ▸ (⟨x, hx, k⟩ : (img r s) y)
    obtain ⟨z, hz, l⟩ := this
    exact h.2.2.2 _ _ _ k l ▸ hz
  exact Pow.ext fun x => ⟨key hs e x, key ht e.symm x⟩
theorem Eqv.pw (h : Eqv a b) : Eqv (pw a) (pw b) := by
  obtain ⟨r, h, o⟩ := h
  refine .graph (f := img r) Df.img (fun s t hs ht e => h.img_inj hs ht e) fun t => ?_
  constructor
  · intro ht
    refine ⟨⟨fun x => ∃ y, t y ∧ r (x, y), by dt⟩, fun x ⟨y, _, k⟩ => (h.1 _ _ k).1,
      Pow.ext fun y => ⟨?_, fun hy => ?_⟩⟩
    · rintro ⟨x, ⟨y', hy, k⟩, l⟩; exact h.2.2.1 _ _ _ k l ▸ hy
    · obtain ⟨x, k⟩ := o y (ht y hy); exact ⟨x, ⟨y, hy, k⟩, k⟩
  · rintro ⟨s, _, rfl⟩ y ⟨x, _, k⟩; exact (h.1 _ _ k).2
theorem Lt.pw (h : Lt a b) : Lt (pw a) (pw b) := by
  obtain ⟨r, h, z, hz, m⟩ := h
  refine ⟨_, Emb.graph (f := img r) Df.img (fun s t hs ht e => h.img_inj hs ht e)
    (fun s _ y ⟨x, _, k⟩ => (h.1 _ _ k).2), .ins z .em, fun x e => ?_, ?_⟩
  · exact (show x = z from e.resolve_right id) ▸ hz
  · rintro s ⟨_, e⟩
    have : (Pow.ins z .em : Pow B) z := .inl rfl
    rw [← show img r s = Pow.ins z .em from e] at this
    obtain ⟨x, _, k⟩ := this; exact m x k

/-- The singleton map, one level up. -/
def sg (x : A) : Pow A := .ins x .em
theorem Df.sg {f : X → A} (hf : Df f) : Df fun x => sg (f x) := by unfold Typed.sg; dt
attribute [tfn] Df.sg
theorem sg_inj {x y : A} (h : sg x = sg y) : x = y := by
  have : (sg y) x := h ▸ (.inl rfl : (sg x) x); exact this.resolve_right id
theorem cantor (a : Pow A) : Lt a (pw a) :=
  ⟨_, Emb.graph (f := sg) (Df.sg Df.id') (fun _ _ _ _ => sg_inj) fun x h y e =>
      (show y = x from e.resolve_right id) ▸ h, .em, fun _ h => h.elim, fun x ⟨_, e⟩ => by
    have : (sg x) x := .inl rfl
    rw [show sg x = .em from e] at this; exact this⟩
noncomputable def usc (a : Pow A) : Pow (Pow A) := a.map sg (Df.sg Df.id')
theorem Df.usc {f : X → Pow A} (hf : Df f) : Df fun x => usc (f x) := by unfold Typed.usc; dt
attribute [tfn] Df.usc
theorem eqv_usc (a : Pow A) : Eqv a (usc a) :=
  .graph (f := sg) (Df.sg Df.id') (fun _ _ _ _ => sg_inj) fun _ => Iff.rfl

theorem Finite.pw {a : Pow A} (h : Finite a) : Finite (pw a) := by
  refine h.ind (P := fun a => Finite (Typed.pw a)) (by dt) ?_ ?_
  · exact (Finite.one (.em : Pow A)).sub fun s h => .inl (Pow.ext fun x => ⟨h x, False.elim⟩)
  · intro s x _ ih
    refine (ih.un (ih.map (f := fun t => t.ins x) (by dt))).sub fun t h => ?_
    by_cases hx : t x
    · refine .inr ⟨t.del x, fun y k => (h y k.1).resolve_left k.2, Pow.ext fun y => ⟨?_, fun k => ?_⟩⟩
      · rintro (rfl | k)
        · exact hx
        · exact k.1
      · exact (Classical.em (y = x)).imp id fun e => ⟨k, e⟩
    · exact .inl fun y k => (h y k).resolve_left fun e => hx (e ▸ k)
end
end ExactMac.Typed
