import PAProof.Arith

/-!
# Definable predicates and functions on types coded in N

`Dp P`: the predicate P on a coded type is definable with parameters.
`Df f`: the function f has a definable graph.
-/

namespace PAProof
variable [G : Gnd]

theorem D.ex' (i : ℕ) {R : (ℕ → N) → N → Prop} (h : D fun v => R v (v i))
    (e : ∀ v x y, R (Function.update v i x) y ↔ R v y) : D fun v => ∃ x, R v x :=
  (h.ex i).congr fun v => exists_congr fun x => by rw [e, Function.update_self]
theorem D.app {Q : N → Prop} (h : D fun v => Q (v 0)) {t : (ℕ → N) → N} (ht : Tm t) :
    D fun v => Q (t v) := D.subst h (t := fun _ => t) fun _ => ht
theorem Tm.pr' {s t : (ℕ → N) → N} (h : Tm s) (k : Tm t) : Tm fun v => pr (s v) (t v) :=
  (((h.add k).mul (h.add k)).add h).add (.const 1)

class Cd (A : Type) where
  el : A → N
  inj : ∀ {a b}, el a = el b → a = b
  dom : D fun v => ∃ a, el a = v 0

instance : Cd N := ⟨id, id, (D.const True).congr fun v => by simp⟩

section
variable {A B C X : Type} [Cd A] [Cd B] [Cd C] [Cd X]

def Dp (P : A → Prop) : Prop := D fun v => ∃ a, Cd.el a = v 0 ∧ P a
theorem Dp.of {P : A → Prop} (Q : N → Prop) (h : D fun v => Q (v 0)) (e : ∀ a, P a ↔ Q (Cd.el a)) :
    Dp P := (Cd.dom (A := A).and h).congr fun v => by
  constructor
  · rintro ⟨a, h, k⟩; exact ⟨⟨a, h⟩, h ▸ (e a).mp k⟩
  · rintro ⟨⟨a, h⟩, k⟩; exact ⟨a, h, (e a).mpr (h ▸ k)⟩
theorem Dp.raw {P : A → Prop} (h : Dp P) : ∃ Q : N → Prop, (D fun v => Q (v 0)) ∧ ∀ a, P a ↔ Q (Cd.el a) :=
  ⟨fun m => ∃ a, Cd.el a = m ∧ P a, h, fun a => ⟨fun k => ⟨a, rfl, k⟩, fun ⟨_, h, k⟩ => Cd.inj h ▸ k⟩⟩
theorem Dp.congr {P Q : A → Prop} (h : Dp P) (e : ∀ a, Q a ↔ P a) : Dp Q :=
  D.congr h fun _ => exists_congr fun a => and_congr_right fun _ => e a
theorem Dp.on {P : N → Prop} (h : Dp P) : D fun v => P (v 0) := by
  obtain ⟨Q, h, e⟩ := h.raw; exact h.congr fun v => e _

theorem Dp.and {P Q : A → Prop} (h : Dp P) (k : Dp Q) : Dp fun a => P a ∧ Q a := by
  obtain ⟨p, h, e⟩ := h.raw; obtain ⟨q, k, f⟩ := k.raw
  exact .of (fun m => p m ∧ q m) (h.and k) fun a => and_congr (e a) (f a)
theorem Dp.not {P : A → Prop} (h : Dp P) : Dp fun a => ¬ P a := by
  obtain ⟨p, h, e⟩ := h.raw; exact .of (fun m => ¬ p m) h.not fun a => not_congr (e a)
theorem Dp.or {P Q : A → Prop} (h : Dp P) (k : Dp Q) : Dp fun a => P a ∨ Q a :=
  (h.not.and k.not).not.congr fun a => by tauto
theorem Dp.imp {P Q : A → Prop} (h : Dp P) (k : Dp Q) : Dp fun a => P a → Q a :=
  (h.and k.not).not.congr fun a => by tauto
theorem Dp.iff {P Q : A → Prop} (h : Dp P) (k : Dp Q) : Dp fun a => (P a ↔ Q a) :=
  ((h.imp k).and (k.imp h)).congr fun _ => iff_iff_implies_and_implies
theorem Dp.const (p : Prop) : Dp fun _ : A => p := .of (fun _ => p) (D.const p) fun _ => Iff.rfl

theorem pair_dom : D fun v => ∃ p : A × B, pr (Cd.el p.1) (Cd.el p.2) = v 0 := by
  have h : D fun v => ∃ x, ∃ y, (∃ a : A, Cd.el a = x) ∧ (∃ b : B, Cd.el b = y) ∧ pr x y = v 0 := by
    refine D.ex' 1 (R := fun v x => ∃ y, (∃ a : A, Cd.el a = x) ∧ (∃ b : B, Cd.el b = y) ∧ pr x y = v 0) ?_
      (by intros; simp)
    refine D.ex' 2 (R := fun v y => (∃ a : A, Cd.el a = v 1) ∧ (∃ b : B, Cd.el b = y) ∧ pr (v 1) y = v 0) ?_
      (by intros; simp)
    exact ((Cd.dom (A := A)).app (Q := fun m => ∃ a : A, Cd.el a = m) (.var 1)).and
      (((Cd.dom (A := B)).app (Q := fun m => ∃ a : B, Cd.el a = m) (.var 2)).and
        (.eq (.pr' (.var 1) (.var 2)) (.var 0)))
  exact h.congr fun v => ⟨fun ⟨p, e⟩ => ⟨_, _, ⟨p.1, rfl⟩, ⟨p.2, rfl⟩, e⟩,
    by rintro ⟨_, _, ⟨a, rfl⟩, ⟨b, rfl⟩, e⟩; exact ⟨(a, b), e⟩⟩

instance instProd : Cd (A × B) where
  el p := pr (Cd.el p.1) (Cd.el p.2)
  inj h := Prod.ext (Cd.inj (pr_inj h).1) (Cd.inj (pr_inj h).2)
  dom := pair_dom
theorem el_pair (a : A) (b : B) : Cd.el (a, b) = pr (Cd.el a) (Cd.el b) := rfl

def Df (f : A → B) : Prop := Dp fun p : A × B => f p.1 = p.2

theorem Dp.ex' {P : A × B → Prop} (h : Dp P) : Dp fun a => ∃ b, P (a, b) := by
  obtain ⟨Q, h, e⟩ := h.raw
  refine .of (fun m => ∃ y, (∃ b : B, Cd.el b = y) ∧ Q (pr m y)) ?_ fun a => ?_
  · refine D.ex' 1 (R := fun v y => (∃ b : B, Cd.el b = y) ∧ Q (pr (v 0) y)) ?_ (by intros; simp)
    exact ((Cd.dom (A := B)).app (Q := fun m => ∃ a : B, Cd.el a = m) (.var 1)).and
      (h.app (.pr' (.var 0) (.var 1)))
  · exact ⟨fun ⟨b, k⟩ => ⟨_, ⟨b, rfl⟩, (e _).mp k⟩, by rintro ⟨_, ⟨b, rfl⟩, k⟩; exact ⟨b, (e (a, b)).mpr k⟩⟩
/-- Substitution of coordinates: the general form. -/
theorem Dp.two (Q : N → N → N → Prop) (h : D fun v => Q (v 0) (v 1) (v 2)) {P : A × B → Prop}
    (e : ∀ a b, P (a, b) ↔ Q (pr (Cd.el a) (Cd.el b)) (Cd.el a) (Cd.el b)) : Dp P := by
  refine .of (fun m => ∃ x, ∃ y, pr x y = m ∧ Q m x y) ?_ fun p => (e p.1 p.2).trans ?_
  · refine D.ex' 1 (R := fun v x => ∃ y, pr x y = v 0 ∧ Q (v 0) x y) ?_ (by intros; simp)
    refine D.ex' 2 (R := fun v y => pr (v 1) y = v 0 ∧ Q (v 0) (v 1) y) ?_ (by intros; simp)
    exact (D.eq (.pr' (.var 1) (.var 2)) (.var 0)).and h
  · exact ⟨fun k => ⟨_, _, rfl, k⟩, fun ⟨x, y, e, k⟩ => by obtain ⟨rfl, rfl⟩ := pr_inj e; exact k⟩
theorem Dp.fst' {P : A → Prop} (h : Dp P) : Dp fun p : A × B => P p.1 := by
  obtain ⟨Q, h, e⟩ := h.raw
  exact .two (fun _ x _ => Q x) (h.app (.var 1)) fun a b => e a
theorem Dp.snd' {P : B → Prop} (h : Dp P) : Dp fun p : A × B => P p.2 := by
  obtain ⟨Q, h, e⟩ := h.raw
  exact .two (fun _ _ x => Q x) (h.app (.var 2)) fun a b => e b
theorem Dp.diag' : Dp fun p : A × A => p.1 = p.2 :=
  .two (fun _ x y => x = y) (.eq (.var 1) (.var 2)) fun _ _ => ⟨congrArg _, Cd.inj⟩
theorem Dp.triple {P : A × (B × C) → Prop} {R : A × B → Prop} {S : A × C → Prop}
    (hR : Dp R) (hS : Dp S) (e : ∀ a b c, P (a, b, c) ↔ R (a, b) ∧ S (a, c)) : Dp P := by
  obtain ⟨Q, h, e1⟩ := hR.raw; obtain ⟨Q', h', e2⟩ := hS.raw
  refine .two (fun _ x p => ∃ y, ∃ z, pr y z = p ∧ Q (pr x y) ∧ Q' (pr x z)) ?_ ?_
  · refine D.ex' 3 (R := fun v y => ∃ z, pr y z = v 2 ∧ Q (pr (v 1) y) ∧ Q' (pr (v 1) z)) ?_ (by intros; simp)
    refine D.ex' 4 (R := fun v z => pr (v 3) z = v 2 ∧ Q (pr (v 1) (v 3)) ∧ Q' (pr (v 1) z)) ?_ (by intros; simp)
    exact (D.eq (.pr' (.var 3) (.var 4)) (.var 2)).and ((h.app (.pr' (.var 1) (.var 3))).and
      (h'.app (.pr' (.var 1) (.var 4))))
  · rintro a ⟨b, c⟩
    rw [e, e1, e2]
    exact ⟨fun k => ⟨_, _, rfl, k⟩, fun ⟨x, y, e, k⟩ => by obtain ⟨rfl, rfl⟩ := pr_inj e; exact k⟩

theorem Dp.comp {P : B → Prop} (h : Dp P) {f : A → B} (hf : Df f) : Dp fun a => P (f a) :=
  (hf.and h.snd').ex'.congr fun a => by simp
theorem Df.comp {g : B → C} (hg : Df g) {f : A → B} (hf : Df f) : Df fun a => g (f a) := by
  have h : Dp fun p : A × (B × C) => f p.1 = p.2.1 ∧ g p.2.1 = p.2.2 := by
    refine .and ?_ (Dp.snd' hg)
    exact Dp.triple (S := fun _ : A × C => True) hf (.const _) fun a b c => by simp
  -- reorder (a,(b,c)) to (a,c), exists b
  obtain ⟨Q, h, e⟩ := h.raw
  refine Dp.two (fun _ x z => ∃ y, (∃ b : B, Cd.el b = y) ∧ Q (pr x (pr y z))) ?_ ?_
  · refine D.ex' 3 (R := fun v y => (∃ b : B, Cd.el b = y) ∧ Q (pr (v 1) (pr y (v 2)))) ?_ (by intros; simp)
    exact ((Cd.dom (A := B)).app (Q := fun m => ∃ a : B, Cd.el a = m) (.var 3)).and
      (h.app (.pr' (.var 1) (.pr' (.var 3) (.var 2))))
  · intro a c
    constructor
    · exact fun k => ⟨_, ⟨f a, rfl⟩, (e (a, f a, c)).mp ⟨rfl, k⟩⟩
    · rintro ⟨_, ⟨b, rfl⟩, k⟩; obtain ⟨k1, k2⟩ := (e (a, b, c)).mpr k
      exact (congrArg g k1).trans k2

theorem Df.id' : Df fun a : A => a := Dp.diag'
theorem Dp.sing (b : B) : Dp fun x => x = b := .of (fun m => m = Cd.el b) (.eq (.var 0) (.const _))
  fun _ => ⟨congrArg _, Cd.inj⟩
theorem Df.const (b : B) : Df fun _ : A => b := (Dp.sing b).snd'.congr fun _ => eq_comm
theorem Df.pair {f : X → A} {g : X → B} (hf : Df f) (hg : Df g) : Df fun x => (f x, g x) :=
  Dp.triple hf hg fun _ _ _ => Prod.mk.injEq _ _ _ _ |>.to_iff
theorem Df.fst0 : Df (Prod.fst : A × B → A) := by
  refine Dp.two (fun _ p c => ∃ y, pr c y = p) ?_ ?_
  · exact D.ex' 3 (R := fun v y => pr (v 2) y = v 1) (.eq (.pr' (.var 2) (.var 3)) (.var 1)) (by intros; simp)
  · rintro ⟨a, b⟩ c
    exact ⟨fun h => ⟨Cd.el b, by obtain rfl : a = c := h; rfl⟩, fun ⟨y, h⟩ => (Cd.inj (pr_inj h).1).symm⟩
theorem Df.snd0 : Df (Prod.snd : A × B → B) := by
  refine Dp.two (fun _ p c => ∃ y, pr y c = p) ?_ ?_
  · exact D.ex' 3 (R := fun v y => pr y (v 2) = v 1) (.eq (.pr' (.var 3) (.var 2)) (.var 1)) (by intros; simp)
  · rintro ⟨a, b⟩ c
    exact ⟨fun h => ⟨Cd.el a, by obtain rfl : b = c := h; rfl⟩, fun ⟨y, h⟩ => (Cd.inj (pr_inj h).2).symm⟩
theorem Df.fst {f : X → A × B} (h : Df f) : Df fun x => (f x).1 := Df.fst0.comp h
theorem Df.snd {f : X → A × B} (h : Df f) : Df fun x => (f x).2 := Df.snd0.comp h
theorem Dp.eq {f g : X → A} (hf : Df f) (hg : Df g) : Dp fun x => f x = g x := Dp.diag'.comp (hf.pair hg)
theorem Dp.ex {P : X → A → Prop} (h : Dp fun p : X × A => P p.1 p.2) : Dp fun x => ∃ a, P x a := h.ex'
theorem Dp.all {P : X → A → Prop} (h : Dp fun p : X × A => P p.1 p.2) : Dp fun x => ∀ a, P x a :=
  h.not.ex'.not.congr fun _ => by simp
theorem Df.of_graph {f : X → A} {R : X → A → Prop} (h : Dp fun p : X × A => R p.1 p.2)
    (e : ∀ x a, f x = a ↔ R x a) : Df f := h.congr fun p => e p.1 p.2
theorem Dp.slice {P : X × A → Prop} (h : Dp P) (x : X) : Dp fun a => P (x, a) :=
  h.comp ((Df.const x).pair Df.id')
theorem Df.ite {P : X → Prop} [DecidablePred P] {f g : X → A} (hp : Dp P) (hf : Df f) (hg : Df g) :
    Df fun x => if P x then f x else g x := by
  refine Df.of_graph (R := fun x a => (P x ∧ f x = a) ∨ (¬ P x ∧ g x = a)) ?_ fun x a => ?_
  · exact ((hp.comp Df.fst0).and hf).or ((hp.comp Df.fst0).not.and hg)
  · by_cases h : P x <;> simp [h]
/-- Choice from a unique existence statement. -/
theorem Df.uniq {f : X → A} {R : X → A → Prop} (h : Dp fun p : X × A => R p.1 p.2)
    (e : ∀ x, R x (f x)) (u : ∀ x a b, R x a → R x b → a = b) : Df f :=
  .of_graph h fun x a => ⟨fun h => h ▸ e x, u x _ _ (e x)⟩

/-- Subtypes. -/
def Cd.sub {P : A → Prop} (h : Dp P) : Cd {a // P a} where
  el a := Cd.el a.1
  inj h := Subtype.ext (Cd.inj h)
  dom := D.congr h fun v => ⟨fun ⟨a, e⟩ => ⟨a.1, e, a.2⟩, fun ⟨a, e, k⟩ => ⟨⟨a, k⟩, e⟩⟩

/-- A function on N given by a term is definable. -/
theorem Df.tm2 {f : N → N → N} (h : Tm fun v => f (v 1) (v 2)) : Df fun p : N × N => f p.1 p.2 := by
  refine Dp.two (fun _ p c => ∃ x, ∃ y, pr x y = p ∧ f x y = c) ?_ ?_
  · obtain ⟨s, h⟩ := h
    refine D.ex' 3 (R := fun v x => ∃ y, pr x y = v 1 ∧ f x y = v 2) ?_ (by intros; simp)
    refine D.ex' 4 (R := fun v y => pr (v 3) y = v 1 ∧ f (v 3) y = v 2) ?_ (by intros; simp)
    refine (D.eq (.pr' (.var 3) (.var 4)) (.var 1)).and ?_
    exact D.subst (P := fun v => f (v 1) (v 2) = v 0) (.eq ⟨s, h⟩ (.var 0))
      (t := fun i => if i = 1 then fun v => v 3 else if i = 2 then fun v => v 4 else fun v => v 2) (fun i => by
        split_ifs <;> exact .var _)
  · rintro ⟨a, b⟩ c
    exact ⟨fun h => ⟨a, b, rfl, h⟩, fun ⟨x, y, e, h⟩ => by obtain ⟨rfl, rfl⟩ := pr_inj e; exact h⟩
theorem Df.add {f g : X → N} (h : Df f) (k : Df g) : Df fun x => f x + g x :=
  (Df.tm2 (f := (· + ·)) (.add (.var 1) (.var 2))).comp (h.pair k)
theorem Df.mul {f g : X → N} (h : Df f) (k : Df g) : Df fun x => f x * g x :=
  (Df.tm2 (f := (· * ·)) (.mul (.var 1) (.var 2))).comp (h.pair k)
theorem Df.pr' {f g : X → N} (h : Df f) (k : Df g) : Df fun x => pr (f x) (g x) :=
  (Df.tm2 (f := pr) (.pr' (.var 1) (.var 2))).comp (h.pair k)
theorem Dp.le {f g : X → N} (h : Df f) (k : Df g) : Dp fun x => f x ≤ g x :=
  Dp.ex (P := fun x d => f x + d = g x) (Dp.eq (Df.add (h.comp Df.fst0) Df.snd0) (k.comp Df.fst0))
theorem Dp.lt {f g : X → N} (h : Df f) (k : Df g) : Dp fun x => f x < g x :=
  (Dp.le (Df.add h (.const 1)) k).congr fun _ => lt_iff
theorem Df.el : Df (Cd.el : A → N) := by
  refine Dp.two (fun _ x y => x = y) (.eq (.var 1) (.var 2)) fun a b => Iff.rfl
end

section
variable {A B C D : Type} [Cd A] [Cd B] [Cd C] [Cd D]
theorem Dp.comp1 {P : A → Prop} (h : Dp P) {X : Type} [Cd X] {f : X → A} (hf : Df f) :
    Dp fun x => P (f x) := h.comp hf
theorem Df.comp1 {P : A → D} (h : Df P) {X : Type} [Cd X] {f : X → A} (hf : Df f) :
    Df fun x => P (f x) := Df.comp h hf
theorem Dp.comp2 {R : A → B → Prop} (h : Dp fun p : A × B => R p.1 p.2)
    {X : Type} [Cd X] {f : X → A} {g : X → B} (hf : Df f) (hg : Df g) :
    Dp fun x => R (f x) (g x) := h.comp (hf.pair hg)
theorem Df.comp2 {R : A → B → D} (h : Df fun p : A × B => R p.1 p.2)
    {X : Type} [Cd X] {f : X → A} {g : X → B} (hf : Df f) (hg : Df g) :
    Df fun x => R (f x) (g x) := Df.comp h (hf.pair hg)
theorem Dp.comp3 {R : A → B → C → Prop} (h : Dp fun p : A × B × C => R p.1 p.2.1 p.2.2)
    {X : Type} [Cd X] {f : X → A} {g : X → B} {k : X → C}
    (hf : Df f) (hg : Df g) (hk : Df k) : Dp fun x => R (f x) (g x) (k x) :=
  h.comp (hf.pair (hg.pair hk))
theorem Df.comp3 {R : A → B → C → D} (h : Df fun p : A × B × C => R p.1 p.2.1 p.2.2)
    {X : Type} [Cd X] {f : X → A} {g : X → B} {k : X → C}
    (hf : Df f) (hg : Df g) (hk : Df k) : Df fun x => R (f x) (g x) (k x) :=
  Df.comp h (hf.pair (hg.pair hk))
end
end PAProof
