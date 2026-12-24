import ExactMac.Typed.Base

/-!
# Internal types and the closure rules
-/

namespace ExactMac.Typed
variable [G : Gnd]

def cc (a b d e : U) : ℕ → U
  | 0 => a | 1 => b | 2 => d | _ => e

/-- A type enumerating the members of one set of the model. -/
class Int (A : Type) where
  lv : ℕ
  el : A → U
  inj : ∀ {a b}, el a = el b → a = b
  set : U
  mem : ∀ m, E m set ↔ ∃ a, el a = m

section
variable {A B C X : Type} [Int A] [Int B] [Int C] [Int X]

theorem el_mem (a : A) : E (Int.el a) (Int.set A) := (Int.mem _).mpr ⟨a, rfl⟩

/-- Predicates whose extension is a set, for a given coding. -/
def DpOn {A : Type} (el : A → U) (P : A → Prop) : Prop := ∃ s, ∀ a, P a ↔ E (el a) s
/-- Internal predicates. -/
abbrev Dp (P : A → Prop) : Prop := DpOn Int.el P

theorem Dp.congr {P Q : A → Prop} (h : Dp P) (e : ∀ a, Q a ↔ P a) : Dp Q := by
  obtain ⟨s, hs⟩ := h; exact ⟨s, fun a => (e a).trans (hs a)⟩

theorem Dp.and {P Q : A → Prop} (h : Dp P) (k : Dp Q) : Dp fun a => P a ∧ Q a := by
  obtain ⟨s, hs⟩ := h; obtain ⟨t, ht⟩ := k
  obtain ⟨u, hu⟩ := cut (cc s t s s) 0 (P := fun z => E z s ∧ E z t) ((Sd.memc 0 0).and (.memc 0 1))
  exact ⟨u, fun a => (and_congr (hs a) (ht a)).trans (hu _).symm⟩
theorem Dp.not {P : A → Prop} (h : Dp P) : Dp fun a => ¬ P a := by
  obtain ⟨s, hs⟩ := h
  obtain ⟨u, hu⟩ := cut (cc s s s s) 0 (P := fun z => ¬ E z s) (Sd.memc 0 0).not
  exact ⟨u, fun a => (not_congr (hs a)).trans (hu _).symm⟩
theorem Dp.or {P Q : A → Prop} (h : Dp P) (k : Dp Q) : Dp fun a => P a ∨ Q a :=
  (h.not.and k.not).not.congr fun a => by tauto
theorem Dp.imp {P Q : A → Prop} (h : Dp P) (k : Dp Q) : Dp fun a => P a → Q a :=
  (h.and k.not).not.congr fun a => by tauto
theorem Dp.iff {P Q : A → Prop} (h : Dp P) (k : Dp Q) : Dp fun a => (P a ↔ Q a) :=
  ((h.imp k).and (k.imp h)).congr fun _ => iff_iff_implies_and_implies
theorem Dp.const (p : Prop) : Dp fun _ : A => p := by
  by_cases hp : p
  · exact ⟨Int.set A, fun a => iff_of_true hp (el_mem a)⟩
  · obtain ⟨e, he⟩ := Dp.not (P := fun _ : A => True) ⟨Int.set A, fun a => iff_of_true trivial (el_mem a)⟩
    exact ⟨e, fun a => (iff_of_false hp (fun h => h trivial)).trans (he a)⟩

/-! ## Products -/

/-- Pairing after raising both coordinates to the larger level. -/
noncomputable def oab (A B : Type) [Int A] [Int B] (x y : U) : U :=
  ord (max (Int.lv A) (Int.lv B) - Int.lv A) (max (Int.lv A) (Int.lv B) - Int.lv B) x y
theorem oab_inj {a b c d : U} (e : oab A B a b = oab A B c d) : a = c ∧ b = d := ord_inj e
abbrev plv (A B : Type) [Int A] [Int B] : ℕ := max (Int.lv A) (Int.lv B) + 2
theorem Sd.oab {c : ℕ → U} {n : ℕ} {τ : Fin n → ℕ} (i j k : Fin n) (h : τ i = Int.lv A)
    (h' : τ j = Int.lv B) (h2 : τ k = plv A B) : Sd c τ fun v => Typed.oab A B (v i) (v j) = v k :=
  .ord i j k (by omega) (by unfold plv at h2; omega)

theorem prod_set : ∃ s, ∀ m, E m s ↔ ∃ p : A × B, oab A B (Int.el p.1) (Int.el p.2) = m := by
  obtain ⟨s, hs⟩ := cut (cc (Int.set A) (Int.set B) (Int.set A) (Int.set A)) (plv A B)
    (P := fun m => ∃ x, E x (Int.set A) ∧ ∃ y, E y (Int.set B) ∧ oab A B x y = m)
    ((Sd.bex 0 (Int.lv A) (Sd.bex 1 (Int.lv B) (Sd.oab (A := A) (B := B) 1 2 0 rfl rfl rfl))).congr
      fun v => Iff.rfl)
  refine ⟨s, fun m => (hs m).trans ?_⟩
  constructor
  · rintro ⟨x, hx, y, hy, e⟩
    obtain ⟨a, rfl⟩ := (Int.mem _).mp hx; obtain ⟨b, rfl⟩ := (Int.mem _).mp hy
    exact ⟨(a, b), e⟩
  · rintro ⟨⟨a, b⟩, rfl⟩
    exact ⟨_, el_mem a, _, el_mem b, rfl⟩

noncomputable instance instProd : Int (A × B) where
  lv := plv A B
  el p := oab A B (Int.el p.1) (Int.el p.2)
  inj h := Prod.ext (Int.inj (oab_inj h).1) (Int.inj (oab_inj h).2)
  set := Classical.choose (prod_set (A := A) (B := B))
  mem := Classical.choose_spec (prod_set (A := A) (B := B))

theorem el_pair (a : A) (b : B) : Int.el (a, b) = oab A B (Int.el a) (Int.el b) := rfl

/-- Internal functions. -/
def Df (f : A → B) : Prop := Dp fun p : A × B => f p.1 = p.2

theorem exists_el {P : U → Prop} : (∃ m, E m (Int.set A) ∧ P m) ↔ ∃ a : A, P (Int.el a) := by
  constructor
  · rintro ⟨m, h, k⟩; obtain ⟨a, rfl⟩ := (Int.mem _).mp h; exact ⟨a, k⟩
  · rintro ⟨a, k⟩; exact ⟨_, el_mem a, k⟩

theorem ord_iff {a c : A} {b d : B} :
    oab A B (Int.el a) (Int.el b) = oab A B (Int.el c) (Int.el d) ↔ a = c ∧ b = d :=
  ⟨fun e => ⟨Int.inj (oab_inj e).1, Int.inj (oab_inj e).2⟩, by rintro ⟨rfl, rfl⟩; rfl⟩

theorem test {P : A × B → Prop} {s : U} (hs : ∀ a, P a ↔ E (Int.el a) s) (a : A) (b : B) :
    (∃ t, E t s ∧ oab A B (Int.el a) (Int.el b) = t) ↔ P (a, b) := by
  rw [hs]
  constructor
  · rintro ⟨_, h, rfl⟩; exact h
  · exact fun h => ⟨_, h, rfl⟩

/-- Internal predicates given by a stratified definition. -/
theorem Dp.of {P : A → Prop} (c : ℕ → U) (Q : U → Prop)
    (hd : Sd c (fun _ : Fin 1 => Int.lv A) fun v => Q (v 0)) (h : ∀ a, P a ↔ Q (Int.el a)) : Dp P := by
  obtain ⟨s, hs⟩ := cut c _ hd
  exact ⟨s, fun a => (h a).trans (hs _).symm⟩

theorem Dp.ex' {P : A × B → Prop} (h : Dp P) : Dp fun a => ∃ b, P (a, b) := by
  obtain ⟨s, hs⟩ := h
  refine .of (cc (Int.set B) s s s) (fun m => ∃ y, E y (Int.set B) ∧ ∃ t, E t s ∧ oab A B m y = t)
    ((Sd.bex 0 (Int.lv B) (Sd.bex 1 (plv A B) (Sd.oab (A := A) (B := B) 0 1 2 rfl rfl rfl))).congr
      fun v => Iff.rfl) fun a => ?_
  rw [exists_el]
  exact exists_congr fun b => (test hs a b).symm

theorem Dp.snd' {P : B → Prop} (h : Dp P) : Dp fun p : A × B => P p.2 := by
  obtain ⟨s, hs⟩ := h
  refine .of (cc (Int.set A) (Int.set B) s s)
    (fun m => ∃ x, E x (Int.set A) ∧ ∃ y, E y (Int.set B) ∧ oab A B x y = m ∧ E y s)
    ((Sd.bex 0 (Int.lv A) (Sd.bex 1 (Int.lv B)
      ((Sd.oab (A := A) (B := B) 1 2 0 rfl rfl rfl).and (.memc 2 2)))).congr
      fun v => Iff.rfl) fun p => ?_
  rw [exists_el]
  constructor
  · exact fun h => ⟨p.1, _, el_mem p.2, rfl, (hs _).mp h⟩
  · rintro ⟨a, h⟩
    rw [exists_el] at h
    obtain ⟨b, e, h⟩ := h
    rw [show b = p.2 from (ord_iff.mp e).2] at h
    exact (hs _).mpr h

theorem Dp.fst' {P : A → Prop} (h : Dp P) : Dp fun p : A × B => P p.1 := by
  obtain ⟨s, hs⟩ := h
  refine .of (cc (Int.set A) (Int.set B) s s)
    (fun m => ∃ x, E x (Int.set A) ∧ ∃ y, E y (Int.set B) ∧ oab A B x y = m ∧ E x s)
    ((Sd.bex 0 (Int.lv A) (Sd.bex 1 (Int.lv B)
      ((Sd.oab (A := A) (B := B) 1 2 0 rfl rfl rfl).and (.memc 1 2)))).congr
      fun v => Iff.rfl) fun p => ?_
  rw [exists_el]
  constructor
  · exact fun h => ⟨p.1, _, el_mem p.2, rfl, (hs _).mp h⟩
  · rintro ⟨a, h⟩
    rw [exists_el] at h
    obtain ⟨b, e, h⟩ := h
    rw [show a = p.1 from (ord_iff.mp e).1] at h
    exact (hs _).mpr h

theorem Dp.diag' : Dp fun p : A × A => p.1 = p.2 := by
  refine .of (fun _ => Int.set A) (fun m => ∃ x, E x (Int.set A) ∧ oab A A x x = m)
    ((Sd.bex 0 (Int.lv A) (Sd.oab (A := A) (B := A) 1 1 0 rfl rfl rfl)).congr
      fun v => Iff.rfl) fun p => ?_
  rw [exists_el]
  constructor
  · exact fun h => ⟨p.1, congrArg (oab A A _) (congrArg _ h)⟩
  · rintro ⟨a, e⟩; have := ord_iff.mp e; exact this.1.symm.trans this.2

theorem Dp.sing (a : A) : Dp fun b => b = a :=
  .of (fun _ => Int.el a) (fun m => m = Int.el a) (.eqc 0 0) fun _ => ⟨congrArg _, Int.inj⟩

def c6 (a b d e f g : U) : ℕ → U
  | 0 => a | 1 => b | 2 => d | 3 => e | 4 => f | _ => g

/-- Membership in a triple product, tested on the coordinates. -/
theorem Dp.triple {P : A × (B × C) → Prop} {R : A × B → Prop} {S : A × C → Prop}
    (hR : Dp R) (hS : Dp S) (e : ∀ a b c, P (a, b, c) ↔ R (a, b) ∧ S (a, c)) : Dp P := by
  obtain ⟨s, hs⟩ := hR; obtain ⟨t, ht⟩ := hS
  refine .of (c6 (Int.set A) (Int.set B) (Int.set C) (Int.set (B × C)) s t)
    (fun m => ∃ x, E x (Int.set A) ∧ ∃ y, E y (Int.set B) ∧ ∃ z, E z (Int.set C) ∧
      ∃ r, E r (Int.set (B × C)) ∧ oab B C y z = r ∧ oab A (B × C) x r = m ∧
        (∃ u, E u s ∧ oab A B x y = u) ∧ ∃ u, E u t ∧ oab A C x z = u)
    ((Sd.bex 0 (Int.lv A) (Sd.bex 1 (Int.lv B) (Sd.bex 2 (Int.lv C) (Sd.bex 3 (plv B C)
      ((Sd.oab (A := B) (B := C) 2 3 4 rfl rfl rfl).and
        ((Sd.oab (A := A) (B := B × C) 1 4 0 rfl rfl rfl).and
          ((Sd.bex 4 (plv A B) (Sd.oab (A := A) (B := B) 1 2 5 rfl rfl rfl)).and
            (Sd.bex 5 (plv A C) (Sd.oab (A := A) (B := C) 1 3 5 rfl rfl rfl))))))))).congr
      fun v => Iff.rfl) ?_
  rintro ⟨a, b, c⟩
  rw [e]
  constructor
  · rintro ⟨h, k⟩
    exact ⟨_, el_mem a, _, el_mem b, _, el_mem c, _, el_mem (b, c), rfl, rfl,
      (test hs a b).mpr h, (test ht a c).mpr k⟩
  · rw [exists_el]; rintro ⟨a', h⟩; rw [exists_el] at h; obtain ⟨b', h⟩ := h
    rw [exists_el] at h; obtain ⟨c', r, _, rfl, e, h, k⟩ := h
    have e1 := ord_iff.mp (show oab A (B × C) (Int.el a') (Int.el (b', c')) = oab A (B × C) (Int.el a) (Int.el (b, c)) from e)
    obtain ⟨rfl, e2⟩ := e1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e2
    exact ⟨(test hs _ _).mp h, (test ht _ _).mp k⟩

theorem Dp.true' : Dp fun _ : A => True := .const _

/-! ## Functions -/

theorem Dp.comp {P : B → Prop} (h : Dp P) {f : A → B} (hf : Df f) : Dp fun a => P (f a) :=
  (hf.and h.snd').ex'.congr fun a => by simp

theorem Df.comp {g : B → C} (hg : Df g) {f : A → B} (hf : Df f) : Df fun a => g (f a) := by
  obtain ⟨s, hs⟩ := hf; obtain ⟨t, ht⟩ := hg
  refine .of (c6 (Int.set A) (Int.set B) (Int.set C) s t t)
    (fun m => ∃ x, E x (Int.set A) ∧ ∃ y, E y (Int.set B) ∧ ∃ z, E z (Int.set C) ∧
      oab A C x z = m ∧ (∃ u, E u s ∧ oab A B x y = u) ∧ ∃ u, E u t ∧ oab B C y z = u)
    ((Sd.bex 0 (Int.lv A) (Sd.bex 1 (Int.lv B) (Sd.bex 2 (Int.lv C)
      ((Sd.oab (A := A) (B := C) 1 3 0 rfl rfl rfl).and
        ((Sd.bex 3 (plv A B) (Sd.oab (A := A) (B := B) 1 2 4 rfl rfl rfl)).and
          (Sd.bex 4 (plv B C) (Sd.oab (A := B) (B := C) 2 3 4 rfl rfl rfl))))))).congr
      fun v => Iff.rfl) ?_
  rintro ⟨a, c⟩
  constructor
  · intro e
    obtain rfl : g (f a) = c := e
    exact ⟨_, el_mem a, _, el_mem (f a), _, el_mem (g (f a)), rfl,
      (test hs _ _).mpr rfl, (test ht _ _).mpr rfl⟩
  · rw [exists_el]; rintro ⟨a', h⟩; rw [exists_el] at h; obtain ⟨b', h⟩ := h
    rw [exists_el] at h; obtain ⟨c', e, h, k⟩ := h
    obtain ⟨rfl, rfl⟩ := ord_iff.mp e
    have h := (test hs _ _).mp h; have k := (test ht _ _).mp k
    change f _ = _ at h; change g _ = _ at k
    change g (f _) = _
    rw [h, k]

theorem Df.id' : Df fun a : A => a := Dp.diag'
theorem Df.const (b : B) : Df fun _ : A => b := (Dp.sing b).snd'.congr fun _ => eq_comm
theorem Df.pair {f : X → A} {g : X → B} (hf : Df f) (hg : Df g) : Df fun x => (f x, g x) :=
  Dp.triple hf hg fun _ _ _ => Prod.mk.injEq _ _ _ _ |>.to_iff
theorem Df.fst0 : Df (Prod.fst : A × B → A) := by
  refine .of (cc (Int.set A) (Int.set B) (Int.set (A × B)) (Int.set A))
    (fun m => ∃ x, E x (Int.set A) ∧ ∃ y, E y (Int.set B) ∧
      ∃ r, E r (Int.set (A × B)) ∧ oab A B x y = r ∧ oab (A × B) A r x = m)
    ((Sd.bex 0 (Int.lv A) (Sd.bex 1 (Int.lv B) (Sd.bex 2 (plv A B)
      ((Sd.oab (A := A) (B := B) 1 2 3 rfl rfl rfl).and
        (Sd.oab (A := A × B) (B := A) 3 1 0 rfl rfl rfl))))).congr fun v => Iff.rfl) ?_
  rintro ⟨⟨a, b⟩, c⟩
  constructor
  · intro e; obtain rfl : a = c := e
    exact ⟨_, el_mem a, _, el_mem b, _, el_mem (a, b), rfl, rfl⟩
  · rw [exists_el]; rintro ⟨a', h⟩; rw [exists_el] at h; obtain ⟨b', r, _, rfl, e⟩ := h
    have e := ord_iff.mp (show oab (A × B) A (Int.el (a', b')) (Int.el a') = oab (A × B) A (Int.el (a, b)) (Int.el c) from e)
    exact (Prod.mk.inj e.1).1.symm.trans e.2
theorem Df.snd0 : Df (Prod.snd : A × B → B) := by
  refine .of (cc (Int.set A) (Int.set B) (Int.set (A × B)) (Int.set A))
    (fun m => ∃ x, E x (Int.set A) ∧ ∃ y, E y (Int.set B) ∧
      ∃ r, E r (Int.set (A × B)) ∧ oab A B x y = r ∧ oab (A × B) B r y = m)
    ((Sd.bex 0 (Int.lv A) (Sd.bex 1 (Int.lv B) (Sd.bex 2 (plv A B)
      ((Sd.oab (A := A) (B := B) 1 2 3 rfl rfl rfl).and
        (Sd.oab (A := A × B) (B := B) 3 2 0 rfl rfl rfl))))).congr fun v => Iff.rfl) ?_
  rintro ⟨⟨a, b⟩, c⟩
  constructor
  · intro e; obtain rfl : b = c := e
    exact ⟨_, el_mem a, _, el_mem b, _, el_mem (a, b), rfl, rfl⟩
  · rw [exists_el]; rintro ⟨a', h⟩; rw [exists_el] at h; obtain ⟨b', r, _, rfl, e⟩ := h
    have e := ord_iff.mp (show oab (A × B) B (Int.el (a', b')) (Int.el b') = oab (A × B) B (Int.el (a, b)) (Int.el c) from e)
    exact (Prod.mk.inj e.1).2.symm.trans e.2

theorem Df.fst {f : X → A × B} (h : Df f) : Df fun x => (f x).1 := Df.fst0.comp h
theorem Df.snd {f : X → A × B} (h : Df f) : Df fun x => (f x).2 := Df.snd0.comp h

theorem Dp.eq {f g : X → A} (hf : Df f) (hg : Df g) : Dp fun x => f x = g x :=
  Dp.diag'.comp (hf.pair hg)
theorem Dp.ex {P : X → A → Prop} (h : Dp fun p : X × A => P p.1 p.2) : Dp fun x => ∃ a, P x a :=
  h.ex'
theorem Dp.all {P : X → A → Prop} (h : Dp fun p : X × A => P p.1 p.2) : Dp fun x => ∀ a, P x a :=
  h.not.ex'.not.congr fun _ => by simp

/-- A function given by a unique description is internal. -/
theorem Df.of_graph {f : X → A} {R : X → A → Prop} (h : Dp fun p : X × A => R p.1 p.2)
    (e : ∀ x a, f x = a ↔ R x a) : Df f := h.congr fun p => e p.1 p.2

/-! ## Power types -/

/-- The internal subsets of an internal type. -/
structure PowOn {A : Type} (el : A → U) where
  has : A → Prop
  ok : DpOn el has
/-- Only the coding matters here, not the level. -/
abbrev Pow (A : Type) [Int A] : Type := PowOn (Int.el : A → U)
instance : CoeFun (Pow A) (fun _ => A → Prop) := ⟨fun s => s.has⟩

theorem Pow.ext {s t : Pow A} (h : ∀ a, s a ↔ t a) : s = t := by
  cases s; cases t; congr 1; exact funext fun a => propext (h a)

theorem code_exists (s : Pow A) : ∃ c, ∀ m, E m c ↔ ∃ a, Int.el a = m ∧ s a := by
  obtain ⟨P, t, ht⟩ := s
  obtain ⟨c, hc⟩ := cut (cc (Int.set A) t t t) 0 (P := fun m => E m (Int.set A) ∧ E m t)
    ((Sd.memc 0 0).and (.memc 0 1))
  refine ⟨c, fun m => (hc m).trans ?_⟩
  constructor
  · rintro ⟨h, k⟩; obtain ⟨a, rfl⟩ := (Int.mem _).mp h; exact ⟨a, rfl, (ht a).mpr k⟩
  · rintro ⟨a, rfl, k⟩; exact ⟨el_mem a, (ht a).mp k⟩

noncomputable def code (s : Pow A) : U := Classical.choose (code_exists s)
theorem code_mem (s : Pow A) (m : U) : E m (code s) ↔ ∃ a, Int.el a = m ∧ s a :=
  Classical.choose_spec (code_exists s) m
theorem code_el (s : Pow A) (a : A) : E (Int.el a) (code s) ↔ s a := by
  rw [code_mem]
  exact ⟨fun ⟨_, e, h⟩ => Int.inj e ▸ h, fun h => ⟨a, rfl, h⟩⟩

theorem sub_set : ∃ s, ∀ m, E m s ↔ ∀ z, E z m → E z (Int.set A) := by
  obtain ⟨s, hs⟩ := cut (fun _ => Int.set A) 1 (P := fun m => ¬ ∃ z, E z m ∧ ¬ E z (Int.set A))
    ((Sd.ex 0 ((Sd.mem 1 0 rfl).and (Sd.memc 1 0).not)).not.congr fun v => Iff.rfl)
  exact ⟨s, fun m => (hs m).trans (by simp)⟩

noncomputable instance instPow : Int (Pow A) where
  lv := Int.lv A + 1
  el := code
  inj {s t} h := Pow.ext fun a => by rw [← code_el, h, code_el]
  set := Classical.choose (sub_set (A := A))
  mem m := by
    refine (Classical.choose_spec (sub_set (A := A)) m).trans ?_
    constructor
    · intro h
      refine ⟨⟨fun a => E (Int.el a) m, m, fun _ => Iff.rfl⟩, uext fun z => ?_⟩
      refine (code_mem _ z).trans ?_
      constructor
      · rintro ⟨a, rfl, k⟩; exact k
      · intro k; obtain ⟨a, rfl⟩ := (Int.mem _).mp (h z k); exact ⟨a, rfl, k⟩
    · rintro ⟨s, rfl⟩ z hz
      obtain ⟨a, rfl, _⟩ := (code_mem s z).mp hz; exact el_mem a

theorem Dp.mem0 : Dp fun p : Pow A × A => p.1 p.2 := by
  refine .of (fun _ => Int.set (Pow A))
    (fun m => ∃ s, E s (Int.set (Pow A)) ∧ ∃ x, E x s ∧ oab (Pow A) A s x = m)
    ((Sd.bex 0 (Int.lv A + 1) (Sd.ex (Int.lv A) ((Sd.mem 2 1 rfl).and
      (Sd.oab (A := Pow A) (B := A) 1 2 0 rfl rfl rfl)))).congr fun v => Iff.rfl) ?_
  rintro ⟨s, a⟩
  rw [exists_el]
  constructor
  · exact fun h => ⟨s, _, (code_el s a).mpr h, rfl⟩
  · rintro ⟨t, x, hx, e⟩
    obtain ⟨b, rfl, hb⟩ := (code_mem t x).mp hx
    obtain ⟨rfl, rfl⟩ := ord_iff.mp e
    exact hb

theorem Dp.mem {s : X → Pow A} {f : X → A} (hs : Df s) (hf : Df f) : Dp fun x => (s x) (f x) :=
  Dp.mem0.comp (hs.pair hf)

theorem Dp.slice {P : X × A → Prop} (h : Dp P) (x : X) : Dp fun a => P (x, a) :=
  h.comp ((Df.const x).pair Df.id')

/-- Internal set abstraction. The side condition is proved separately. -/
theorem Df.lam {P : X → A → Prop} (h : Dp fun p : X × A => P p.1 p.2) {k : ∀ x, Dp (P x)} :
    Df fun x => (PowOn.mk (el := Int.el) (P x) (k x)) := by
  refine Df.of_graph (R := fun x s => ∀ a, s a ↔ P x a) ?_ fun x s => ?_
  · exact Dp.all (Dp.iff (Dp.mem (Df.fst0.snd) Df.snd0) (h.comp (Df.fst0.fst.pair Df.snd0)))
  · exact ⟨fun h a => by subst h; exact Iff.rfl, fun h => Pow.ext fun a => (h a).symm⟩

/-! ## Subtypes -/

noncomputable def Int.sub {P : A → Prop} (h : Dp P) : Int {a // P a} where
  lv := Int.lv A
  el a := Int.el a.1
  inj h := Subtype.ext (Int.inj h)
  set := code ⟨P, h⟩
  mem m := by
    rw [code_mem]
    exact ⟨fun ⟨a, e, h⟩ => ⟨⟨a, h⟩, e⟩, fun ⟨a, e⟩ => ⟨a.1, e, a.2⟩⟩

theorem Df.val {P : A → Prop} {h : Dp P} {f : X → {a // P a}}
    (hf : @Df _ X {a // P a} _ (Int.sub h) f) : Df fun x => (f x).1 := by
  letI := Int.sub h
  obtain ⟨s, hs⟩ := hf
  refine Df.of_graph (R := fun x a => ∃ t : {a // P a}, f x = t ∧ t.1 = a) ?_ (by simp)
  obtain ⟨c, hc⟩ := (Dp.and (Df.id' (A := A)) (h.fst' (B := A)))
  have hv : Df (Subtype.val : {a // P a} → A) :=
    ⟨c, fun p => ⟨fun e => (hc (p.1.1, p.2)).mp ⟨e, p.1.2⟩, fun e => ((hc (p.1.1, p.2)).mpr e).1⟩⟩
  have hf : Df f := ⟨s, hs⟩
  exact (hv.comp hf).congr fun p => by simp

theorem Df.into {P : A → Prop} {h : Dp P} {f : X → {a // P a}} (hf : Df fun x => (f x).1) :
    @Df _ X {a // P a} _ (Int.sub h) f := by
  letI := Int.sub h
  obtain ⟨s, hs⟩ := hf
  exact ⟨s, fun p => Subtype.ext_iff.trans (hs (p.1, p.2.1))⟩

/-- Definition by cases. -/
theorem Df.ite {P : X → Prop} [DecidablePred P] {f g : X → A} (hp : Dp P) (hf : Df f) (hg : Df g) :
    Df fun x => if P x then f x else g x := by
  refine Df.of_graph (R := fun x a => (P x ∧ f x = a) ∨ (¬ P x ∧ g x = a)) ?_ fun x a => ?_
  · exact ((hp.comp Df.fst0).and hf).or ((hp.comp Df.fst0).not.and hg)
  · by_cases h : P x <;> simp [h]

/-- Finite disjunctions of standard length. -/
theorem Dp.fin {P : ℕ → X → Prop} (h : ∀ i, Dp (P i)) (n : ℕ) : Dp fun x => ∃ i, i < n ∧ P i x := by
  induction n with
  | zero => exact (Dp.const False).congr fun x => by simp
  | succ n ih =>
    refine (ih.or (h n)).congr fun x => ?_
    constructor
    · rintro ⟨i, hi, k⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
      · exact .inl ⟨i, h, k⟩
      · exact .inr k
    · rintro (⟨i, hi, k⟩ | k)
      · exact ⟨i, by omega, k⟩
      · exact ⟨n, by omega, k⟩
end

section
variable {A B C D : Type} [Int A] [Int B] [Int C] [Int D]
theorem Dp.comp1 {P : A → Prop} (h : Dp P) {X : Type} [Int X] {f : X → A} (hf : Df f) :
    Dp fun x => P (f x) := h.comp hf
theorem Df.comp1 {P : A → D} (h : Df P) {X : Type} [Int X] {f : X → A} (hf : Df f) :
    Df fun x => P (f x) := Df.comp h hf
theorem Dp.comp2 {R : A → B → Prop} (h : Dp fun p : A × B => R p.1 p.2)
    {X : Type} [Int X] {f : X → A} {g : X → B} (hf : Df f) (hg : Df g) :
    Dp fun x => R (f x) (g x) := h.comp (hf.pair hg)
theorem Df.comp2 {R : A → B → D} (h : Df fun p : A × B => R p.1 p.2)
    {X : Type} [Int X] {f : X → A} {g : X → B} (hf : Df f) (hg : Df g) :
    Df fun x => R (f x) (g x) := Df.comp h (hf.pair hg)
theorem Dp.comp3 {R : A → B → C → Prop} (h : Dp fun p : A × B × C => R p.1 p.2.1 p.2.2)
    {X : Type} [Int X] {f : X → A} {g : X → B} {k : X → C}
    (hf : Df f) (hg : Df g) (hk : Df k) : Dp fun x => R (f x) (g x) (k x) :=
  h.comp (hf.pair (hg.pair hk))
theorem Df.comp3 {R : A → B → C → D} (h : Df fun p : A × B × C => R p.1 p.2.1 p.2.2)
    {X : Type} [Int X] {f : X → A} {g : X → B} {k : X → C}
    (hf : Df f) (hg : Df g) (hk : Df k) : Df fun x => R (f x) (g x) (k x) :=
  Df.comp h (hf.pair (hg.pair hk))
end

end ExactMac.Typed
