import MacLane

/-!
# Internal types in a model of Mac

Fix any model of Mac, possibly ill-founded and with nonstandard numbers. An internal
type is a type whose elements are the members of one set of the model. A
predicate or function between internal types is internal when its extension
or graph is a set of the model. Only bounded Separation, Pairing, Power set
and Extensionality are used to show that these notions are closed under
composition, logic and quantification over internal types.
-/

namespace ExactMac.Internal
open StrictHomogeneity StrictHomogeneity.DefinableMaps StrictHomogeneity.BoundedBoffa

/-- The fixed model. -/
class Gnd where
  M : Type
  E : M → M → Prop
  h : MacLane.BaseProperties E

variable [G : Gnd]
abbrev M := G.M
abbrev E : M → M → Prop := G.E

noncomputable def ord (a b : M) : M := ordered G.h.pair a b
theorem ord_inj {a b c d : M} (e : ord a b = ord c d) : a = c ∧ b = d := by
  have := ordered_injective G.h.pair (a₁ := (a, b)) (a₂ := (c, d)) e
  exact Prod.mk.inj this

theorem bord {n : ℕ} (a b c : Atom M n) :
    BDef E (fun v => ord (a.eval id v) (b.eval id v) = c.eval id v) :=
  bdef_ordered G.h.pair G.h.ext a b c

theorem cut (U : M) (P : M → Prop) (hd : BDef E (fun v : Fin 1 → M => P (v 0))) :
    ∃ A, ∀ z, E z A ↔ E z U ∧ P z := by
  letI : Nonempty M := ⟨U⟩
  obtain ⟨φ, dφ, hφ⟩ := hd
  obtain ⟨A, hA⟩ := paramSeparation G.h.separation φ U dφ
  exact ⟨A, fun z => (hA z).trans (and_congr_right fun _ => hφ ![z])⟩

/-- A type enumerating the members of one set of the model. -/
class Int (A : Type) where
  el : A → M
  inj : ∀ {a b}, el a = el b → a = b
  set : M
  mem : ∀ m, E m set ↔ ∃ a, el a = m

section
variable {A B C X : Type} [Int A] [Int B] [Int C] [Int X]

theorem el_mem (a : A) : E (Int.el a) (Int.set A) := (Int.mem _).mpr ⟨a, rfl⟩

/-- Internal predicates. -/
def Dp (P : A → Prop) : Prop := ∃ s, ∀ a, P a ↔ E (Int.el a) s

theorem Dp.of {P : A → Prop} (Q : M → Prop) (hd : BDef E (fun v : Fin 1 → M => Q (v 0)))
    (h : ∀ a, P a ↔ Q (Int.el a)) : Dp P := by
  obtain ⟨s, hs⟩ := cut (Int.set A) Q hd
  exact ⟨s, fun a => (h a).trans ((hs _).trans (and_iff_right (el_mem a))).symm⟩

theorem Dp.congr {P Q : A → Prop} (h : Dp P) (e : ∀ a, Q a ↔ P a) : Dp Q := by
  obtain ⟨s, hs⟩ := h; exact ⟨s, fun a => (e a).trans (hs a)⟩

theorem Dp.and {P Q : A → Prop} (h : Dp P) (k : Dp Q) : Dp fun a => P a ∧ Q a := by
  obtain ⟨s, hs⟩ := h; obtain ⟨t, ht⟩ := k
  exact .of (fun m => E m s ∧ E m t)
    (bdef_and (bdef_mem (.var 0) (.constant s)) (bdef_mem (.var 0) (.constant t)))
    fun a => and_congr (hs a) (ht a)
theorem Dp.not {P : A → Prop} (h : Dp P) : Dp fun a => ¬ P a := by
  obtain ⟨s, hs⟩ := h
  exact .of (fun m => ¬ E m s) (bdef_not (bdef_mem (.var 0) (.constant s))) fun a => not_congr (hs a)
theorem Dp.or {P Q : A → Prop} (h : Dp P) (k : Dp Q) : Dp fun a => P a ∨ Q a :=
  (h.not.and k.not).not.congr fun a => by tauto
theorem Dp.imp {P Q : A → Prop} (h : Dp P) (k : Dp Q) : Dp fun a => P a → Q a :=
  (h.and k.not).not.congr fun a => by tauto
theorem Dp.iff {P Q : A → Prop} (h : Dp P) (k : Dp Q) : Dp fun a => (P a ↔ Q a) :=
  ((h.imp k).and (k.imp h)).congr fun _ => iff_iff_implies_and_implies
theorem Dp.const (p : Prop) : Dp fun _ : A => p := by
  by_cases hp : p
  · exact ⟨Int.set A, fun a => iff_of_true hp (el_mem a)⟩
  · obtain ⟨e, he⟩ := G.h.empty; exact ⟨e, fun a => iff_of_false hp (he _)⟩

/-! ## Products -/

theorem prod_set : ∃ s, ∀ m, E m s ↔ ∃ p : A × B, ord (Int.el p.1) (Int.el p.2) = m := by
  obtain ⟨u, hu⟩ := G.h.union (pair G.h.pair (Int.set A) (Int.set B))
  obtain ⟨p, hp⟩ := G.h.power u
  obtain ⟨q, hq⟩ := G.h.power p
  have lu : ∀ x, E x (Int.set A) ∨ E x (Int.set B) → E x u := by
    intro x h
    refine (hu x).mpr ?_
    rcases h with h | h
    · exact ⟨_, (pair_mem G.h.pair _ _ _).mpr (.inl rfl), h⟩
    · exact ⟨_, (pair_mem G.h.pair _ _ _).mpr (.inr rfl), h⟩
  obtain ⟨s, hs⟩ := cut q
    (fun m => ∃ x, E x (Int.set A) ∧ ∃ y, E y (Int.set B) ∧ ord x y = m)
    (bdef_congr (bdef_ex (.constant (Int.set A)) (bdef_ex (.constant (Int.set B))
      (bord (.var 1) (.var 2) (.var 0)))) fun v => Iff.rfl)
  refine ⟨s, fun m => (hs m).trans ?_⟩
  constructor
  · rintro ⟨_, x, hx, y, hy, e⟩
    obtain ⟨a, rfl⟩ := (Int.mem _).mp hx; obtain ⟨b, rfl⟩ := (Int.mem _).mp hy
    exact ⟨(a, b), e⟩
  · rintro ⟨⟨a, b⟩, rfl⟩
    refine ⟨(hq _).mpr fun z hz => (hp _).mpr fun t ht => ?_,
      _, el_mem a, _, el_mem b, rfl⟩
    rcases (pair_mem G.h.pair _ _ _).mp hz with rfl | rfl <;>
      rcases (pair_mem G.h.pair _ _ _).mp ht with rfl | rfl
    · exact lu _ (.inl (el_mem a))
    · exact lu _ (.inl (el_mem a))
    · exact lu _ (.inl (el_mem a))
    · exact lu _ (.inr (el_mem b))

noncomputable instance instProd : Int (A × B) where
  el p := ord (Int.el p.1) (Int.el p.2)
  inj h := Prod.ext (Int.inj (ord_inj h).1) (Int.inj (ord_inj h).2)
  set := Classical.choose (prod_set (A := A) (B := B))
  mem := Classical.choose_spec (prod_set (A := A) (B := B))

theorem el_pair (a : A) (b : B) : Int.el (a, b) = ord (Int.el a) (Int.el b) := rfl

/-- Internal functions. -/
def Df (f : A → B) : Prop := Dp fun p : A × B => f p.1 = p.2

theorem exists_el {P : M → Prop} : (∃ m, E m (Int.set A) ∧ P m) ↔ ∃ a : A, P (Int.el a) := by
  constructor
  · rintro ⟨m, h, k⟩; obtain ⟨a, rfl⟩ := (Int.mem _).mp h; exact ⟨a, k⟩
  · rintro ⟨a, k⟩; exact ⟨_, el_mem a, k⟩

theorem ord_iff {a c : A} {b d : B} :
    ord (Int.el a) (Int.el b) = ord (Int.el c) (Int.el d) ↔ a = c ∧ b = d :=
  ⟨fun e => ⟨Int.inj (ord_inj e).1, Int.inj (ord_inj e).2⟩, by rintro ⟨rfl, rfl⟩; rfl⟩

theorem test {P : A × B → Prop} {s : M} (hs : ∀ a, P a ↔ E (Int.el a) s) (a : A) (b : B) :
    (∃ t, E t s ∧ ord (Int.el a) (Int.el b) = t) ↔ P (a, b) := by
  rw [hs]
  constructor
  · rintro ⟨_, h, rfl⟩; exact h
  · exact fun h => ⟨_, h, rfl⟩

theorem Dp.ex' {P : A × B → Prop} (h : Dp P) : Dp fun a => ∃ b, P (a, b) := by
  obtain ⟨s, hs⟩ := h
  refine .of (fun m => ∃ y, E y (Int.set B) ∧ ∃ t, E t s ∧ ord m y = t)
    (bdef_congr (bdef_ex (.constant (Int.set B)) (bdef_ex (.constant s)
      (bord (.var 0) (.var 1) (.var 2)))) fun v => Iff.rfl) fun a => ?_
  rw [exists_el]
  exact exists_congr fun b => (test hs a b).symm

theorem Dp.snd' {P : B → Prop} (h : Dp P) : Dp fun p : A × B => P p.2 := by
  obtain ⟨s, hs⟩ := h
  refine .of (fun m => ∃ x, E x (Int.set A) ∧ ∃ y, E y (Int.set B) ∧ ord x y = m ∧ E y s)
    (bdef_congr (bdef_ex (.constant (Int.set A)) (bdef_ex (.constant (Int.set B))
      (bdef_and (bord (.var 1) (.var 2) (.var 0)) (bdef_mem (.var 2) (.constant s)))))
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
  refine .of (fun m => ∃ x, E x (Int.set A) ∧ ∃ y, E y (Int.set B) ∧ ord x y = m ∧ E x s)
    (bdef_congr (bdef_ex (.constant (Int.set A)) (bdef_ex (.constant (Int.set B))
      (bdef_and (bord (.var 1) (.var 2) (.var 0)) (bdef_mem (.var 1) (.constant s)))))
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
  refine .of (fun m => ∃ x, E x (Int.set A) ∧ ord x x = m)
    (bdef_congr (bdef_ex (.constant (Int.set A)) (bord (.var 1) (.var 1) (.var 0)))
      fun v => Iff.rfl) fun p => ?_
  rw [exists_el]
  constructor
  · exact fun h => ⟨p.1, congrArg (ord _) (congrArg _ h)⟩
  · rintro ⟨a, e⟩; have := ord_iff.mp e; exact this.1.symm.trans this.2

theorem Dp.sing (a : A) : Dp fun b => b = a :=
  .of (fun m => m = Int.el a) (bdef_eq (.var 0) (.constant _)) fun _ => ⟨congrArg _, Int.inj⟩

/-- Membership in a triple product, tested on the coordinates. -/
theorem Dp.triple {P : A × (B × C) → Prop} {R : A × B → Prop} {S : A × C → Prop}
    (hR : Dp R) (hS : Dp S) (e : ∀ a b c, P (a, b, c) ↔ R (a, b) ∧ S (a, c)) : Dp P := by
  obtain ⟨s, hs⟩ := hR; obtain ⟨t, ht⟩ := hS
  refine .of (fun m => ∃ x, E x (Int.set A) ∧ ∃ y, E y (Int.set B) ∧ ∃ z, E z (Int.set C) ∧
      ∃ r, E r (Int.set (B × C)) ∧ ord y z = r ∧ ord x r = m ∧
        (∃ u, E u s ∧ ord x y = u) ∧ ∃ u, E u t ∧ ord x z = u)
    (bdef_congr (bdef_ex (.constant (Int.set A)) (bdef_ex (.constant (Int.set B))
      (bdef_ex (.constant (Int.set C)) (bdef_ex (.constant (Int.set (B × C)))
        (bdef_and (bord (.var 2) (.var 3) (.var 4)) (bdef_and (bord (.var 1) (.var 4) (.var 0))
          (bdef_and (bdef_ex (.constant s) (bord (.var 1) (.var 2) (.var 5)))
            (bdef_ex (.constant t) (bord (.var 1) (.var 3) (.var 5)))))))))) fun v => Iff.rfl) ?_
  rintro ⟨a, b, c⟩
  rw [e]
  constructor
  · rintro ⟨h, k⟩
    exact ⟨_, el_mem a, _, el_mem b, _, el_mem c, _, el_mem (b, c), rfl, rfl,
      (test hs a b).mpr h, (test ht a c).mpr k⟩
  · rw [exists_el]; rintro ⟨a', h⟩; rw [exists_el] at h; obtain ⟨b', h⟩ := h
    rw [exists_el] at h; obtain ⟨c', r, _, rfl, e, h, k⟩ := h
    have e1 := ord_iff.mp (show ord (Int.el a') (Int.el (b', c')) = ord (Int.el a) (Int.el (b, c)) from e)
    obtain ⟨rfl, e2⟩ := e1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e2
    exact ⟨(test hs _ _).mp h, (test ht _ _).mp k⟩

theorem Dp.true' : Dp fun _ : A => True := .const _

/-! ## Functions -/

theorem Dp.comp {P : B → Prop} (h : Dp P) {f : A → B} (hf : Df f) : Dp fun a => P (f a) :=
  (hf.and h.snd').ex'.congr fun a => by simp

theorem Df.comp {g : B → C} (hg : Df g) {f : A → B} (hf : Df f) : Df fun a => g (f a) := by
  obtain ⟨s, hs⟩ := hf; obtain ⟨t, ht⟩ := hg
  refine .of (fun m => ∃ x, E x (Int.set A) ∧ ∃ y, E y (Int.set B) ∧ ∃ z, E z (Int.set C) ∧
      ord x z = m ∧ (∃ u, E u s ∧ ord x y = u) ∧ ∃ u, E u t ∧ ord y z = u)
    (bdef_congr (bdef_ex (.constant (Int.set A)) (bdef_ex (.constant (Int.set B))
      (bdef_ex (.constant (Int.set C)) (bdef_and (bord (.var 1) (.var 3) (.var 0))
          (bdef_and (bdef_ex (.constant s) (bord (.var 1) (.var 2) (.var 4)))
            (bdef_ex (.constant t) (bord (.var 2) (.var 3) (.var 4)))))))) fun v => Iff.rfl) ?_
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
  refine .of (fun m => ∃ x, E x (Int.set A) ∧ ∃ y, E y (Int.set B) ∧
      ∃ r, E r (Int.set (A × B)) ∧ ord x y = r ∧ ord r x = m)
    (bdef_congr (bdef_ex (.constant (Int.set A)) (bdef_ex (.constant (Int.set B))
      (bdef_ex (.constant (Int.set (A × B)))
        (bdef_and (bord (.var 1) (.var 2) (.var 3)) (bord (.var 3) (.var 1) (.var 0)))))) 
      fun v => Iff.rfl) ?_
  rintro ⟨⟨a, b⟩, c⟩
  constructor
  · intro e; obtain rfl : a = c := e
    exact ⟨_, el_mem a, _, el_mem b, _, el_mem (a, b), rfl, rfl⟩
  · rw [exists_el]; rintro ⟨a', h⟩; rw [exists_el] at h; obtain ⟨b', r, _, rfl, e⟩ := h
    have e := ord_iff.mp (show ord (Int.el (a', b')) (Int.el a') = ord (Int.el (a, b)) (Int.el c) from e)
    exact (Prod.mk.inj e.1).1.symm.trans e.2
theorem Df.snd0 : Df (Prod.snd : A × B → B) := by
  refine .of (fun m => ∃ x, E x (Int.set A) ∧ ∃ y, E y (Int.set B) ∧
      ∃ r, E r (Int.set (A × B)) ∧ ord x y = r ∧ ord r y = m)
    (bdef_congr (bdef_ex (.constant (Int.set A)) (bdef_ex (.constant (Int.set B))
      (bdef_ex (.constant (Int.set (A × B)))
        (bdef_and (bord (.var 1) (.var 2) (.var 3)) (bord (.var 3) (.var 2) (.var 0)))))) 
      fun v => Iff.rfl) ?_
  rintro ⟨⟨a, b⟩, c⟩
  constructor
  · intro e; obtain rfl : b = c := e
    exact ⟨_, el_mem a, _, el_mem b, _, el_mem (a, b), rfl, rfl⟩
  · rw [exists_el]; rintro ⟨a', h⟩; rw [exists_el] at h; obtain ⟨b', r, _, rfl, e⟩ := h
    have e := ord_iff.mp (show ord (Int.el (a', b')) (Int.el b') = ord (Int.el (a, b)) (Int.el c) from e)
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
structure Pow (A : Type) [Int A] where
  has : A → Prop
  ok : Dp has
instance : CoeFun (Pow A) (fun _ => A → Prop) := ⟨fun s => s.has⟩

theorem Pow.ext {s t : Pow A} (h : ∀ a, s a ↔ t a) : s = t := by
  cases s; cases t; congr 1; exact funext fun a => propext (h a)

theorem code_exists (s : Pow A) : ∃ c, ∀ m, E m c ↔ ∃ a, Int.el a = m ∧ s a := by
  obtain ⟨P, t, ht⟩ := s
  obtain ⟨c, hc⟩ := cut (Int.set A) (fun m => E m t) (bdef_mem (.var 0) (.constant t))
  refine ⟨c, fun m => (hc m).trans ?_⟩
  constructor
  · rintro ⟨h, k⟩; obtain ⟨a, rfl⟩ := (Int.mem _).mp h; exact ⟨a, rfl, (ht a).mpr k⟩
  · rintro ⟨a, rfl, k⟩; exact ⟨el_mem a, (ht a).mp k⟩

noncomputable def code (s : Pow A) : M := Classical.choose (code_exists s)
theorem code_mem (s : Pow A) (m : M) : E m (code s) ↔ ∃ a, Int.el a = m ∧ s a :=
  Classical.choose_spec (code_exists s) m
theorem code_el (s : Pow A) (a : A) : E (Int.el a) (code s) ↔ s a := by
  rw [code_mem]
  exact ⟨fun ⟨_, e, h⟩ => Int.inj e ▸ h, fun h => ⟨a, rfl, h⟩⟩

noncomputable instance instPow : Int (Pow A) where
  el := code
  inj {s t} h := Pow.ext fun a => by rw [← code_el, h, code_el]
  set := Classical.choose (G.h.power (Int.set A))
  mem m := by
    refine (Classical.choose_spec (G.h.power (Int.set A)) m).trans ?_
    constructor
    · intro h
      refine ⟨⟨fun a => E (Int.el a) m, m, fun _ => Iff.rfl⟩, G.h.ext _ _ fun z => ?_⟩
      refine (code_mem _ z).trans ?_
      constructor
      · rintro ⟨a, rfl, k⟩; exact k
      · intro k; obtain ⟨a, rfl⟩ := (Int.mem _).mp (h z k); exact ⟨a, rfl, k⟩
    · rintro ⟨s, rfl⟩ z hz
      obtain ⟨a, rfl, _⟩ := (code_mem s z).mp hz; exact el_mem a

theorem Dp.mem0 : Dp fun p : Pow A × A => p.1 p.2 := by
  refine .of (fun m => ∃ s, E s (Int.set (Pow A)) ∧ ∃ x, E x s ∧ ord s x = m)
    (bdef_congr (bdef_ex (.constant (Int.set (Pow A))) (bdef_ex (.var 1)
      (bord (.var 1) (.var 2) (.var 0)))) fun v => Iff.rfl) ?_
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
    Df fun x => (Pow.mk (P x) (k x)) := by
  refine Df.of_graph (R := fun x s => ∀ a, s a ↔ P x a) ?_ fun x s => ?_
  · exact Dp.all (Dp.iff (Dp.mem (Df.fst0.snd) Df.snd0) (h.comp (Df.fst0.fst.pair Df.snd0)))
  · exact ⟨fun h a => by subst h; exact Iff.rfl, fun h => Pow.ext fun a => (h a).symm⟩

/-! ## Subtypes -/

noncomputable def Int.sub {P : A → Prop} (h : Dp P) : Int {a // P a} where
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

end ExactMac.Internal
