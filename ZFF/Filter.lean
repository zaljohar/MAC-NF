import Std

/-!
An ultrafilter on the natural numbers extending the tails. Existence is
proved directly by taking unions of chains of proper filters.
-/

namespace ZFF

structure FreeFilter where
  big : (Nat → Prop) → Prop
  top : big (fun _ => True)
  bot : ¬ big (fun _ => False)
  mono : ∀ {p q : Nat → Prop}, big p → (∀ i, p i → q i) → big q
  inter : ∀ {p q}, big p → big q → big (fun i => p i ∧ q i)
  ultra : ∀ p, big p ∨ big (fun i => ¬p i)
  tail : ∀ k, big (fun i => k ≤ i)

namespace FreeFilter

variable (U : FreeFilter) (p q : Nat → Prop)

theorem neg : U.big (fun i => ¬p i) ↔ ¬U.big p := by
  constructor
  · intro hn hp
    exact U.bot (U.mono (U.inter hn hp) fun _ h => h.1 h.2)
  · exact fun hn => (U.ultra p).resolve_left hn

theorem and : U.big (fun i => p i ∧ q i) ↔ U.big p ∧ U.big q :=
  ⟨fun h => ⟨U.mono h fun _ hi => hi.1, U.mono h fun _ hi => hi.2⟩,
    fun h => U.inter h.1 h.2⟩

theorem or : U.big (fun i => p i ∨ q i) ↔ U.big p ∨ U.big q := by
  constructor
  · intro h
    rcases U.ultra p with hp | hn
    · exact .inl hp
    · exact .inr (U.mono (U.inter h hn) fun _ hi => hi.1.resolve_left hi.2)
  · rintro (hp|hq)
    · exact U.mono hp fun _ hi => .inl hi
    · exact U.mono hq fun _ hi => .inr hi

theorem imp : U.big (fun i => p i → q i) ↔ (U.big p → U.big q) := by
  constructor
  · intro h hp
    exact U.mono (U.inter h hp) fun _ hi => hi.1 hi.2
  · intro h
    rcases U.ultra p with hp | hn
    · exact U.mono (h hp) fun _ hi _ => hi
    · exact U.mono hn fun _ hi hpi => False.elim (hi hpi)

theorem iff : U.big (fun i => p i ↔ q i) ↔ (U.big p ↔ U.big q) := by
  constructor
  · intro h
    exact ⟨fun hp => U.mono (U.inter h hp) fun _ hi => hi.1.mp hi.2,
           fun hq => U.mono (U.inter h hq) fun _ hi => hi.1.mpr hi.2⟩
  · intro h
    exact U.mono (U.inter ((U.imp p q).mpr h.mp) ((U.imp q p).mpr h.mpr))
      fun _ hi => ⟨hi.1, hi.2⟩

end FreeFilter

namespace Increasing

universe u
variable {α : Type u}

def Below (x y : α → Prop) : Prop := ∀ a, x a → y a

theorem Below.refl (x : α → Prop) : Below x x := fun _ h => h

theorem Below.trans {x y z : α → Prop} (h : Below x y) (k : Below y z) :
    Below x z := fun a ha => k a (h a ha)

theorem Below.antisymm {x y : α → Prop} (h : Below x y) (k : Below y x) :
    x = y := funext fun a => propext ⟨h a, k a⟩

def join (s : (α → Prop) → Prop) : α → Prop :=
  fun a => ∃ x, s x ∧ x a

def Chain (s : (α → Prop) → Prop) : Prop :=
  ∀ x y, s x → s y → Below x y ∨ Below y x

theorem member_below {s : (α → Prop) → Prop} {x : α → Prop} (hx : s x) :
    Below x (join s) := fun _ ha => ⟨x, hx, ha⟩

theorem join_below {s : (α → Prop) → Prop} {y : α → Prop}
    (hy : ∀ x, s x → Below x y) : Below (join s) y := by
  rintro a ⟨x, hx, ha⟩
  exact hy x hx a ha

variable (b : α → Prop) (f : (α → Prop) → (α → Prop))

/-- The sets obtained from b by the chosen step and nonempty chain unions. -/
inductive Built (b : α → Prop) (f : (α → Prop) → (α → Prop)) : (α → Prop) → Prop where
  | base : Built b f b
  | step {x} : Built b f x → Built b f (f x)
  | limit (s : (α → Prop) → Prop) : (∃ x, s x) → Chain s →
      (∀ x, s x → Built b f x) → Built b f (join s)

variable {b f}

theorem base_below {x} (hx : Built b f x) (hg : ∀ y, Below y (f y)) : Below b x := by
  induction hx with
  | base => exact .refl _
  | step _ ih => exact ih.trans (hg _)
  | limit s hn _ _ ih =>
    obtain ⟨a, ha⟩ := hn
    exact (ih a ha).trans (member_below ha)

def Cut (b : α → Prop) (f : (α → Prop) → α → Prop) (x : α → Prop) : Prop :=
  ∀ y, Built b f y → Below y x → y = x ∨ Below (f y) x

/-- No built set lies strictly between a cut and its chosen successor. -/
theorem gap {x y} (hg : ∀ z, Below z (f z))
    (hx : Built b f x) (cx : Cut b f x) (hy : Built b f y) :
    Below y x ∨ Below (f x) y := by
  induction hy with
  | base => exact .inl (base_below hx hg)
  | @step z hz ih =>
    rcases ih with hzx | hxz
    · rcases cx z hz hzx with e | h
      · subst z
        exact .inr (.refl _)
      · exact .inl h
    · exact .inr (hxz.trans (hg _))
  | limit s _ _ _ ih =>
    by_cases h : ∀ z, s z → Below z x
    · exact .inl (join_below h)
    · apply Or.inr
      apply Classical.byContradiction
      intro he
      apply h
      intro z hz
      exact (ih z hz).resolve_right fun h' => he (h'.trans (member_below hz))

theorem all_cuts {x} (hg : ∀ z, Below z (f z)) (hx : Built b f x) : Cut b f x := by
  induction hx with
  | base =>
    intro y hy hyb
    exact .inl (hyb.antisymm (base_below hy hg))
  | @step z hz ih =>
    intro y hy hyfz
    rcases gap hg hz ih hy with hyz | hfzy
    · apply Or.inr
      rcases ih y hy hyz with e | he
      · subst y
        exact .refl _
      · exact he.trans (hg z)
    · exact .inl (hyfz.antisymm hfzy)
  | limit s _ _ hb ih =>
    intro y hy hys
    by_cases h : ∀ z, s z → Below z y
    · exact .inl (hys.antisymm (join_below h))
    · apply Or.inr
      apply Classical.byContradiction
      intro he
      apply h
      intro z hz
      rcases gap hg (hb z hz) (ih z hz) hy with hyz | hfzy
      · rcases ih z hz y hy hyz with e | he'
        · subst y
          exact .refl _
        · exact False.elim (he (he'.trans (member_below hz)))
      · exact (hg z).trans hfzy

theorem built_chain (hg : ∀ z, Below z (f z)) : Chain (Built b f) := by
  intro x y hx hy
  exact (gap hg hx (all_cuts hg hx) hy).symm.imp_left fun h => (hg x).trans h

/-- An inflationary operation has a fixed point in the family it generates
from b, if one closes that family under nonempty chain unions. -/
theorem fixed (b : α → Prop) (f : (α → Prop) → α → Prop)
    (hg : ∀ z, Below z (f z)) : ∃ x, Built b f x ∧ Below (f x) x := by
  have hj : Built b f (join (Built b f)) :=
    .limit _ ⟨b, .base⟩ (built_chain hg) (fun _ h => h)
  exact ⟨_, hj, member_below (Built.step hj)⟩

end Increasing

namespace Filters

open Increasing

abbrev Family := (Nat → Prop) → Prop

structure Proper (P : Family) : Prop where
  top : P (fun _ => True)
  bot : ¬ P (fun _ => False)
  mono : ∀ {p q : Nat → Prop}, P p → (∀ i, p i → q i) → P q
  inter : ∀ {p q}, P p → P q → P (fun i => p i ∧ q i)
  tail : ∀ k, P (fun i => k ≤ i)

def tails : Family := fun p => ∃ k, ∀ i, k ≤ i → p i

theorem proper_tails : Proper tails where
  top := ⟨0, fun _ _ => True.intro⟩
  bot := by
    rintro ⟨k, hk⟩
    exact hk k (Nat.le_refl k)
  mono := by
    rintro p q ⟨k, hk⟩ h
    exact ⟨k, fun i hi => h i (hk i hi)⟩
  inter := by
    rintro p q ⟨k, hk⟩ ⟨m, hm⟩
    exact ⟨k + m, fun i hi => ⟨hk i (by omega), hm i (by omega)⟩⟩
  tail := fun k => ⟨k, fun _ hi => hi⟩

theorem proper_join (s : Family → Prop) (hn : ∃ x, s x)
    (hc : Chain s) (hs : ∀ x, s x → Proper x) : Proper (join s) := by
  obtain ⟨x, hx⟩ := hn
  constructor
  · exact ⟨x, hx, (hs x hx).top⟩
  · rintro ⟨y, hy, hbot⟩
    exact (hs y hy).bot hbot
  · rintro p q ⟨y, hy, hp⟩ h
    exact ⟨y, hy, (hs y hy).mono hp h⟩
  · rintro p q ⟨y, hy, hp⟩ ⟨z, hz, hq⟩
    rcases hc y z hy hz with h | h
    · exact ⟨z, hz, (hs z hz).inter (h p hp) hq⟩
    · exact ⟨y, hy, (hs y hy).inter hp (h q hq)⟩
  · exact fun k => ⟨x, hx, (hs x hx).tail k⟩

/-- Adjoining p preserves properness if its complement was absent. -/
def adjoin (P : Family) (p : Nat → Prop) : Family :=
  fun q => P (fun i => p i → q i)

theorem below_adjoin {P : Family} (h : Proper P) (p : Nat → Prop) :
    Below P (adjoin P p) := fun _ he => h.mono he fun _ hi _ => hi

theorem adjoin_mem {P : Family} (h : Proper P) (p : Nat → Prop) :
    adjoin P p p := h.mono h.top fun _ _ hi => hi

theorem proper_adjoin {P : Family} (h : Proper P) (p : Nat → Prop)
    (ha : ¬P (fun i => ¬p i)) : Proper (adjoin P p) where
  top := below_adjoin h p _ h.top
  bot := ha
  mono := by
    intro q r hq hqr
    exact h.mono hq fun i hi hpi => hqr i (hi hpi)
  inter := by
    intro q r hq hr
    exact h.mono (h.inter hq hr) fun _ hi hpi => ⟨hi.1 hpi, hi.2 hpi⟩
  tail := fun k => below_adjoin h p _ (h.tail k)

def Decides (P : Family) : Prop := ∀ p, P p ∨ P (fun i => ¬p i)

/-- Each proper filter that leaves some set undecided can be strictly enlarged. -/
theorem advance (P : Family) :
    ∃ Q : Family, Below P Q ∧ (Proper P → Proper Q ∧ (Below Q P → Decides P)) := by
  by_cases hp : Proper P
  · by_cases hd : Decides P
    · exact ⟨P, .refl _, fun _ => ⟨hp, fun _ => hd⟩⟩
    · obtain ⟨p, h⟩ := Classical.not_forall.mp hd
      have hnp : ¬ P (fun i => ¬p i) := fun hn => h (.inr hn)
      refine ⟨adjoin P p, below_adjoin hp p, fun _ => ⟨proper_adjoin hp p hnp, ?_⟩⟩
      intro hb
      exact False.elim (h (.inl (hb p (adjoin_mem hp p))))
  · exact ⟨P, .refl _, fun h => False.elim (hp h)⟩

theorem exists_deciding : ∃ P : Family, Proper P ∧ Decides P := by
  let f : Family → Family := fun x => Classical.choose (advance x)
  have spec : ∀ x, Below x (f x) ∧
      (Proper x → Proper (f x) ∧ (Below (f x) x → Decides x)) :=
    fun x => Classical.choose_spec (advance x)
  have preserve : ∀ x, Built tails f x → Proper x := by
    intro x hx
    induction hx with
    | base => exact proper_tails
    | @step z _ ih => exact ((spec z).2 ih).1
    | limit s hn hc _ ih => exact proper_join s hn hc ih
  obtain ⟨P, hp, hle⟩ := fixed tails f (fun x => (spec x).1)
  have hv := preserve P hp
  exact ⟨P, hv, ((spec P).2 hv).2 hle⟩

end Filters

/-- Existence of a nonprincipal ultrafilter on the natural numbers. -/
theorem freeFilter_exists : Nonempty FreeFilter := by
  obtain ⟨P, h, hd⟩ := Filters.exists_deciding
  exact ⟨⟨P, h.top, h.bot, h.mono, h.inter, hd, h.tail⟩⟩

end ZFF
