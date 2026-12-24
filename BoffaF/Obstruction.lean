import Consistency
import BoffaF.Cardinals
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Find

/-!
# A conditional obstruction to the converse for Boffa–MacLane

This file concerns the theory with a global automorphism and a Scott shift.
The separate theory with the seven F axioms does not enter this argument.

* `fourColour` is a combinatorial theorem on ordinary finite colourings.
* `no_internal_refutation` works on a possibly nonstandard index order.
  It never invokes external well-foundedness of that order.
* `internal_consistency` uses the project's exact theory and tableau calculus.
  It requires `BoundedCoding`. This is an explicit interface for the remaining
  arithmetization and set constructions, not a claim that they have been done.
* `no_reverse_in_PA` also needs the indicated interpretation and second
  incompleteness hypotheses. It concerns proofs of a sentence, not its truth
  value in the standard natural numbers.
-/

namespace BoffaF.Obstruction

section Runs

variable {I C : Type} [LinearOrder I] [LinearOrder C]

/-- The fields needed from the order of the model's natural numbers. -/
structure Clock (I : Type) [LinearOrder I] where
  zero : I
  next : I → I
  advance : ∀ i, i < next i
  mono : Monotone next
  pred : ∀ i, i ≠ zero → ∃ k, next k = i
  parity : I → Bool
  flip : ∀ i, parity (next i) ≠ parity i

def First (P : I → Prop) (i : I) : Prop :=
  P i ∧ ∀ k, P k → i ≤ k

/-- `true` denotes a rising edge. In an adjacent-distinct trace every
other edge is falling. -/
def rising (T : Clock I) (a : I → C) (i : I) : Bool :=
  decide (a i < a (T.next i))

def Turn (T : Clock I) (a : I → C) (i : I) : Prop :=
  rising T a i ≠ rising T a T.zero

def four (T : Clock I) (a : I → C) (n : I) : Bool × Bool :=
  (rising T a T.zero, T.parity n)

/-- Only the indicated minimum principles are used on an internal trace. -/
structure BoundedTrace (T : Clock I) (a : I → C) : Prop where
  low : ∃ i, ∀ k, a i ≤ a k
  high : ∃ i, ∀ k, a k ≤ a i
  leastTurn : (∃ i, Turn T a i) → ∃ i, First (Turn T a) i

theorem first_turn {T : Clock I} {a : I → C} (h : BoundedTrace T a)
    (different : ∀ i, a i ≠ a (T.next i)) :
    ∃ i, First (Turn T a) i := by
  apply h.leastTurn
  obtain ⟨l, hl⟩ := h.low
  obtain ⟨u, hu⟩ := h.high
  have up : a l < a (T.next l) := lt_of_le_of_ne (hl _) (different l)
  have down : ¬ a u < a (T.next u) := not_lt_of_ge (hu _)
  by_cases e : rising T a T.zero = true
  · exact ⟨u, by unfold Turn; rw [e]; simp [rising, down]⟩
  · exact ⟨l, fun eq => e (eq.symm.trans (by simp [rising, up]))⟩

/-- Adjacent traces have different two-bit colours. If their initial
directions agree, the first turn in the longer trace is exactly one
step later. -/
theorem different_four {T : Clock I} {a b : I → C} {n m : I}
    (tail : ∀ i, a (T.next i) = b i)
    (ha : First (Turn T a) n) (hb : First (Turn T b) m) :
    four T a n ≠ four T b m := by
  intro same
  have init : rising T a T.zero = rising T b T.zero := congrArg Prod.fst same
  have hp : T.parity n = T.parity m := congrArg Prod.snd same
  have turn : ∀ i, Turn T a (T.next i) ↔ Turn T b i := by
    intro i
    unfold Turn
    rw [init]
    have ee : rising T a (T.next i) = rising T b i := by
      unfold rising
      rw [tail i, tail (T.next i)]
    rw [ee]
  have nz : n ≠ T.zero := by
    intro h
    exact ha.1 (congrArg (rising T a) h)
  have hn : n = T.next m := by
    apply le_antisymm (ha.2 _ ((turn m).2 hb.1))
    obtain ⟨k, hk⟩ := T.pred n nz
    have htk : Turn T a (T.next k) := hk.symm ▸ ha.1
    exact (T.mono (hb.2 k ((turn k).1 htk))).trans (le_of_eq hk)
  exact T.flip m ((congrArg T.parity hn.symm).trans hp)

def ordinary : Clock ℕ where
  zero := 0
  next := Nat.succ
  advance := Nat.lt_succ_self
  mono := fun _ _ h => Nat.succ_le_succ h
  pred := by
    intro n h
    cases n with
    | zero => exact False.elim (h rfl)
    | succ i => exact ⟨i, rfl⟩
  parity := fun i => decide (i % 2 = 0)
  flip := by
    intro i
    by_cases h : i % 2 = 0
    · have hn : Nat.succ i % 2 ≠ 0 := by omega
      simp [h, hn]
    · have hn : Nat.succ i % 2 = 0 := by omega
      simp [h, hn]

theorem ordinary_bounded {k : ℕ} (a : ℕ → Fin k) : BoundedTrace ordinary a := by
  classical
  let s := Finset.univ.filter (fun x : Fin k => ∃ i, a i = x)
  have mem : ∀ i, a i ∈ s := fun i =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, rfl⟩
  have ne : s.Nonempty := ⟨_, mem 0⟩
  have idx : ∀ x ∈ s, ∃ i, a i = x :=
    fun _ hx => (Finset.mem_filter.mp hx).2
  obtain ⟨l, hl⟩ := idx _ (s.min'_mem ne)
  obtain ⟨h, hh⟩ := idx _ (s.max'_mem ne)
  refine ⟨⟨l, ?_⟩, ⟨h, ?_⟩, ?_⟩
  · intro i
    rw [hl]
    exact s.min'_le _ (mem i)
  · intro i
    rw [hh]
    exact s.le_max' _ (mem i)
  · intro existsTurn
    exact ⟨Nat.find existsTurn, Nat.find_spec existsTurn,
      fun _ hk => Nat.find_min' existsTurn hk⟩

/-- A finite proper colouring of the directed graph of a function
yields a four-colouring using only the successive values along orbits. -/
theorem fourColour {V : Type} {k : ℕ} (f : V → V) (c : V → Fin k)
    (proper : ∀ v, c v ≠ c (f v)) :
    ∃ d : V → Bool × Bool, ∀ v, d v ≠ d (f v) := by
  classical
  let a : V → ℕ → Fin k := fun v n => c (f^[n] v)
  have diff : ∀ v i, a v i ≠ a v (ordinary.next i) := by
    intro v i
    change c (f^[i] v) ≠ c (f^[i+1] v)
    rw [Function.iterate_succ_apply']
    exact proper _
  have turns : ∀ v, ∃ i, First (Turn ordinary (a v)) i :=
    fun v => first_turn (ordinary_bounded _) (diff v)
  choose n hn using turns
  refine ⟨fun v => four ordinary (a v) (n v), ?_⟩
  intro v
  refine different_four ?_ (hn v) (hn (f v))
  intro i
  change c (f^[i+1] v) = c (f^[i] (f v))
  rw [Function.iterate_succ_apply]

end Runs

section Shift

variable {I V : Type} [LinearOrder I] {T : Clock I}

/-- The action on numbers need not be the identity. -/
structure ClockShift {I : Type} [LinearOrder I] (T : Clock I) where
  act : I → I
  onto : Function.Surjective act
  mono : Monotone act
  lt : ∀ i k, act i < act k ↔ i < k
  zero : act T.zero = T.zero
  next : ∀ i, act (T.next i) = T.next (act i)
  parity : ∀ i, T.parity (act i) = T.parity i

theorem first_fixed (J : ClockShift T) {P : I → Prop}
    (stable : ∀ i, P (J.act i) ↔ P i) {i : I} (first : First P i) :
    J.act i = i := by
  obtain ⟨k, hk⟩ := J.onto i
  have pk : P k := (stable k).1 (hk.symm ▸ first.1)
  exact le_antisymm ((J.mono (first.2 k pk)).trans (le_of_eq hk))
    (first.2 _ ((stable i).2 first.1))

/-- Only the orbit of the distinguished vertex is needed.
The intended endpoint is the internal cardinal class after i steps.
`none` means that the internal finite path does not exist. -/
structure Orbit {I : Type} [LinearOrder I] {T : Clock I} (J : ClockShift T)
    {V : Type} (root : V) (g : V → V) (edge : V → V → Prop) where
  path : I → Option V
  start : path T.zero = some root
  moves : ∀ i, path (T.next (J.act i)) = (path i).map g
  follows : ∀ i x y, path i = some x → path (T.next i) = some y → edge x y
  leastFailure : (∃ i, path i = none) → ∃ n, First (fun i => path i = none) n

variable {J : ClockShift T} {root : V} {g : V → V} {edge : V → V → Prop}

/-- Endpoint codes for a partial graph iteration, before specializing
to a distinguished vertex. Only minimization of two named predicates
is assumed. Requiring induction over *all* external subsets of I would
force standardness and would invalidate the intended application. -/
structure Paths {I : Type} [LinearOrder I] {T : Clock I} (J : ClockShift T)
    {V : Type} (g : V → V) (edge : V → V → Prop) where
  run : V → I → Option V
  start : ∀ v, run v T.zero = some v
  step : ∀ v i y, run v (T.next i) = some y ↔
    ∃ x, run v i = some x ∧ edge x y
  transport : ∀ v i, run (g v) (J.act i) = (run v i).map g
  leastFailure : ∀ v, (∃ i, run v i = none) →
    ∃ n, First (fun i => run v i = none) n
  leastMismatch : ∀ v w, (∃ i, run v (T.next i) ≠ run w i) →
    ∃ n, First (fun i => run v (T.next i) ≠ run w i) n

/-- Delete the first edge using the first possible point of disagreement. -/
theorem Paths.tail (P : Paths J g edge) {v w : V} (e : edge v w) :
    ∀ i, P.run v (T.next i) = P.run w i := by
  have impossible : ¬ ∃ i, P.run v (T.next i) ≠ P.run w i := by
    intro h
    obtain ⟨n, diff, minimal⟩ := P.leastMismatch v w h
    apply diff
    by_cases z : n = T.zero
    · rw [z, P.start w]
      exact (P.step v T.zero w).mpr ⟨v, P.start v, e⟩
    obtain ⟨k, hk⟩ := T.pred n z
    have eq : P.run v (T.next k) = P.run w k := by
      by_contra ne
      have lt : k < n := hk ▸ T.advance k
      exact (not_le_of_gt lt) (minimal k ne)
    rw [← hk]
    have agree : ∀ y, P.run v (T.next (T.next k)) = some y ↔
        P.run w (T.next k) = some y := by
      intro y
      rw [P.step v (T.next k) y, P.step w k y, eq]
    cases left : P.run v (T.next (T.next k)) with
    | some y => exact ((agree y).mp left).symm
    | none =>
      cases right : P.run w (T.next k) with
      | none => rfl
      | some y => exact left.symm.trans ((agree y).mpr right)
  intro i
  by_contra ne
  exact impossible ⟨i, ne⟩

def Paths.orbit (P : Paths J g edge) (v : V) (h : edge v (g v)) :
    Orbit J v g edge where
  path := P.run v
  start := P.start v
  moves := fun i => (P.tail h (J.act i)).trans (P.transport v i)
  follows := by
    intro i x y hx hy
    obtain ⟨z, hz, he⟩ := (P.step v i y).mp hy
    have eq : z = x := Option.some.inj (hz.symm.trans hx)
    exact eq ▸ he
  leastFailure := P.leastFailure v

/-- A least missing length would have to be the successor of its
automorphic image, contrary to invariance of parity. -/
theorem all_lengths (O : Orbit J root g edge) : ∀ i, ∃ x, O.path i = some x := by
  have existsAll : ¬ ∃ i, O.path i = none := by
    intro bad
    obtain ⟨n, hn, hleast⟩ := O.leastFailure bad
    have nz : n ≠ T.zero := by
      intro eq
      have atZero : O.path T.zero = none := eq ▸ hn
      rw [O.start] at atZero
      cases atZero
    have moveNone : ∀ i, O.path (T.next (J.act i)) = none ↔ O.path i = none := by
      intro i
      rw [O.moves]
      cases O.path i <;> simp
    obtain ⟨k, hk⟩ := T.pred n nz
    obtain ⟨u, hu⟩ := J.onto k
    have hm : T.next (J.act u) = n := (congrArg T.next hu).trans hk
    have fail : O.path u = none := (moveNone u).1 (hm.symm ▸ hn)
    have eq : T.next (J.act n) = n :=
      le_antisymm ((T.mono (J.mono (hleast u fail))).trans (le_of_eq hm))
        (hleast _ ((moveNone n).2 hn))
    exact T.flip (J.act n) ((congrArg T.parity eq).trans (J.parity n).symm)
  intro i
  cases hi : O.path i with
  | none => exact False.elim (existsAll ⟨i, hi⟩)
  | some x => exact ⟨x, rfl⟩

/-- Automorphic transport preserves both bits of the colour, even though
the index of the first turn can be nonstandard. -/
theorem transport_four {a b : I → I} (j : ClockShift T)
    (commute : ∀ i, b (j.act i) = j.act (a i))
    {n : I} (hn : First (Turn T a) n) :
    First (Turn T b) (j.act n) ∧ four T a n = four T b (j.act n) := by
  have dir : ∀ i, rising T b (j.act i) = rising T a i := by
    intro i
    unfold rising
    rw [← j.next, commute i, commute (T.next i)]
    simp only [j.lt]
  have init : rising T b T.zero = rising T a T.zero := by
    have h := dir T.zero
    rw [j.zero] at h
    exact h
  have turn : ∀ i, Turn T b (j.act i) ↔ Turn T a i := by
    intro i
    unfold Turn
    rw [init, dir i]
  constructor
  · refine ⟨(turn n).2 hn.1, ?_⟩
    intro k hk
    obtain ⟨u, rfl⟩ := j.onto k
    exact j.mono (hn.2 _ ((turn u).1 hk))
  · unfold four
    rw [init, j.parity]

/-- Remaining internal coding requirements. `p` is a TT* refutation
code. The bits are the truth values of its ambiguity instances, padded
off their index list. `shifted` interprets the type-raised sentences.
Only reachable vertices must support these tables. The applications
of bounded minimization are listed individually. -/
structure Tables {I V : Type} [LinearOrder I] {T : Clock I}
    {J : ClockShift T} {root : V} {g : V → V} {edge : V → V → Prop}
    (O : Orbit J root g edge) where
  refutesNF : I → Prop
  refutesTT : I → Prop
  specker : (∃ q, refutesNF q) → ∃ p, refutesTT p
  leastProof : (∃ p, refutesTT p) → ∃ p, First refutesTT p
  truth : I → V → I → Prop
  shifted : I → V → I → Prop
  code : I → V → I
  read : ∀ p x y, refutesTT p → code p x = code p y →
    ∀ k, truth p x k ↔ truth p y k
  tower : ∀ p i x y, refutesTT p → O.path i = some x →
    O.path (T.next i) = some y → edge x y →
    ∀ k, shifted p x k ↔ truth p y k
  sound : ∀ p i x, refutesTT p → O.path i = some x →
    (∀ k, truth p x k ↔ shifted p x k) → False
  natural : ∀ p i x, refutesTT p → O.path i = some x →
    code (J.act p) (g x) = J.act (code p x)
  finiteRange : ∀ p (w : I → V), refutesTT p → (∀ i, O.path i = some (w i)) →
    BoundedTrace T (fun i => code p (w i))

/-- The argument uses two traces along the same orbit. Properness comes
from finite proof soundness. Equivariance makes their four-colours agree,
contradicting the exact tail calculation. -/
theorem no_internal_refutation {O : Orbit J root g edge} (A : Tables O)
    (stable : ∀ p, A.refutesTT (J.act p) ↔ A.refutesTT p) :
    ¬ ∃ q, A.refutesNF q := by
  classical
  intro bad
  obtain ⟨p, hp⟩ := A.leastProof (A.specker bad)
  have fixed : J.act p = p := first_fixed J stable hp
  choose w hw using all_lengths O
  let a : I → I := fun i => A.code p (w i)
  let b : I → I := fun i => a (T.next i)
  have diff : ∀ i, a i ≠ a (T.next i) := by
    intro i eq
    have edgeAt := O.follows i _ _ (hw i) (hw (T.next i))
    have raised := A.tower p i _ _ hp.1 (hw i) (hw (T.next i)) edgeAt
    exact A.sound p i _ hp.1 (hw i) (fun k =>
      (A.read p (w i) (w (T.next i)) hp.1 eq k).trans (raised k).symm)
  have equiv : ∀ i, b (J.act i) = J.act (a i) := by
    intro i
    have hx : w (T.next (J.act i)) = g (w i) := by
      apply Option.some.inj
      rw [← hw, O.moves, hw i] <;> rfl
    have h := A.natural p i (w i) hp.1 (hw i)
    rw [fixed] at h
    change A.code p (w (T.next (J.act i))) = J.act (A.code p (w i))
    rw [hx]
    exact h
  obtain ⟨n, hn⟩ := first_turn (A.finiteRange p w hp.1 hw) diff
  obtain ⟨hm, heq⟩ := transport_four (a := a) (b := b) J equiv hn
  exact different_four (a := a) (b := b) (fun _ => rfl) hn hm heq

end Shift

section Arithmetic

open FirstOrder Language
open StrictHomogeneity StrictHomogeneity.DefinableMaps StrictHomogeneity.MacLane
open StrictHomogeneity.ExactFO

abbrev BLang := StrictHomogeneity.ExactFO.lang Empty
abbrev B : BLang.Theory := StrictHomogeneity.MacLane.boffa
abbrev BM := Theory.ModelType.{0,0,0} B
abbrev MemB (D : BM) : D → D → Prop := rel (C := Empty) D

/-- Derivability by refutation in the same finite calculus as Consistency.lean. -/
def ProvesB (σ : BLang.Sentence) : Prop :=
  Ground.Derivation (B ∪ {σ.not}) []

theorem proves_iff_models (σ : BLang.Sentence) :
    ProvesB σ ↔ ∀ D : BM, D ⊨ σ := by
  letI : Countable BLang.Symbols := StrictHomogeneity.MacLane.source_countable
  have q : (B ⊨ᵇ σ) ↔ ∀ D : BM, D ⊨ σ := Theory.models_sentence_iff
  rw [← q, Theory.models_iff_not_satisfiable]
  constructor
  · intro proof sat
    exact Ground.soundness sat proof
  · intro h
    by_contra hp
    exact h (Ground.completeness (T := B ∪ {σ.not}) hp)

/-- Bring out the actual shift and Scott witnesses of *this very model*.
Using only `boffa_iff` to obtain some other model would lose the
interpretation of the consistency sentence in the original model. -/
theorem model_shift (D : BM) :
    ∃ (h : BaseProperties (MemB D)) (j : D ≃ D),
      (⇑j) = shift (C := Empty) D ∧
      (∀ x y, MemB D (j x) (j y) ↔ MemB D x y) ∧
      ScottShift h.pair (LowerRank (MemB D)) j := by
  have realizes {φ : BLang.Sentence} (ha : φ ∈ B) : D ⊨ φ :=
    Theory.realize_sentence_of_mem B ha
  have hb : BaseProperties (MemB D) :=
    (eval_base (MemB D)).mp (fun φ h =>
      (eval_pure φ).1 (realizes (Or.inl ⟨φ, h, rfl⟩)))
  let j : D ≃ D := Equiv.ofBijective (shift (C := Empty) D)
    (Source.eval_bijectiveAx.mp (realizes (Or.inr (by simp))))
  refine ⟨hb, j, rfl, ?_, ?_⟩
  · exact fun x y =>
      (Source.eval_automorphismAx.mp (realizes (Or.inr (by simp))) x y).symm
  · exact (cardinal_iff D hb.pair hb.ext j rfl).mp (realizes (Or.inr (by simp)))

/-- A coding must relate the designated *object-language* sentence to
the internal predicate for NF refutations. No identification of internal
lengths with Lean natural numbers is part of the interface. -/
inductive HasCoding {V : Type} (root : V) (g : V → V) (edge : V → V → Prop)
    (valid : Prop) : Prop where
  | intro {I : Type} [LinearOrder I] {T : Clock I} {J : ClockShift T}
      (P : Paths J g edge)
      (tables : ∀ h : edge root (g root), ∃ A : Tables (P.orbit root h),
        (∀ p, A.refutesTT (J.act p) ↔ A.refutesTT p) ∧
        (valid ↔ ¬ ∃ n, A.refutesNF n)) :
      HasCoding root g edge valid

theorem HasCoding.validity {V : Type} {root : V} {g : V → V}
    {edge : V → V → Prop} {valid : Prop} (h : HasCoding root g edge valid)
    (start : edge root (g root)) :
    valid := by
  cases h with
  | intro P tables =>
    obtain ⟨A, stable, decode⟩ := tables start
    exact decode.mpr (no_internal_refutation A stable)

/-- A single pure formula, with the choice of Gödel predicates explicit. -/
def consistencySentence (number refutation : Fml Empty 1) : BLang.Sentence :=
  ExactFO.pure (C := Empty) (.all (.imp number refutation.neg))

def holdsAt (D : BM) (φ : Fml Empty 1) (x : D) : Prop :=
  φ.eval (MemB D) Empty.elim (Fin.snoc Fin.elim0 x)

theorem holdsAt_auto (D : BM) (j : D ≃ D)
    (hj : ∀ x y, MemB D (j x) (j y) ↔ MemB D x y)
    (φ : Fml Empty 1) (x : D) :
    holdsAt D φ (j x) ↔ holdsAt D φ x := by
  let e : Empty → D := Empty.elim
  let w : Fin 1 → D := Fin.snoc Fin.elim0 x
  have h := eval_auto j hj (φ.mapConsts e) w
  have he : (⇑j) ∘ e = e := by funext q; exact Empty.elim q
  have hw : (⇑j) ∘ w = Fin.snoc (Fin.elim0 : Fin 0 → D) (j x) := by
    funext i
    fin_cases i
    rfl
  rw [Fml.eval_mapConsts, Fml.eval_mapConsts, he, hw, Function.id_comp] at h
  exact h

/-- Instantiate the abstract decoder from formulas in the source language.
The equivalence must cover *every* object satisfying the number predicate,
including nonstandard proof codes. Stability of TT* refutations follows
from purity of the formula and equivariance of the encoding. -/
theorem HasCoding.of_formulas {V I : Type} [LinearOrder I]
    {T : Clock I} {J : ClockShift T} {root : V} {g : V → V}
    {edge : V → V → Prop} (P : Paths J g edge)
    (D : BM) (j : D ≃ D) (hj : ∀ x y, MemB D (j x) (j y) ↔ MemB D x y)
    (number nf tt : Fml Empty 1) (e : I ≃ {x : D // holdsAt D number x})
    (action : ∀ i, (e (J.act i)).val = j (e i).val)
    (tables : ∀ h : edge root (g root), ∃ A : Tables (P.orbit root h),
      (∀ i, A.refutesNF i ↔ holdsAt D nf (e i).val) ∧
      (∀ i, A.refutesTT i ↔ holdsAt D tt (e i).val)) :
    HasCoding root g edge (D ⊨ consistencySentence number nf) := by
  refine .intro P ?_
  intro start
  obtain ⟨A, readNF, readTT⟩ := tables start
  refine ⟨A, ?_, ?_⟩
  · intro i
    rw [readTT (J.act i), readTT i, action i]
    exact holdsAt_auto D j hj tt _
  · rw [consistencySentence, eval_pure]
    change (∀ x : D, holdsAt D number x → ¬ holdsAt D nf x) ↔
      ¬ ∃ n, A.refutesNF n
    constructor
    · rintro h ⟨n, hn⟩
      exact h _ (e n).property ((readNF n).mp hn)
    · intro h x hx bad
      obtain ⟨n, hn⟩ := e.surjective ⟨x, hx⟩
      apply h
      refine ⟨n, (readNF n).mpr ?_⟩
      rw [hn]
      exact bad

/-- The outstanding internalization task, stated over each source model.
The class of the Scott representative, the action on classes, and the
power-set edge are fixed before the coding is supplied. -/
def BoundedCoding (σ : BLang.Sentence) : Prop :=
  ∀ (D : BM) (h : BaseProperties (MemB D)) (j : D ≃ D),
    (⇑j) = shift (C := Empty) D →
    (∀ x y, MemB D (j x) (j y) ↔ MemB D x y) →
    ∀ (a r : D), RankOf (MemB D) a r → j r = r → (∃ x, MemB D x a) →
    HasCoding (cardAt h r a) (fun X => j '' X) (powerEdge h r) (D ⊨ σ)

/-- The consistency sentence is a parameter. Applying this theorem to an
arithmetization of Con(NF) requires constructing its `BoundedCoding`. -/
theorem internal_consistency (σ : BLang.Sentence) (coding : BoundedCoding σ) :
    ProvesB σ := by
  apply (proves_iff_models σ).2
  intro D
  obtain ⟨h, j, hj0, hj, hs⟩ := model_shift D
  obtain ⟨a, p, r, ha, hr, hn, hp, he⟩ := fixed_bound h j hj hs
  have start := first_edge h j hj a p r ha hr hp he
  exact (coding D h j hj0 hj a r ha hr hn).validity start

/-- Derivability conditions for an arithmetized proof predicate, together
with a fixed point for its negation. The diagonal and derivability facts
must be supplied for the chosen numbering. The unprovability of β is *not*
a field. Here β is intended to express Con(B). -/
structure DiagonalData (β : BLang.Sentence) where
  box : BLang.Sentence → BLang.Sentence
  diag : BLang.Sentence
  fixed : ∀ D : BM, (D ⊨ diag) ↔ ¬ (D ⊨ box diag)
  consistency : ∀ D : BM, (D ⊨ β) → ¬ (D ⊨ box (.falsum))
  necessitate : ∀ φ, ProvesB φ → ProvesB (box φ)
  distribute : ∀ (φ ψ : BLang.Sentence) (D : BM),
    (D ⊨ box (φ.imp ψ)) → (D ⊨ box φ) → D ⊨ box ψ
  introspect : ∀ (φ : BLang.Sentence) (D : BM),
    (D ⊨ box φ) → D ⊨ box (box φ)

/-- The Gödel argument derived from its explicit hypotheses. -/
theorem second_incompleteness {β : BLang.Sentence} (G : DiagonalData β)
    (consistent : Ground.Consistent B) : ¬ ProvesB β := by
  intro conProof
  let bot : BLang.Sentence := .falsum
  let negBox : BLang.Sentence := (G.box G.diag).imp bot
  have diagImp : ProvesB (G.diag.imp negBox) := by
    apply (proves_iff_models _).2
    intro D
    change (D ⊨ G.diag) → (D ⊨ G.box G.diag) → False
    exact (G.fixed D).mp
  have boxed := (proves_iff_models _).1 (G.necessitate _ diagImp)
  have proofDiag : ProvesB G.diag := by
    apply (proves_iff_models _).2
    intro D
    apply (G.fixed D).mpr
    intro h
    have hn := G.distribute G.diag negBox D (boxed D) h
    have bad := G.distribute (G.box G.diag) bot D hn (G.introspect G.diag D h)
    exact G.consistency D ((proves_iff_models _).1 conProof D) bad
  obtain ⟨D⟩ := StrictHomogeneity.MacLane.source_consistency_iff.mp consistent
  exact (G.fixed D).mp ((proves_iff_models _).1 proofDiag D)
    ((proves_iff_models _).1 (G.necessitate _ proofDiag) D)

/-- The obstruction to a reverse implication provable in B. -/
theorem no_reverse_in_B {σ β : BLang.Sentence}
    (coding : BoundedCoding σ) (G : DiagonalData β)
    (consistent : Ground.Consistent B) :
    ¬ ProvesB (σ.imp β) := by
  intro reverseProof
  have nf := internal_consistency σ coding
  apply second_incompleteness G consistent
  apply (proves_iff_models β).2
  intro D
  have imp := (proves_iff_models _).1 reverseProof D
  change (D ⊨ σ) → D ⊨ β at imp
  exact imp ((proves_iff_models _).1 nf D)

/-- Parametric in the arithmetic language and presentation of PA.
The two interpretation hypotheses require proof transport and identification
of the translated reverse consistency sentence. A material implication in
the external metatheory is not a proof in PA. -/
theorem no_reverse_in_PA {σ β : BLang.Sentence}
    (coding : BoundedCoding σ) (G : DiagonalData β)
    (consistent : Ground.Consistent B)
    {L : Language.{0,0}} (PA : L.Theory) (interpret : L.Sentence → BLang.Sentence)
    (transport : ∀ φ : L.Sentence, Ground.Derivation (PA ∪ {φ.not}) [] →
      ProvesB (interpret φ))
    (reverseSentence : L.Sentence)
    (meaning : interpret reverseSentence = σ.imp β) :
    ¬ Ground.Derivation (PA ∪ {reverseSentence.not}) [] := by
  intro hp
  have q := transport reverseSentence hp
  rw [meaning] at q
  exact no_reverse_in_B coding G consistent q

end Arithmetic

end BoffaF.Obstruction
