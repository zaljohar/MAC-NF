import PAProof.Rules

/-!
# Formulas and refutations

Formulas are codes with de Bruijn indices. A node is a formula with a list of
parameters for its free variables. A branch is a list of signed nodes. The
rules are those of signed tableaux with cut.
-/

namespace PAProof

/-! ## The rules -/
namespace Ex
def bot : Ex := .p (.n 0) (.n 0)
/-- The atom x_i = x_j -/
def eqv (i j : Ex) : Ex := .p (.n 1) (.p i j)
/-- The atom x_i ∈ x_j -/
def mem (i j : Ex) : Ex := .p (.n 2) (.p i j)
def imp (a b : Ex) : Ex := .p (.n 3) (.p a b)
def all (a : Ex) : Ex := .p (.n 4) a
def nil : Ex := .n 0
def cons (x l : Ex) : Ex := .p x l
/-- The formula a with parameters e is true (false). -/
def yes (a e : Ex) : Ex := .p (.p a e) (.n 1)
def no (a e : Ex) : Ex := .p (.p a e) (.n 0)
/-- Entry i of the list e is c. -/
def isAt (e i c : Ex) : Ex := .p (.n 0) (.p e (.p i c))
/-- x occurs in the branch g. -/
def on (x g : Ex) : Ex := .p (.n 1) (.p x g)
/-- The branch g can be closed. -/
def ref (g : Ex) : Ex := .p (.n 2) g
/-- a is an axiom. -/
def axm (a : Ex) : Ex := .p (.n 3) a
/-- a is a formula. -/
def fm (a : Ex) : Ex := .p (.n 6) a
end Ex
open Ex

abbrev X (i : ℕ) : Ex := .v i

/-- Lists, branches and the rules for closing a branch. -/
def core : List Rl := [
  -- entries of a list; outside the list the entry is 0
  ⟨isAt nil (X 0) (.n 0), [], []⟩,
  ⟨isAt (cons (X 0) (X 1)) (.n 0) (X 0), [], []⟩,
  ⟨isAt (cons (X 0) (X 1)) (.s (X 2)) (X 3), [isAt (X 1) (X 2) (X 3)], []⟩,
  -- occurrence in a branch
  ⟨on (X 0) (cons (X 0) (X 1)), [], []⟩,
  ⟨on (X 0) (cons (X 2) (X 1)), [on (X 0) (X 1)], []⟩,
  -- closed branches
  ⟨ref (X 0), [on (yes bot (X 1)) (X 0)], []⟩,
  ⟨ref (X 0), [on (yes (X 1) (X 2)) (X 0), on (no (X 1) (X 2)) (X 0)], []⟩,
  -- cut
  ⟨ref (X 0), [fm (X 1), ref (cons (yes (X 1) (X 2)) (X 0)), ref (cons (no (X 1) (X 2)) (X 0))], []⟩,
  -- implication
  ⟨ref (X 0), [on (yes (imp (X 1) (X 2)) (X 3)) (X 0), ref (cons (no (X 1) (X 3)) (X 0)),
    ref (cons (yes (X 2) (X 3)) (X 0))], []⟩,
  ⟨ref (X 0), [on (no (imp (X 1) (X 2)) (X 3)) (X 0),
    ref (cons (yes (X 1) (X 3)) (cons (no (X 2) (X 3)) (X 0)))], []⟩,
  -- universal quantifier: any parameter; a new parameter
  ⟨ref (X 0), [on (yes (all (X 1)) (X 2)) (X 0), ref (cons (yes (X 1) (cons (X 3) (X 2))) (X 0))], []⟩,
  ⟨ref (X 0), [on (no (all (X 1)) (X 2)) (X 0), ref (cons (no (X 1) (cons (X 3) (X 2))) (X 0))],
    [(X 0, X 3)]⟩,
  -- atoms depend only on the two parameters (four rules)
  ⟨ref (X 0), [on (yes (eqv (X 1) (X 2)) (X 3)) (X 0), isAt (X 3) (X 1) (X 4), isAt (X 3) (X 2) (X 5),
    ref (cons (yes (eqv (.n 0) (.n 1)) (cons (X 4) (cons (X 5) nil))) (X 0))], []⟩,
  ⟨ref (X 0), [on (no (eqv (X 1) (X 2)) (X 3)) (X 0), isAt (X 3) (X 1) (X 4), isAt (X 3) (X 2) (X 5),
    ref (cons (no (eqv (.n 0) (.n 1)) (cons (X 4) (cons (X 5) nil))) (X 0))], []⟩,
  ⟨ref (X 0), [on (yes (mem (X 1) (X 2)) (X 3)) (X 0), isAt (X 3) (X 1) (X 4), isAt (X 3) (X 2) (X 5),
    ref (cons (yes (mem (.n 0) (.n 1)) (cons (X 4) (cons (X 5) nil))) (X 0))], []⟩,
  ⟨ref (X 0), [on (no (mem (X 1) (X 2)) (X 3)) (X 0), isAt (X 3) (X 1) (X 4), isAt (X 3) (X 2) (X 5),
    ref (cons (no (mem (.n 0) (.n 1)) (cons (X 4) (cons (X 5) nil))) (X 0))], []⟩,
  -- equality
  ⟨ref (X 0), [ref (cons (yes (eqv (.n 0) (.n 1)) (cons (X 1) (cons (X 1) nil))) (X 0))], []⟩,
  ⟨ref (X 0), [on (yes (eqv (.n 0) (.n 1)) (cons (X 1) (cons (X 2) nil))) (X 0),
    on (yes (eqv (.n 0) (.n 1)) (cons (X 1) (cons (X 3) nil))) (X 0),
    ref (cons (yes (eqv (.n 0) (.n 1)) (cons (X 2) (cons (X 3) nil))) (X 0))], []⟩,
  ⟨ref (X 0), [on (yes (eqv (.n 0) (.n 1)) (cons (X 1) (cons (X 2) nil))) (X 0),
    on (yes (eqv (.n 0) (.n 1)) (cons (X 3) (cons (X 4) nil))) (X 0),
    on (yes (mem (.n 0) (.n 1)) (cons (X 1) (cons (X 3) nil))) (X 0),
    ref (cons (yes (mem (.n 0) (.n 1)) (cons (X 2) (cons (X 4) nil))) (X 0))], []⟩,
  -- axioms, with any parameters
  ⟨ref (X 0), [axm (X 1), ref (cons (yes (X 1) (X 2)) (X 0))], []⟩]

theorem core_ok : ∀ r ∈ core, r.ok = true := by decide

/-! ## Reading in a model of PA -/
variable [G : Gnd]
def tg (k : ℕ) (x : N) : N := pr (nm k) x
def Bot : N := tg 0 0
def At (r : ℕ) (i j : N) : N := tg r (pr i j)
def Imp (a b : N) : N := tg 3 (pr a b)
def All (a : N) : N := tg 4 a
def yes (a e : N) : N := pr (pr a e) (nm 1)
def no (a e : N) : N := pr (pr a e) 0
def two (c d : N) : N := pr c (pr d 0)

/-- The base facts: F holds of the formulas in use, T of the axioms. -/
def Bs (F T : N → Prop) (x : N) : Prop := (∃ a, F a ∧ x = tg 6 a) ∨ ∃ a, T a ∧ x = tg 3 a
def Ref (F T : N → Prop) (g : N) : Prop := Der (Bs F T) core (tg 2 g)
/-- No refutation from T with formulas in F. -/
def Con (F T : N → Prop) : Prop := ¬ Ref F T 0

theorem nm_inj {i j : ℕ} (h : nm i = nm j) : i = j := by
  rcases lt_trichotomy i j with l | l | l
  · exact absurd h (nm_lt l).ne
  · exact l
  · exact absurd h (nm_lt l).ne'
theorem nm0 : nm 0 = 0 := rfl
theorem nm1 : nm 1 = 1 := nm_one
theorem tg_inj {i j : ℕ} {x y : N} : tg i x = tg j y ↔ i = j ∧ x = y :=
  ⟨fun h => ⟨nm_inj (pr_inj h).1, (pr_inj h).2⟩, by rintro ⟨rfl, rfl⟩; rfl⟩
theorem pr_iff {x y x' y' : N} : pr x y = pr x' y' ↔ x = x' ∧ y = y' :=
  ⟨pr_inj, by rintro ⟨rfl, rfl⟩; rfl⟩

variable {F T : N → Prop}
@[pdf] theorem Df.tg' {X : Type} [Cd X] {k : ℕ} {f : X → N} (h : Df f) : Df fun x => tg k (f x) :=
  by unfold tg; pdf
@[pdf] theorem Df.At' {X : Type} [Cd X] {k : ℕ} {f g : X → N} (h : Df f) (h' : Df g) :
    Df fun x => At k (f x) (g x) := by unfold At; pdf
@[pdf] theorem Df.Imp' {X : Type} [Cd X] {f g : X → N} (h : Df f) (h' : Df g) :
    Df fun x => Imp (f x) (g x) := by unfold Imp; pdf
@[pdf] theorem Df.All' {X : Type} [Cd X] {f : X → N} (h : Df f) : Df fun x => All (f x) := by unfold All; pdf
@[pdf] theorem Df.yes' {X : Type} [Cd X] {f g : X → N} (h : Df f) (h' : Df g) :
    Df fun x => yes (f x) (g x) := by unfold yes; pdf
@[pdf] theorem Df.no' {X : Type} [Cd X] {f g : X → N} (h : Df f) (h' : Df g) :
    Df fun x => no (f x) (g x) := by unfold no; pdf
@[pdf] theorem Df.two' {X : Type} [Cd X] {f g : X → N} (h : Df f) (h' : Df g) :
    Df fun x => two (f x) (g x) := by unfold two; pdf

section rules
def AllL {α : Type} (P : α → Prop) : List α → Prop
  | [] => True
  | a :: l => P a ∧ AllL P l
theorem AllL.mem {α : Type} {P : α → Prop} : ∀ {l : List α}, AllL P l → ∀ a ∈ l, P a
  | [], _, _, h => absurd h (by simp)
  | _ :: _, ⟨h, k⟩, a, m => by
    rcases List.mem_cons.mp m with rfl | m
    · exact h
    · exact k.mem a m
theorem AllL.of {α : Type} {P : α → Prop} : ∀ {l : List α}, (∀ a ∈ l, P a) → AllL P l
  | [], _ => trivial
  | a :: _, h => ⟨h a (by simp), AllL.of fun b hb => h b (by simp [hb])⟩
/-- Use rule number k of `core` with the given values of the variables. -/
theorem core_rule (k : ℕ) (hk : k < core.length) (w : ℕ → N) {x : N} (e : (core[k]).head.val w = x)
    (hp : AllL (fun p => Der (Bs F T) core (p.val w)) (core[k]).prem)
    (hg : AllL (fun g => g.1.val w < g.2.val w) (core[k]).less) : Der (Bs F T) core x :=
  Der.rule (List.getElem_mem hk) w e hp.mem hg.mem
def vl (l : List N) (i : ℕ) : N := l.getD i 0

variable (hF : Dp F) (hT : Dp T)
include hF hT
theorem dDer : Dp (Der (Bs F T) core) := Dp.der core_ok (by unfold Bs; pdf)
theorem dRef : Dp (Ref F T) := by
  have := dDer hF hT; unfold Ref; pdf

theorem d_at {e i : N} (he : Lp e i) :
    Der (Bs F T) core (tg 0 (pr e (pr i (look e i)))) := by
  have dD := dDer hF hT
  refine lind (P := fun e => ∀ i, Lp e i → Der (Bs F T) core (tg 0 (pr e (pr i (look e i))))) (by pdf) ?_ ?_ e i he
  · intro z h i k
    obtain rfl : z = 0 := by
      have := k 0 (zero_le' i); rw [drop_z] at this; exact this.resolve_right h
    rw [look_nil]
    exact core_rule 0 (by decide) (vl [i]) rfl trivial trivial
  · intro x l ih i k
    rcases cases i with rfl | ⟨i, rfl⟩
    · rw [look_z]; exact core_rule 1 (by decide) (vl [x, l]) rfl trivial trivial
    · rw [look_S]; exact core_rule 2 (by decide) (vl [x, l, i, look l i]) rfl (And.intro (ih i (lp_S.mp k)) trivial) trivial
theorem d_on {x g : N} (h : Mem x g) : Der (Bs F T) core (tg 1 (pr x g)) := by
  have dD := dDer hF hT
  refine lind (P := fun g => Mem x g → Der (Bs F T) core (tg 1 (pr x g))) (by pdf) ?_ ?_ g h
  · rintro z hz ⟨i, t, h⟩
    rcases cases i with rfl | ⟨i, rfl⟩
    · rw [drop_z] at h; exact (hz ⟨_, _, h⟩).elim
    · have : drop z (i+1) = 0 := PAProof.ind (P := fun i => drop z (i+1) = 0) (by pdf)
        (by rw [drop_S, drop_z, tl, unp_not hz]) (fun i h => by rw [drop_S, h, tl_nil]) i
      exact (pr_ne x t (h.symm.trans this)).elim
  · intro y l ih h
    rcases (mem_cons _ _ _).mp h with rfl | h
    · exact core_rule 3 (by decide) (vl [x, l]) rfl trivial trivial
    · exact core_rule 4 (by decide) (vl [x, l, y]) rfl (And.intro (ih h) trivial) trivial

variable {g a b e c d c' d' i j : N}
/-! The rules as closure properties of Ref. -/
theorem Ref.bot (h : Mem (yes Bot e) g) : Ref F T g :=
  core_rule 5 (by decide) (vl [g, e]) rfl (And.intro (d_on hF hT h) trivial) trivial
theorem Ref.close (h : Mem (yes a e) g) (h' : Mem (no a e) g) : Ref F T g :=
  core_rule 6 (by decide) (vl [g, a, e]) rfl (And.intro (d_on hF hT h) (And.intro (d_on hF hT h') trivial)) trivial
omit hF hT in
theorem Ref.cut (h : F a) (h1 : Ref F T (pr (yes a e) g)) (h2 : Ref F T (pr (no a e) g)) : Ref F T g :=
  core_rule 7 (by decide) (vl [g, a, e]) rfl
    (And.intro (Der.base (.inl ⟨a, h, rfl⟩)) (And.intro h1 (And.intro h2 trivial))) trivial
theorem Ref.impY (h : Mem (yes (Imp a b) e) g) (h1 : Ref F T (pr (no a e) g)) (h2 : Ref F T (pr (yes b e) g)) :
    Ref F T g :=
  core_rule 8 (by decide) (vl [g, a, b, e]) rfl (And.intro (d_on hF hT h) (And.intro h1 (And.intro h2 trivial))) trivial
theorem Ref.impN (h : Mem (no (Imp a b) e) g) (h1 : Ref F T (pr (yes a e) (pr (no b e) g))) : Ref F T g :=
  core_rule 9 (by decide) (vl [g, a, b, e]) rfl (And.intro (d_on hF hT h) (And.intro h1 trivial)) trivial
theorem Ref.allY (h : Mem (yes (All a) e) g) (h1 : Ref F T (pr (yes a (pr c e)) g)) : Ref F T g :=
  core_rule 10 (by decide) (vl [g, a, e, c]) rfl (And.intro (d_on hF hT h) (And.intro h1 trivial)) trivial
theorem Ref.allN (h : Mem (no (All a) e) g) (hc : g < c) (h1 : Ref F T (pr (no a (pr c e)) g)) : Ref F T g :=
  core_rule 11 (by decide) (vl [g, a, e, c]) rfl (And.intro (d_on hF hT h) (And.intro h1 trivial))
    (And.intro hc trivial)
theorem Ref.eqY (hi : Lp e i) (hj : Lp e j) (h : Mem (yes (At 1 i j) e) g)
    (h1 : Ref F T (pr (yes (At 1 0 (nm 1)) (two (look e i) (look e j))) g)) : Ref F T g :=
  core_rule 12 (by decide) (vl [g, i, j, e, look e i, look e j]) rfl (And.intro (d_on hF hT h)
    (And.intro (d_at hF hT hi) (And.intro (d_at hF hT hj) (And.intro h1 trivial)))) trivial
theorem Ref.eqN (hi : Lp e i) (hj : Lp e j) (h : Mem (no (At 1 i j) e) g)
    (h1 : Ref F T (pr (no (At 1 0 (nm 1)) (two (look e i) (look e j))) g)) : Ref F T g :=
  core_rule 13 (by decide) (vl [g, i, j, e, look e i, look e j]) rfl (And.intro (d_on hF hT h)
    (And.intro (d_at hF hT hi) (And.intro (d_at hF hT hj) (And.intro h1 trivial)))) trivial
theorem Ref.memY (hi : Lp e i) (hj : Lp e j) (h : Mem (yes (At 2 i j) e) g)
    (h1 : Ref F T (pr (yes (At 2 0 (nm 1)) (two (look e i) (look e j))) g)) : Ref F T g :=
  core_rule 14 (by decide) (vl [g, i, j, e, look e i, look e j]) rfl (And.intro (d_on hF hT h)
    (And.intro (d_at hF hT hi) (And.intro (d_at hF hT hj) (And.intro h1 trivial)))) trivial
theorem Ref.memN (hi : Lp e i) (hj : Lp e j) (h : Mem (no (At 2 i j) e) g)
    (h1 : Ref F T (pr (no (At 2 0 (nm 1)) (two (look e i) (look e j))) g)) : Ref F T g :=
  core_rule 15 (by decide) (vl [g, i, j, e, look e i, look e j]) rfl (And.intro (d_on hF hT h)
    (And.intro (d_at hF hT hi) (And.intro (d_at hF hT hj) (And.intro h1 trivial)))) trivial
omit hF hT in
theorem Ref.refl (h1 : Ref F T (pr (yes (At 1 0 (nm 1)) (two c c)) g)) : Ref F T g :=
  core_rule 16 (by decide) (vl [g, c]) rfl (And.intro h1 trivial) trivial
theorem Ref.eqE (h : Mem (yes (At 1 0 (nm 1)) (two c d)) g) (h' : Mem (yes (At 1 0 (nm 1)) (two c d')) g)
    (h1 : Ref F T (pr (yes (At 1 0 (nm 1)) (two d d')) g)) : Ref F T g :=
  core_rule 17 (by decide) (vl [g, c, d, d']) rfl (And.intro (d_on hF hT h) (And.intro (d_on hF hT h')
    (And.intro h1 trivial))) trivial
theorem Ref.eqM (h : Mem (yes (At 1 0 (nm 1)) (two c d)) g) (h' : Mem (yes (At 1 0 (nm 1)) (two c' d')) g)
    (k : Mem (yes (At 2 0 (nm 1)) (two c c')) g)
    (h1 : Ref F T (pr (yes (At 2 0 (nm 1)) (two d d')) g)) : Ref F T g :=
  core_rule 18 (by decide) (vl [g, c, d, c', d']) rfl (And.intro (d_on hF hT h) (And.intro (d_on hF hT h')
    (And.intro (d_on hF hT k) (And.intro h1 trivial)))) trivial
omit hF hT in
theorem Ref.ax (h : T a) (h1 : Ref F T (pr (yes a e) g)) : Ref F T g :=
  core_rule 19 (by decide) (vl [g, a, e]) rfl
    (And.intro (Der.base (.inr ⟨a, h, rfl⟩)) (And.intro h1 trivial)) trivial

set_option maxHeartbeats 600000 in
/-- Induction on refutations. -/
theorem Ref.ind {P : N → Prop} (hP : Dp P)
    (bot : ∀ g e, Mem (yes Bot e) g → P g)
    (close : ∀ g a e, Mem (yes a e) g → Mem (no a e) g → P g)
    (cut : ∀ g a e, F a → P (pr (yes a e) g) → P (pr (no a e) g) → P g)
    (impY : ∀ g a b e, Mem (yes (Imp a b) e) g → P (pr (no a e) g) → P (pr (yes b e) g) → P g)
    (impN : ∀ g a b e, Mem (no (Imp a b) e) g → P (pr (yes a e) (pr (no b e) g)) → P g)
    (allY : ∀ g a e c, Mem (yes (All a) e) g → P (pr (yes a (pr c e)) g) → P g)
    (allN : ∀ g a e c, Mem (no (All a) e) g → g < c → P (pr (no a (pr c e)) g) → P g)
    (atY : ∀ g i j e, ∀ r, r = 1 ∨ r = 2 → Lp e i → Lp e j → Mem (yes (At r i j) e) g →
      P (pr (yes (At r 0 (nm 1)) (two (look e i) (look e j))) g) → P g)
    (atN : ∀ g i j e, ∀ r, r = 1 ∨ r = 2 → Lp e i → Lp e j → Mem (no (At r i j) e) g →
      P (pr (no (At r 0 (nm 1)) (two (look e i) (look e j))) g) → P g)
    (refl : ∀ g c, P (pr (yes (At 1 0 (nm 1)) (two c c)) g) → P g)
    (eqE : ∀ g c d d', Mem (yes (At 1 0 (nm 1)) (two c d)) g → Mem (yes (At 1 0 (nm 1)) (two c d')) g →
      P (pr (yes (At 1 0 (nm 1)) (two d d')) g) → P g)
    (eqM : ∀ g c d c' d', Mem (yes (At 1 0 (nm 1)) (two c d)) g → Mem (yes (At 1 0 (nm 1)) (two c' d')) g →
      Mem (yes (At 2 0 (nm 1)) (two c c')) g → P (pr (yes (At 2 0 (nm 1)) (two d d')) g) → P g)
    (ax : ∀ g a e, T a → P (pr (yes a e) g) → P g)
    {g : N} (h : Ref F T g) : P g := by
  let Q : N → Prop := fun x => (∀ e i c, x = tg 0 (pr e (pr i c)) → look e i = c ∧ Lp e i) ∧
    (∀ y g, x = tg 1 (pr y g) → Mem y g) ∧ (∀ g, x = tg 2 g → P g) ∧ (∀ a, x = tg 6 a → F a) ∧
      ∀ a, x = tg 3 a → T a
  have dQ : Dp Q := by dsimp only [Q]; pdf
  have no : ∀ {i j : ℕ} {x y : N} {p : Prop}, tg i x = tg j y → i ≠ j → p := fun h k => (k (tg_inj.mp h).1).elim
  have key : ∀ x, Fire (Bs F T) core Q x → Q x := by
    rintro x ((⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩) | ⟨r, hr, w, rfl, hp, hg⟩)
    · exact ⟨fun _ _ _ h => no h (by decide), fun _ _ h => no h (by decide), fun _ h => no h (by decide),
        fun _ h => (tg_inj.mp h).2 ▸ ha, fun _ h => no h (by decide)⟩
    · exact ⟨fun _ _ _ h => no h (by decide), fun _ _ h => no h (by decide), fun _ h => no h (by decide),
        fun _ h => no h (by decide), fun _ h => (tg_inj.mp h).2 ▸ ha⟩
    · have p1 : ∀ p : Ex, ∀ e i c : Ex, p = isAt e i c → Q (p.val w) → look (e.val w) (i.val w) = c.val w ∧ Lp (e.val w) (i.val w) := by
        rintro _ e i c rfl h; exact h.1 _ _ _ rfl
      have p2 : ∀ p : Ex, ∀ y g : Ex, p = on y g → Q (p.val w) → Mem (y.val w) (g.val w) := by
        rintro _ y g rfl h; exact h.2.1 _ _ rfl
      have p3 : ∀ p : Ex, ∀ g : Ex, p = Ex.ref g → Q (p.val w) → P (g.val w) := by
        rintro _ g rfl h; exact h.2.2.1 _ rfl
      have p4 : ∀ p : Ex, ∀ g : Ex, p = fm g → Q (p.val w) → F (g.val w) := by
        rintro _ g rfl h; exact h.2.2.2.1 _ rfl
      have p5 : ∀ p : Ex, ∀ g : Ex, p = axm g → Q (p.val w) → T (g.val w) := by
        rintro _ g rfl h; exact h.2.2.2.2 _ rfl
      have o1 : ∀ e i c : N, look e i = c ∧ Lp e i → Q (tg 0 (pr e (pr i c))) := fun e i c h =>
        ⟨fun _ _ _ k => by
          have a := pr_inj (tg_inj.mp k).2; have b := pr_inj a.2; rw [← a.1, ← b.1, ← b.2]; exact h,
        fun _ _ h => no h (by decide), fun _ h => no h (by decide), fun _ h => no h (by decide),
        fun _ h => no h (by decide)⟩
      have o2 : ∀ y g : N, Mem y g → Q (tg 1 (pr y g)) := fun y g h =>
        ⟨fun _ _ _ h => no h (by decide), fun _ _ k => by
          have a := pr_inj (tg_inj.mp k).2; rw [← a.1, ← a.2]; exact h, fun _ h => no h (by decide),
        fun _ h => no h (by decide), fun _ h => no h (by decide)⟩
      have o3 : ∀ g : N, P g → Q (tg 2 g) := fun g h =>
        ⟨fun _ _ _ h => no h (by decide), fun _ _ h => no h (by decide), fun _ k => (tg_inj.mp k).2 ▸ h,
        fun _ h => no h (by decide), fun _ h => no h (by decide)⟩
      have hp := AllL.of hp
      have hg := AllL.of hg
      simp only [core, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl
      · exact o1 0 (w 0) 0 ⟨look_nil _, ls_nil.lp _⟩
      · exact o1 (pr (w 0) (w 1)) 0 (w 0) ⟨look_z _ _, lp_z _ _⟩
      · exact o1 (pr (w 0) (w 1)) (w 2 + 1) (w 3) (have h := p1 _ (X 1) (X 2) (X 3) rfl hp.1
          ⟨(look_S _ _ _).trans h.1, lp_S.mpr h.2⟩)
      · exact o2 (w 0) (pr (w 0) (w 1)) ((mem_cons _ _ _).mpr (.inl rfl))
      · exact o2 (w 0) (pr (w 2) (w 1)) ((mem_cons _ _ _).mpr (.inr (p2 _ (X 0) (X 1) rfl hp.1)))
      · exact o3 (w 0) (bot (w 0) (w 1) (p2 _ _ _ rfl hp.1))
      · exact o3 (w 0) (close (w 0) (w 1) (w 2) (p2 _ _ _ rfl hp.1) (p2 _ _ _ rfl hp.2.1))
      · exact o3 (w 0) (cut (w 0) (w 1) (w 2) (p4 _ _ rfl hp.1) (p3 _ _ rfl hp.2.1) (p3 _ _ rfl hp.2.2.1))
      · exact o3 (w 0) (impY (w 0) (w 1) (w 2) (w 3) (p2 _ _ _ rfl hp.1) (p3 _ _ rfl hp.2.1) (p3 _ _ rfl hp.2.2.1))
      · exact o3 (w 0) (impN (w 0) (w 1) (w 2) (w 3) (p2 _ _ _ rfl hp.1) (p3 _ _ rfl hp.2.1))
      · exact o3 (w 0) (allY (w 0) (w 1) (w 2) (w 3) (p2 _ _ _ rfl hp.1) (p3 _ _ rfl hp.2.1))
      · exact o3 (w 0) (allN (w 0) (w 1) (w 2) (w 3) (p2 _ _ _ rfl hp.1) hg.1 (p3 _ _ rfl hp.2.1))
      · obtain ⟨(e1 : look (w 3) (w 1) = w 4), l1⟩ := p1 _ (X 3) (X 1) (X 4) rfl hp.2.1
        obtain ⟨(e2 : look (w 3) (w 2) = w 5), l2⟩ := p1 _ (X 3) (X 2) (X 5) rfl hp.2.2.1
        have e3 := p3 _ _ rfl hp.2.2.2.1
        exact o3 (w 0) (atY (w 0) (w 1) (w 2) (w 3) 1 (.inl rfl) l1 l2 (p2 _ _ _ rfl hp.1) (by rw [e1, e2]; exact e3))
      · obtain ⟨(e1 : look (w 3) (w 1) = w 4), l1⟩ := p1 _ (X 3) (X 1) (X 4) rfl hp.2.1
        obtain ⟨(e2 : look (w 3) (w 2) = w 5), l2⟩ := p1 _ (X 3) (X 2) (X 5) rfl hp.2.2.1
        have e3 := p3 _ _ rfl hp.2.2.2.1
        exact o3 (w 0) (atN (w 0) (w 1) (w 2) (w 3) 1 (.inl rfl) l1 l2 (p2 _ _ _ rfl hp.1) (by rw [e1, e2]; exact e3))
      · obtain ⟨(e1 : look (w 3) (w 1) = w 4), l1⟩ := p1 _ (X 3) (X 1) (X 4) rfl hp.2.1
        obtain ⟨(e2 : look (w 3) (w 2) = w 5), l2⟩ := p1 _ (X 3) (X 2) (X 5) rfl hp.2.2.1
        have e3 := p3 _ _ rfl hp.2.2.2.1
        exact o3 (w 0) (atY (w 0) (w 1) (w 2) (w 3) 2 (.inr rfl) l1 l2 (p2 _ _ _ rfl hp.1) (by rw [e1, e2]; exact e3))
      · obtain ⟨(e1 : look (w 3) (w 1) = w 4), l1⟩ := p1 _ (X 3) (X 1) (X 4) rfl hp.2.1
        obtain ⟨(e2 : look (w 3) (w 2) = w 5), l2⟩ := p1 _ (X 3) (X 2) (X 5) rfl hp.2.2.1
        have e3 := p3 _ _ rfl hp.2.2.2.1
        exact o3 (w 0) (atN (w 0) (w 1) (w 2) (w 3) 2 (.inr rfl) l1 l2 (p2 _ _ _ rfl hp.1) (by rw [e1, e2]; exact e3))
      · exact o3 (w 0) (refl (w 0) (w 1) (p3 _ _ rfl hp.1))
      · exact o3 (w 0) (eqE (w 0) (w 1) (w 2) (w 3) (p2 _ _ _ rfl hp.1) (p2 _ _ _ rfl hp.2.1) (p3 _ _ rfl hp.2.2.1))
      · exact o3 (w 0) (eqM (w 0) (w 1) (w 2) (w 3) (w 4) (p2 _ _ _ rfl hp.1) (p2 _ _ _ rfl hp.2.1)
          (p2 _ _ _ rfl hp.2.2.1) (p3 _ _ rfl hp.2.2.2.1))
      · exact o3 (w 0) (ax (w 0) (w 1) (w 2) (p5 _ _ rfl hp.1) (p3 _ _ rfl hp.2.1))
  exact (Der.ind dQ key h).2.2.1 _ rfl
end rules
end PAProof
