import PAProof.Raise
import MacLane
import Sentences.Lists

/-!
# The sentences Con(Mac) and Con(NF)

`macR` and `nfR` are explicit finite rule lists: the rules of the tableau
calculus (`core`), the rules saying what a formula is, and the rules saying
what an axiom is. `conMac` and `conNF` are the arithmetical sentences "the
empty branch cannot be closed".
-/

namespace PAProof
open StrictHomogeneity StrictHomogeneity.BoundedBoffa StrictHomogeneity.MacLane DefinableMaps
open Ex

namespace Ex
def neg (a : Ex) : Ex := imp a bot
def conj (a b : Ex) : Ex := neg (imp a (neg b))
def iff (a b : Ex) : Ex := conj (imp a b) (imp b a)
def exi (a : Ex) : Ex := neg (all (neg a))
/-- a is a stratified formula when its free variables have the types listed in t.
Entry s+1 means type s. Entry 0 means that the variable may not occur. -/
def st (a t : Ex) : Ex := .p (.n 4) (.p a t)
/-- a is a bounded formula, and only variables with entry 1 in t occur. -/
def dl (a t : Ex) : Ex := .p (.n 5) (.p a t)
def one : Ex := .n 1
/-- Variables by position from the innermost quantifier. -/
def atom {n : ℕ} : Atom Empty n → Ex
  | .var i => .n (n - 1 - i)
  | .constant c => c.elim
/-- The code of an actual formula. -/
def ofF : {n : ℕ} → Fml Empty n → Ex
  | _, .bot => bot
  | _, .equal a b => eqv (atom a) (atom b)
  | _, .mem a b => mem (atom a) (atom b)
  | _, .imp a b => imp (ofF a) (ofF b)
  | _, .all a => all (ofF a)
end Ex

/-- What a formula is. -/
def fmR : List Rl := [
  ⟨fm bot, [], []⟩,
  ⟨fm (eqv (X 0) (X 1)), [], []⟩,
  ⟨fm (mem (X 0) (X 1)), [], []⟩,
  ⟨fm (imp (X 0) (X 1)), [fm (X 0), fm (X 1)], []⟩,
  ⟨fm (all (X 0)), [fm (X 0)], []⟩]

/-- Stratified formulas. -/
def stR : List Rl := [
  ⟨st bot (X 0), [], []⟩,
  ⟨st (eqv (X 0) (X 1)) (X 2), [isAt (X 2) (X 0) (.s (X 3)), isAt (X 2) (X 1) (.s (X 3))], []⟩,
  ⟨st (mem (X 0) (X 1)) (X 2), [isAt (X 2) (X 0) (.s (X 3)), isAt (X 2) (X 1) (.s (.s (X 3)))], []⟩,
  ⟨st (imp (X 0) (X 1)) (X 2), [st (X 0) (X 2), st (X 1) (X 2)], []⟩,
  ⟨st (all (X 0)) (X 1), [st (X 0) (cons (.s (X 2)) (X 1))], []⟩]

/-- Bounded formulas. -/
def dlR : List Rl := [
  ⟨dl bot (X 0), [], []⟩,
  ⟨dl (eqv (X 0) (X 1)) (X 2), [isAt (X 2) (X 0) one, isAt (X 2) (X 1) one], []⟩,
  ⟨dl (mem (X 0) (X 1)) (X 2), [isAt (X 2) (X 0) one, isAt (X 2) (X 1) one], []⟩,
  ⟨dl (imp (X 0) (X 1)) (X 2), [dl (X 0) (X 2), dl (X 1) (X 2)], []⟩,
  ⟨dl (all (imp (mem (.n 0) (.s (X 0))) (X 1))) (X 2), [isAt (X 2) (X 0) one, dl (X 1) (cons one (X 2))], []⟩]

/-- Extensionality, and for every stratified φ : ∃y ∀x (x ∈ y ↔ φ), where y does not occur in φ. -/
def nfAx : List Rl := [
  ⟨axm (ofF extensionalitySentence), [], []⟩,
  ⟨axm (exi (all (iff (mem (.n 0) (.n 1)) (X 0)))), [st (X 0) (cons (.s (X 1)) (cons (.n 0) (X 2)))], []⟩]

/-- The nine single axioms, and for every bounded φ : ∃b ∀x (x ∈ b ↔ x ∈ a ∧ φ), where b does not occur in φ. -/
def macAx : List Rl := [
  ⟨axm (ofF extensionalitySentence), [], []⟩,
  ⟨axm (ofF emptySentence), [], []⟩,
  ⟨axm (ofF pairingSentence), [], []⟩,
  ⟨axm (ofF CoherentTagged.unionSentence), [], []⟩,
  ⟨axm (ofF powerSetSentence), [], []⟩,
  ⟨axm (ofF ExactZF.infinitySentence), [], []⟩,
  ⟨axm (ofF foundationSentence), [], []⟩,
  ⟨axm (ofF transitiveContainmentSentence), [], []⟩,
  ⟨axm (ofF rankSentence), [], []⟩,
  ⟨axm (exi (all (iff (mem (.n 0) (.n 1)) (conj (mem (.n 0) (.n 2)) (X 0))))),
    [dl (X 0) (cons one (cons (.n 0) (X 1)))], []⟩]

/-- The calculus, the rules for formulas, auxiliary rules S, and the axioms A. -/
def Th (S A : List Rl) : List Rl := core ++ (fmR ++ (S ++ A))
def nfR : List Rl := Th stR nfAx
def macR : List Rl := Th dlR macAx

open FirstOrder Language BoffaF.Obstruction.PA in
/-- The sentence of PA saying that NF has no refutation. -/
def conNF : lang.Sentence := never nfR (Ex.ref nil)
open FirstOrder Language BoffaF.Obstruction.PA in
/-- The sentence of PA saying that Mac has no refutation. -/
def conMac : lang.Sentence := never macR (Ex.ref nil)

theorem atom_vars {n} (a : Atom Empty n) : (Ex.atom a).vars = [] := by
  cases a with
  | var i => rfl
  | constant c => exact c.elim
theorem ofF_vars : ∀ {n} (φ : Fml Empty n), (Ex.ofF φ).vars = []
  | _, .bot => rfl
  | _, .equal a b => by simp [Ex.ofF, Ex.eqv, Ex.vars, atom_vars]
  | _, .mem a b => by simp [Ex.ofF, Ex.mem, Ex.vars, atom_vars]
  | _, .imp a b => by simp [Ex.ofF, Ex.imp, Ex.vars, ofF_vars a, ofF_vars b]
  | _, .all a => by simp [Ex.ofF, Ex.all, Ex.vars, ofF_vars a]
theorem axm_ok {n} (φ : Fml Empty n) : Rl.ok ⟨axm (ofF φ), [], []⟩ = true := by
  simp [Rl.ok, Ex.axm, Ex.vars, ofF_vars]
theorem nfR_ok : ∀ r ∈ nfR, r.ok = true := by
  have h1 : ∀ r ∈ core ++ (fmR ++ stR), r.ok = true := by decide
  intro r hr
  simp only [nfR, Th, List.mem_append] at hr h1
  rcases hr with h | h | h | h
  · exact h1 r (.inl h)
  · exact h1 r (.inr (.inl h))
  · exact h1 r (.inr (.inr h))
  · simp only [nfAx, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact axm_ok _
    · decide
theorem macR_ok : ∀ r ∈ macR, r.ok = true := by
  have h1 : ∀ r ∈ core ++ (fmR ++ dlR), r.ok = true := by decide
  intro r hr
  simp only [macR, Th, List.mem_append] at hr h1
  rcases hr with h | h | h | h
  · exact h1 r (.inl h)
  · exact h1 r (.inr (.inl h))
  · exact h1 r (.inr (.inr h))
  · simp only [macAx, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact axm_ok _ | decide

/-! ## Reading them -/
variable [G : Gnd]

def Ex.tag : Ex → ℕ
  | .p (.n k) _ => k
  | _ => 99
def Ex.body : Ex → Ex
  | .p _ e => e
  | e => e
theorem Ex.tag_val {e : Ex} (h : e.tag ≠ 99) (w : ℕ → N) : e.val w = tg e.tag (e.body.val w) := by
  match e, h with
  | .p (.n k) _, _ => rfl
def Off (R : List Rl) (x : N) : Prop := Der (fun _ => False) R x
theorem dOff {R : List Rl} (ok : ∀ r ∈ R, r.ok = true) : Dp (Off R) := Dp.der ok (.const _)

/-- What is derivable follows by a last rule. -/
theorem Off.inv {R : List Rl} (ok : ∀ r ∈ R, r.ok = true) {x : N} (h : Off R x) :
    ∃ r ∈ R, ∃ w : ℕ → N, r.head.val w = x ∧ (∀ p ∈ r.prem, Off R (p.val w)) := by
  have d := dOff ok
  have := Der.ind (P := fun x => Fire (fun _ => False) R (Off R) x)
    (Dp.fire (X := N) (B := fun _ _ => False) (prev := fun _ => Off R) (f := fun x => x) ok (.const _) (by pdf) (by pdf))
    (fun x h => h.mono (fun _ => id) fun y k => Der.mk k) h
  rcases this with h | ⟨r, hr, w, e, hp, _⟩
  · exact h.elim
  · exact ⟨r, hr, w, e, hp⟩
theorem Off.rule {R : List Rl} {r : Rl} (hr : r ∈ R) (hl : r.less = []) (w : ℕ → N) {x : N}
    (e : r.head.val w = x) (hp : AllL (fun p => Off R (p.val w)) r.prem) : Off R x :=
  Der.rule hr w e hp.mem (by rw [hl]; simp)

/-- The allowed tags of the auxiliary rules and of the axioms. -/
structure Good (S A : List Rl) : Prop where
  ok : ∀ r ∈ Th S A, r.ok = true
  s : ∀ r ∈ S, r.head.tag = 4 ∨ r.head.tag = 5
  a : ∀ r ∈ A, r.head.tag = 3
theorem nfGood : Good stR nfAx := ⟨nfR_ok, by decide, by simp [nfAx, axm, Ex.tag]⟩
theorem macGood : Good dlR macAx := ⟨macR_ok, by decide, by simp [macAx, axm, Ex.tag]⟩
theorem core_tag : ∀ r ∈ core, r.head.tag ≤ 2 ∧ ∀ p ∈ r.prem, p.tag ≤ 2 ∨ p.tag = 3 ∨ p.tag = 6 := by decide
theorem fm_tag : ∀ r ∈ fmR, r.head.tag = 6 := by decide

section
variable {S A : List Rl} (g : Good S A)
include g
theorem Good.tag3 {r : Rl} (hr : r ∈ Th S A) (h : r.head.tag = 3) : r ∈ A := by
  simp only [Th, List.mem_append] at hr
  rcases hr with k | k | k | k
  · have := (core_tag r k).1; omega
  · have := fm_tag r k; omega
  · have := g.s r k; omega
  · exact k
theorem Good.tag45 {r : Rl} (hr : r ∈ Th S A) (h : r.head.tag = 4 ∨ r.head.tag = 5) : r ∈ S := by
  simp only [Th, List.mem_append] at hr
  rcases hr with k | k | k | k
  · have := (core_tag r k).1; omega
  · have := fm_tag r k; omega
  · exact k
  · have := g.a r k; omega
theorem Good.tag6 {r : Rl} (hr : r ∈ Th S A) (h : r.head.tag = 6) : r ∈ fmR := by
  simp only [Th, List.mem_append] at hr
  rcases hr with k | k | k | k
  · have := (core_tag r k).1; omega
  · exact k
  · have := g.s r k; omega
  · have := g.a r k; omega
theorem Good.tag2 {r : Rl} (hr : r ∈ Th S A) (h : r.head.tag ≤ 2) : r ∈ core := by
  simp only [Th, List.mem_append] at hr
  rcases hr with k | k | k | k
  · exact k
  · have := fm_tag r k; omega
  · have := g.s r k; omega
  · have := g.a r k; omega
theorem Good.no99 {r : Rl} (hr : r ∈ Th S A) : r.head.tag ≠ 99 := by
  simp only [Th, List.mem_append] at hr
  rcases hr with k | k | k | k
  · have := (core_tag r k).1; omega
  · have := fm_tag r k; omega
  · have := g.s r k; omega
  · have := g.a r k; omega
/-- The last rule behind a fact with tag k. -/
theorem Good.inv {k : ℕ} {x : N} (h : Off (Th S A) (tg k x)) :
    ∃ r ∈ Th S A, r.head.tag = k ∧ ∃ w : ℕ → N, r.head.body.val w = x ∧ ∀ p ∈ r.prem, Off (Th S A) (p.val w) := by
  obtain ⟨r, hr, w, e, hp⟩ := h.inv g.ok
  rw [Ex.tag_val (g.no99 hr)] at e
  obtain ⟨e1, e2⟩ := tg_inj.mp e
  exact ⟨r, hr, e1, w, e2, hp⟩
end

/-- Formulas and axioms of the theory. -/
def Fm (S A : List Rl) (a : N) : Prop := Off (Th S A) (tg 6 a)
def Ax (S A : List Rl) (a : N) : Prop := Off (Th S A) (tg 3 a)
section
variable {S A : List Rl} (g : Good S A)
include g
theorem dFm : Dp (Fm S A) := by have := dOff g.ok; unfold Fm; pdf
theorem dAx : Dp (Ax S A) := by have := dOff g.ok; unfold Ax; pdf

theorem fm_mem {r : Rl} (h : r ∈ fmR) : r ∈ Th S A := by simp [Th, h]
theorem fm_bot : Fm S A Bot := Off.rule (fm_mem g (r := fmR[0]) (by simp [fmR])) rfl (vl []) rfl trivial
theorem fm_eq (i j : N) : Fm S A (At 1 i j) := Off.rule (fm_mem g (r := fmR[1]) (by simp [fmR])) rfl (vl [i, j]) rfl trivial
theorem fm_at (i j : N) : Fm S A (At 2 i j) := Off.rule (fm_mem g (r := fmR[2]) (by simp [fmR])) rfl (vl [i, j]) rfl trivial
theorem fm_imp {a b : N} (h : Fm S A a) (k : Fm S A b) : Fm S A (Imp a b) :=
  Off.rule (fm_mem g (r := fmR[3]) (by simp [fmR])) rfl (vl [a, b]) rfl (And.intro h (And.intro k trivial))
theorem fm_all {a : N} (h : Fm S A a) : Fm S A (All a) :=
  Off.rule (fm_mem g (r := fmR[4]) (by simp [fmR])) rfl (vl [a]) rfl (And.intro h trivial)

theorem cFm : Cls (Fm S A) := by
  refine ⟨dFm g, fm_eq g _ _, fm_at g _ _, fun a h => ?_⟩
  obtain ⟨r, hr, ht, w, e, hp⟩ := g.inv h
  have hr := g.tag6 hr ht
  have hp := AllL.of hp
  simp only [fmR, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · exact .inl e.symm
  · exact .inr (.inl ⟨w 0, w 1, e.symm⟩)
  · exact .inr (.inr (.inl ⟨w 0, w 1, e.symm⟩))
  · exact .inr (.inr (.inr (.inl ⟨w 0, w 1, e.symm, hp.1, hp.2.1⟩)))
  · exact .inr (.inr (.inr (.inr ⟨w 0, e.symm, hp.1⟩)))

/-- The official refutations are those of the general calculus. -/
theorem off_ref (b : N) : Off (Th S A) (tg 2 b) ↔ Ref (Fm S A) (Ax S A) b := by
  have dO := dOff g.ok; have dD := dDer (dFm g) (dAx g)
  constructor
  · intro h
    let Q : N → Prop := fun x => Off (Th S A) x ∧
      ((∃ y, x = tg 0 y ∨ x = tg 1 y ∨ x = tg 2 y) → Der (Bs (Fm S A) (Ax S A)) core x)
    have key : ∀ x, Fire (fun _ => False) (Th S A) Q x → Q x := by
      rintro x (h | ⟨r, hr, w, e, hp, hg⟩)
      · exact h.elim
      refine ⟨Der.mk (.inr ⟨r, hr, w, e, fun p k => (hp p k).1, hg⟩), ?_⟩
      rintro ⟨y, hy⟩
      have ht : r.head.tag ≤ 2 := by
        rw [Ex.tag_val (g.no99 hr)] at e
        rcases hy with rfl | rfl | rfl <;> have := (tg_inj.mp e).1 <;> omega
      have hc := g.tag2 hr ht
      refine Der.rule hc w e (fun p hq => ?_) hg
      have tv : p.val w = _ := Ex.tag_val (e := p) (by have := (core_tag r hc).2 p hq; omega) w
      obtain ⟨o, d⟩ := hp p hq
      rcases (core_tag r hc).2 p hq with t | t | t
      · refine d ⟨p.body.val w, ?_⟩
        rw [tv]
        rcases (by omega : p.tag = 0 ∨ p.tag = 1 ∨ p.tag = 2) with t | t | t <;> rw [t]
        · exact .inl rfl
        · exact .inr (.inl rfl)
        · exact .inr (.inr rfl)
      · rw [tv, t] at o ⊢; exact Der.base (.inr ⟨_, o, rfl⟩)
      · rw [tv, t] at o ⊢; exact Der.base (.inl ⟨_, o, rfl⟩)
    exact (Der.ind (P := Q) (by dsimp only [Q]; pdf) key h).2 ⟨b, .inr (.inr rfl)⟩
  · refine fun h => Der.ind (P := Off (Th S A)) dO (fun x h => ?_) h
    rcases h with (⟨a, h, rfl⟩ | ⟨a, h, rfl⟩) | ⟨r, hr, h⟩
    · exact h
    · exact h
    · exact Der.mk (.inr ⟨r, by simp [Th, hr], h⟩)
end

theorem conNF_iff : (N ⊨ conNF) ↔ Con (Fm stR nfAx) (Ax stR nfAx) :=
  (r_never nfR_ok _ rfl).trans (not_congr (off_ref nfGood 0))
theorem conMac_iff : (N ⊨ conMac) ↔ Con (Fm dlR macAx) (Ax dlR macAx) :=
  (r_never macR_ok _ rfl).trans (not_congr (off_ref macGood 0))
end PAProof
