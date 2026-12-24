import BoffaF.Sigma
import Mathlib.Data.Nat.Pairing

/-!
# A diagonal sentence for proofs of arithmetic instances

Name the application of a unary formula F to a numeral m by the two
numbers (code F, m). This convention avoids computing the code of a
substitution inside the model. The diagonal substitutes the same argument
in the first two positions of a three-place arithmetic proof checker.

The construction below does not assume a fixed point, a modal operator
on the source language, or derivability conditions for arbitrary source
sentences. The remaining obligations on the checker are stated in
`CheckerLaws`. In particular, replay and cut there concern *internal*
witnesses, which need not code standard finite proofs.
-/

namespace BoffaF.Obstruction.PA
open StrictHomogeneity FirstOrder Language

namespace Naming

private def application : ∀ {k : ℕ}, Fn k → (Fin k → ℕ) → ℕ
  | _, .zero, _ => Nat.pair 1 0
  | _, .succ, v => Nat.pair 2 (v 0)
  | _, .plus, v => Nat.pair 3 (Nat.pair (v 0) (v 1))
  | _, .times, v => Nat.pair 4 (Nat.pair (v 0) (v 1))

def term {n : ℕ} : lang.Term (Empty ⊕ Fin n) → ℕ
  | .var (.inl x) => Empty.elim x
  | .var (.inr i) => Nat.pair 0 i.val
  | .func f ts => application f (fun i => term (ts i))

/-- The arity is fixed by the context. A universal quantifier increments it. -/
def code : ∀ {n : ℕ}, lang.BoundedFormula Empty n → ℕ
  | _, .falsum => Nat.pair 0 0
  | _, .equal t u => Nat.pair 1 (Nat.pair (term t) (term u))
  | _, .rel r _ => Empty.elim r
  | _, .imp p q => Nat.pair 2 (Nat.pair (code p) (code q))
  | _, .all p => Nat.pair 3 (code p)

theorem term_injective {n : ℕ} : Function.Injective (@term n) := by
  change ∀ a b : lang.Term (Empty ⊕ Fin n), term a = term b → a = b
  intro a
  induction a with
  | var x =>
    cases x with
    | inl x => exact Empty.elim x
    | inr i =>
      intro b e
      cases b with
      | var y =>
        cases y with
        | inl y => exact Empty.elim y
        | inr j =>
          have eq : i = j := Fin.ext (Nat.pair_eq_pair.mp e).2
          rw [eq]
      | func g ts =>
        cases g <;> simp [term,application,Nat.pair_eq_pair] at e
  | func f ts ih =>
    intro b e
    cases b with
    | var y =>
      cases y with
      | inl y => exact Empty.elim y
      | inr j => cases f <;> simp [term,application,Nat.pair_eq_pair] at e
    | func g us =>
      cases f <;> cases g <;> simp [term,application,Nat.pair_eq_pair] at e
      · have eq : ts = us := funext (fun i => Fin.elim0 i)
        rw [eq]
      · have eq : ts = us := by
          funext i
          fin_cases i
          exact ih _ _ e
        rw [eq]
      · have eq : ts = us := by
          funext i
          fin_cases i
          · exact ih _ _ e.1
          · exact ih _ _ e.2
        rw [eq]
      · have eq : ts = us := by
          funext i
          fin_cases i
          · exact ih _ _ e.1
          · exact ih _ _ e.2
        rw [eq]

theorem code_injective {n : ℕ} : Function.Injective (@code n) := by
  change ∀ a b : lang.BoundedFormula Empty n, code a = code b → a = b
  intro a
  induction a with
  | falsum =>
    intro b e
    cases b with
    | rel r _ => exact Empty.elim r
    | _ => first | rfl | simp [code,Nat.pair_eq_pair] at e
  | equal t u =>
    intro b e
    cases b with
    | rel r _ => exact Empty.elim r
    | equal v w =>
      have h := Nat.pair_eq_pair.mp (Nat.pair_eq_pair.mp e).2
      rw [term_injective h.1,term_injective h.2]
    | _ => simp [code,Nat.pair_eq_pair] at e
  | rel r _ => exact Empty.elim r
  | imp a b ia ib =>
    intro q e
    cases q with
    | rel r _ => exact Empty.elim r
    | imp u v =>
      have h := Nat.pair_eq_pair.mp (Nat.pair_eq_pair.mp e).2
      rw [ia _ h.1,ib _ h.2]
    | _ => simp [code,Nat.pair_eq_pair] at e
  | all a ia =>
    intro q e
    cases q with
    | rel r _ => exact Empty.elim r
    | all u => rw [ia _ (Nat.pair_eq_pair.mp e).2]
    | _ => simp [code,Nat.pair_eq_pair] at e

def num {α : Type} : ℕ → lang.Term α
  | 0 => z
  | n+1 => s (num n)

theorem num_nat {α : Type} (v : α → ℕ) (n : ℕ) :
    (num n).realize v = n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih

theorem num_model (D : BM) {α : Type} (v : α → NatIn D) (n : ℕ) :
    (num n).realize v = numeral D n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (NatIn.clock D).next ih

/-- A source sentence expressing F at the numeral n, via universal closure
of x = n → F(x). The outer quantifier is restricted to the internal omega. -/
def instanceOf (F : Predicate) (n : ℕ) : BLang.Sentence :=
  conSentence (interpret ((BoundedFormula.equal (.var (.inr 0)) (num n)) ⊓ F.not))

theorem instance_iff (D : BM) (F : Predicate) (n : ℕ) :
    D ⊨ instanceOf F n ↔ predHolds D F (numeral D n) := by
  classical
  rw [instanceOf,con_interpret,con_iff]
  have atNum (i : NatIn D) :
      predHolds D ((BoundedFormula.equal (.var (.inr 0)) (num n)) ⊓ F.not) i ↔
        i = numeral D n ∧ ¬ predHolds D F i := by
    unfold predHolds
    rw [BoundedFormula.realize_inf,BoundedFormula.realize_not]
    exact and_congr (iff_of_eq (congrArg (i = ·)
      (num_model D (Sum.elim Empty.elim ![i]) n))) Iff.rfl
  constructor
  · intro h
    by_contra no
    exact h _ ((atNum _).2 ⟨rfl,no⟩)
  · intro h i hi
    obtain ⟨e,hn⟩ := (atNum i).1 hi
    exact hn (e.symm ▸ h)

end Naming
open Naming

/-- Slots in the checker are formula number, numeral argument, proof number. -/
abbrev Checker := lang.Formula (Fin 3)

def diagonalPredicate (C : Checker) : Predicate :=
  (BoundedFormula.relabel (Sum.inr : Fin 2 → Empty ⊕ Fin 2)
    (Formula.relabel (![0,0,1] : Fin 3 → Fin 2) C)).ex

/-- Ordinary proof of falsity at the fixed argument zero. -/
def refutation (C : Checker) : Predicate :=
  BoundedFormula.relabel (Sum.inr : Fin 1 → Empty ⊕ Fin 1)
    (C.subst (![num (code (⊥ : Predicate)), z, .var 0] : Fin 3 → lang.Term (Fin 1)))

theorem diagonal_iff {M : Type} [lang.Structure M] (C : Checker) (i : M) :
    (diagonalPredicate C).Realize Empty.elim ![i] ↔
      ∃ p : M, C.Realize ![i,i,p] := by
  rw [diagonalPredicate,BoundedFormula.realize_ex]
  apply exists_congr
  intro p
  rw [Formula.realize_relabel_sumInr,Formula.realize_relabel]
  have e : (Fin.snoc ![i] p) ∘ (![0,0,1] : Fin 3 → Fin 2) = ![i,i,p] := by
    funext k
    fin_cases k <;> rfl
  rw [e]

theorem refutation_iff {M : Type} [lang.Structure M] (C : Checker) (p : M) :
    (refutation C).Realize Empty.elim ![p] ↔
      C.Realize ![(num (code (⊥ : Predicate))).realize ![p], z.realize ![p], p] := by
  rw [refutation,Formula.realize_relabel_sumInr]
  unfold Formula.Realize
  rw [BoundedFormula.realize_subst]
  have e : (fun a : Fin 3 =>
        ((![num (code (⊥ : Predicate)),z,.var 0] : Fin 3 → lang.Term (Fin 1)) a).realize ![p]) =
      ![(num (code (⊥ : Predicate))).realize ![p], z.realize ![p], p] := by
    funext k
    fin_cases k <;> rfl
  rw [e]

def diagonalName (C : Checker) := code (diagonalPredicate C).not

def diagonalSentence (C : Checker) : BLang.Sentence :=
  instanceOf (diagonalPredicate C).not (diagonalName C)

/-- Diagonalization by naming an instance, with no assumed fixed-point lemma. -/
theorem fixed_point (D : BM) (C : Checker) :
    D ⊨ diagonalSentence C ↔
      ¬ ∃ p : NatIn D, C.Realize ![numeral D (diagonalName C),numeral D (diagonalName C),p] := by
  rw [diagonalSentence,instance_iff]
  unfold predHolds
  rw [BoundedFormula.realize_not,diagonal_iff]

def Accepts (D : BM) (C : Checker) (F : Predicate) (i p : NatIn D) : Prop :=
  C.Realize ![numeral D (code F), i, p]

/-- Outstanding arithmetization requirements. The first equivalence
requires exact agreement on standard inputs with the source calculus.
The other two proof operations must work even at nonstandard inputs. -/
structure CheckerLaws (C : Checker) : Prop where
  enumerates : ∀ (F : Predicate) (n : ℕ),
    (∃ p : ℕ, C.Realize ![code F,n,p]) ↔ ProvesB (instanceOf F n)
  existential : Sigma (diagonalPredicate C)
  replay : ∀ (D : BM) (x p : NatIn D), C.Realize ![x,x,p] →
    ∃ q, Accepts D C (diagonalPredicate C) x q
  cut : ∀ (D : BM) (F : Predicate) (x p q : NatIn D),
    Accepts D C F x p → Accepts D C F.not x q →
      ∃ u, predHolds D (refutation C) u

theorem standard_source {C : Checker} (laws : CheckerLaws C) :
    (ℕ ⊨ con (refutation C)) ↔ Ground.Consistent B := by
  have bot : ProvesB (instanceOf (⊥ : Predicate) 0) ↔ ¬ Ground.Consistent B := by
    rw [proves_iff_models,StrictHomogeneity.MacLane.source_consistency_iff]
    constructor
    · rintro h ⟨D⟩
      exact (instance_iff D _ 0).1 (h D)
    · intro h D
      exact (h ⟨D⟩).elim
  have bad : (∃ p : ℕ, standard (refutation C) p) ↔ ¬ Ground.Consistent B := by
    rw [← bot, ← laws.enumerates]
    apply exists_congr
    intro p
    unfold standard
    rw [refutation_iff,num_nat]
    rfl
  have std (p : Predicate) : ℕ ⊨ con p ↔ ∀ i : ℕ, ¬ standard p i := by
    unfold con Sentence.Realize Formula.Realize
    rw [BoundedFormula.realize_all]
    apply forall_congr'
    intro i
    rw [BoundedFormula.realize_not]
    exact not_congr (iff_of_eq (congrArg₂ (BoundedFormula.Realize _)
      (Subsingleton.elim _ _) (by funext k; fin_cases k; rfl)))
  rw [std, ← not_exists, bad, not_not]

theorem checker_incompleteness {C : Checker} (laws : CheckerLaws C)
    (hc : Ground.Consistent B) :
    ¬ ProvesB (conSentence (interpret (refutation C))) := by
  intro conProof
  have dg : ProvesB (diagonalSentence C) := by
    apply (proves_iff_models _).2
    intro D
    apply (fixed_point D C).2
    rintro ⟨p,hp⟩
    obtain ⟨q,hq⟩ := laws.replay D _ p hp
    obtain ⟨u,hu⟩ := laws.cut D (diagonalPredicate C) _ q p hq hp
    have conB := (con_interpret D _).1 ((proves_iff_models _).1 conProof D)
    exact (con_iff D _).1 conB u hu
  obtain ⟨D⟩ := StrictHomogeneity.MacLane.source_consistency_iff.mp hc
  have positive : standard (diagonalPredicate C) (diagonalName C) :=
    (diagonal_iff C _).2 ((laws.enumerates _ _).2 dg)
  have inside := upward D (diagonalPredicate C) laws.existential (diagonalName C) positive
  have neg := (fixed_point D C).1 ((proves_iff_models _).1 dg D)
  exact neg ((diagonal_iff C _).1 inside)

end BoffaF.Obstruction.PA
