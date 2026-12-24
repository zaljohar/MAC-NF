import BoffaF.Reverse

/-!
# A one-instance version of the diagonal argument

Fix C, an arithmetical checker for B-proofs of named instances.
A macro refutation is either an ordinary refutation or a proof of
the particular Gödel sentence for C. The second rule can be eliminated
for standard derivations by correctness at the standard numeral and
upward transfer of one positive existential assertion.

This file separates three issues.
* Standard correctness is needed at just two targets.
* The extra rule gives a separate arithmetic sentence. Its external
  consistency is equivalent to that of B.
* To return to the ordinary sentence we exhibit the exact local
  conversion needed on possibly nonstandard inputs. The previous
  replay/cut laws imply this conversion. Its standard version alone
  does not imply its validity in every model.

The arithmetic formula C and the typed reduction are parameters. No
concrete proof enumeration or internal proof translation is postulated.
-/

namespace BoffaF.Obstruction.PA.Macro

open FirstOrder Language StrictHomogeneity Naming

set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

variable {C : Checker} {nf tt : Predicate}

/-- Only the standard proofs of this one named instance are needed in
the diagonal step. The upward direction concerns a single standard
argument, so other syntactic classes of positive formulas can be used. -/
structure DiagonalEvidence (C : Checker) : Prop where
  enumerate : (∃ p : ℕ, C.Realize ![diagonalName C, diagonalName C, p]) ↔
    ProvesB (diagonalSentence C)
  lift : ∀ D : BM, standard (diagonalPredicate C) (diagonalName C) →
    predHolds D (diagonalPredicate C) (numeral D (diagonalName C))

/-- External enumeration with no internal replay or cut assumptions. -/
structure Enumeration (C : Checker) : Prop where
  correct : ∀ (F : Predicate) (n : ℕ),
    (∃ p : ℕ, C.Realize ![code F,n,p]) ↔ ProvesB (instanceOf F n)
  positive : Sigma (diagonalPredicate C)

theorem of_laws (L : CheckerLaws C) : Enumeration C :=
  ⟨L.enumerates, L.existential⟩

theorem Enumeration.diagonal (E : Enumeration C) : DiagonalEvidence C := by
  constructor
  · exact E.correct (diagonalPredicate C).not (diagonalName C)
  · exact fun D => upward D _ E.positive _

/-- A syntactic refutation with one extra final rule. The premise of
that rule is an actual finite B-derivation with the Gödel goal. -/
inductive Refutes (C : Checker) : Prop
  | direct (d : Ground.Derivation B [])
  | finish (d : ProvesB (diagonalSentence C))

/-- In particular, the extra rule is admissible for standard derivations.
The argument does not assume soundness of the arithmetic of B. -/
theorem eliminate_finish (E : DiagonalEvidence C)
    (d : ProvesB (diagonalSentence C)) : Ground.Derivation B [] := by
  classical
  by_contra no
  have hc : Ground.Consistent B := no
  obtain ⟨D⟩ := MacLane.source_consistency_iff.mp hc
  have yes : standard (diagonalPredicate C) (diagonalName C) :=
    (diagonal_iff C (diagonalName C)).mpr (E.enumerate.mpr d)
  have inside := E.lift D yes
  have outside := (fixed_point D C).mp ((proves_iff_models _).mp d D)
  exact outside ((diagonal_iff C _).mp inside)

theorem eliminate (E : DiagonalEvidence C) :
    Refutes C ↔ Ground.Derivation B [] := by
  constructor
  · intro h
    cases h with
    | direct d => exact d
    | finish d => exact eliminate_finish E d
  · exact Refutes.direct

/-- This predicate is the second, syntactically fixed query to the
same checker used in PA.refutation. -/
def finishCode (C : Checker) : Predicate :=
  BoundedFormula.relabel (Sum.inr : Fin 1 → Empty ⊕ Fin 1)
    (C.subst (![num (diagonalName C), num (diagonalName C), .var 0] :
      Fin 3 → lang.Term (Fin 1)))

def macroCode (C : Checker) : Predicate := refutation C ⊔ finishCode C

theorem finish_iff {M : Type} [lang.Structure M] (C : Checker) (p : M) :
    (finishCode C).Realize Empty.elim ![p] ↔
    C.Realize ![(num (diagonalName C)).realize ![p],
      (num (diagonalName C)).realize ![p], p] := by
  rw [finishCode, Formula.realize_relabel_sumInr]
  unfold Formula.Realize
  rw [BoundedFormula.realize_subst]
  have e : (fun a : Fin 3 =>
      ((![num (diagonalName C), num (diagonalName C), .var 0] :
        Fin 3 → lang.Term (Fin 1)) a).realize ![p]) =
      ![(num (diagonalName C)).realize ![p],
        (num (diagonalName C)).realize ![p], p] := by
    funext k
    fin_cases k <;> rfl
  rw [e]

theorem finish_internal (C : Checker) (D : BM) (p : NatIn D) :
    predHolds D (finishCode C) p ↔
    C.Realize ![numeral D (diagonalName C), numeral D (diagonalName C), p] := by
  unfold predHolds
  rw [finish_iff, num_model]

theorem split_internal (C : Checker) (D : BM) (p : NatIn D) :
    predHolds D (macroCode C) p ↔
      predHolds D (refutation C) p ∨ predHolds D (finishCode C) p := by
  unfold predHolds macroCode
  exact BoundedFormula.realize_sup

/-- The ordinary falsity query. Together with the diagonal query, this
suffices to identify both consistency sentences on standard numbers. -/
def OrdinaryQuery (C : Checker) : Prop :=
  (∃ p : ℕ, C.Realize ![code (⊥ : Predicate), 0, p]) ↔
    ProvesB (instanceOf (⊥ : Predicate) 0)

theorem ordinary_of_query (e : OrdinaryQuery C) :
    (∃ p : ℕ, standard (refutation C) p) ↔ Ground.Derivation B [] := by
  have bot : ProvesB (instanceOf (⊥ : Predicate) 0) ↔ ¬ Ground.Consistent B := by
    rw [proves_iff_models, MacLane.source_consistency_iff]
    constructor
    · rintro h ⟨D⟩
      exact (instance_iff D _ 0).mp (h D)
    · intro h D
      exact (h ⟨D⟩).elim
  have e : (∃ p : ℕ, standard (refutation C) p) ↔ ¬ Ground.Consistent B := by
    unfold OrdinaryQuery at e
    rw [← bot, ← e]
    apply exists_congr
    intro p
    unfold standard
    rw [refutation_iff, num_nat] <;> rfl
  exact e.trans (not_not : ¬¬ Ground.Derivation B [] ↔ Ground.Derivation B [])

theorem ordinary_standard (E : Enumeration C) :
    (∃ p : ℕ, standard (refutation C) p) ↔ Ground.Derivation B [] :=
  ordinary_of_query (E.correct (⊥ : Predicate) 0)

theorem finish_standard (E : DiagonalEvidence C) :
    (∃ p : ℕ, standard (finishCode C) p) ↔ ProvesB (diagonalSentence C) := by
  rw [← E.enumerate]
  apply exists_congr
  intro p
  unfold standard
  rw [finish_iff, num_nat]

theorem macro_of_queries (E : DiagonalEvidence C) (e : OrdinaryQuery C) :
    (∃ p : ℕ, standard (macroCode C) p) ↔ Refutes C := by
  have split (p : ℕ) : standard (macroCode C) p ↔
      standard (refutation C) p ∨ standard (finishCode C) p := by
    unfold standard macroCode
    exact BoundedFormula.realize_sup
  constructor
  · rintro ⟨p,hp⟩
    rcases (split p).mp hp with a | b
    · exact .direct ((ordinary_of_query e).mp ⟨p,a⟩)
    · exact .finish ((finish_standard E).mp ⟨p,b⟩)
  · intro d
    obtain ⟨p,hp⟩ := (ordinary_of_query e).mpr ((eliminate E).mp d)
    exact ⟨p,(split p).mpr (.inl hp)⟩

theorem macro_standard (E : Enumeration C) :
    (∃ p : ℕ, standard (macroCode C) p) ↔ Refutes C :=
  macro_of_queries E.diagonal (E.correct (⊥ : Predicate) 0)

private theorem standard_all (p : Predicate) :
    ℕ ⊨ con p ↔ ∀ i : ℕ, ¬ standard p i := by
  unfold con Sentence.Realize Formula.Realize
  rw [BoundedFormula.realize_all]
  apply forall_congr'
  intro i
  rw [BoundedFormula.realize_not]
  exact not_congr (iff_of_eq (congrArg₂ (BoundedFormula.Realize _)
    (Subsingleton.elim _ _) (by funext k; fin_cases k; rfl)))

theorem macro_standard_consistency (E : Enumeration C) :
    (ℕ ⊨ con (macroCode C)) ↔ Ground.Consistent B := by
  rw [standard_all, ← not_exists, macro_standard E, eliminate E.diagonal] <;> rfl

/-- A model with a purported proof of the Gödel sentence. Any such
model sees a certificate for the extra final rule, even though no
standard certificate of that kind exists under consistency of B. -/
theorem countermodel (E : DiagonalEvidence C) (hc : Ground.Consistent B) :
    ∃ (D : BM) (p : NatIn D), predHolds D (finishCode C) p := by
  classical
  by_contra no
  apply hc
  apply eliminate_finish E
  apply (proves_iff_models _).mpr
  intro D
  apply (fixed_point D C).mpr
  rintro ⟨p,hp⟩
  exact no ⟨D,p,(finish_internal C D p).mpr hp⟩

theorem no_standard_finish (E : DiagonalEvidence C) (hc : Ground.Consistent B) :
    ∀ p, ¬ standard (finishCode C) p :=
  fun p hp => hc (eliminate_finish E ((finish_standard E).mp ⟨p,hp⟩))

/-- The following equality displays exactly the extra claim made by
the macro consistency sentence inside a B-model. -/
theorem internal_meaning (C : Checker) (D : BM) :
    (NatIn D ⊨ con (macroCode C)) ↔
    (NatIn D ⊨ con (refutation C)) ∧ (D ⊨ diagonalSentence C) := by
  rw [con_iff, con_iff, fixed_point]
  constructor
  · intro h
    refine ⟨fun p hp => h p ((split_internal C D p).mpr (.inl hp)), ?_⟩
    rintro ⟨p,hp⟩
    exact h p ((split_internal C D p).mpr (.inr ((finish_internal C D p).mpr hp)))
  · rintro ⟨h,ng⟩ p hp
    rcases (split_internal C D p).mp hp with a | b
    · exact h p a
    · exact ng ⟨p,(finish_internal C D p).mp b⟩

theorem macro_unprovable_B (E : DiagonalEvidence C) (hc : Ground.Consistent B) :
    ¬ ProvesB (conSentence (interpret (macroCode C))) := by
  intro d
  obtain ⟨D,p,hp⟩ := countermodel E hc
  have h := (con_interpret D _).mp ((proves_iff_models _).mp d D)
  exact (con_iff D _).mp h p ((split_internal C D p).mpr (.inr hp))

/-- Single-instance internal conversion. Only the one fixed diagonal
name occurs. The alleged proof number still ranges over all of D. -/
def Expansion (C : Checker) : Prop :=
  ∀ (D : BM) (p : NatIn D), predHolds D (finishCode C) p →
    ∃ q : NatIn D, predHolds D (refutation C) q

theorem expansion_of_laws (L : CheckerLaws C) : Expansion C := by
  intro D p hp
  have h := (finish_internal C D p).mp hp
  obtain ⟨q,hq⟩ := L.replay D _ _ h
  exact L.cut D (diagonalPredicate C) (numeral D (diagonalName C)) q p hq h

/-- Exact semantic characterization of the local conversion. -/
theorem expansion_iff (C : Checker) :
    Expansion C ↔ ProvesB ((conSentence (interpret (refutation C))).imp
                           (conSentence (interpret (macroCode C)))) := by
  classical
  rw [proves_iff_models]
  constructor
  · intro expand D
    apply (Sentence.realize_imp _).mpr
    rw [con_interpret, con_interpret, con_iff, con_iff]
    intro h p hp
    rcases (split_internal C D p).mp hp with a | b
    · exact h p a
    · obtain ⟨q,hq⟩ := expand D p b
      exact h q hq
  · intro h D p hp
    by_contra no
    have ordinary : NatIn D ⊨ con (refutation C) := by
      apply (con_iff D _).mpr
      intro q hq
      exact no ⟨q,hq⟩
    have both := (Sentence.realize_imp _).mp (h D)
      ((con_interpret D _).mpr ordinary)
    have both' := (con_interpret D _).mp both
    exact (con_iff D _).mp both' p ((split_internal C D p).mpr (.inr hp))

/-- A PA proof of the conversion suffices. -/
theorem expansion_of_pa
    (d : Ground.Derivation (theory ∪
      {((con (refutation C)).imp (con (macroCode C))).not}) []) :
    Expansion C :=
  (expansion_iff C).mpr (transport_con (refutation C) (macroCode C) d)

theorem ordinary_unprovable_B (E : DiagonalEvidence C)
    (X : Expansion C) (hc : Ground.Consistent B) :
    ¬ ProvesB (conSentence (interpret (refutation C))) := by
  intro d
  obtain ⟨D,p,hp⟩ := countermodel E hc
  obtain ⟨q,hq⟩ := X D p hp
  have h := (con_interpret D _).mp ((proves_iff_models _).mp d D)
  exact (con_iff D _).mp h q hq

/-- The macro version has no internal witness conversion premise. -/
theorem macro_reverse_unprovable (R : Reduction nf tt)
    (E : Enumeration C) (hc : Ground.Consistent B) :
    ¬ Ground.Derivation (theory ∪ {((con nf).imp (con (macroCode C))).not}) [] := by
  obtain ⟨D,p,hp⟩ := countermodel E.diagonal hc
  have hnf := (con_interpret D nf).mp ((proves_iff_models _).mp (internal_nf R) D)
  exact obstruction ⟨D,(con_iff D nf).mp hnf,p,(split_internal C D p).mpr (.inr hp)⟩

/-- Ordinary conclusion for the original refutation predicate, with
the local conversion made explicit. -/
theorem ordinary_reverse_unprovable (R : Reduction nf tt)
    (E : Enumeration C) (X : Expansion C) (hc : Ground.Consistent B) :
    ¬ Ground.Derivation (theory ∪ {((con nf).imp (con (refutation C))).not}) [] := by
  obtain ⟨D,p,hp⟩ := countermodel E.diagonal hc
  obtain ⟨q,hq⟩ := X D p hp
  have hnf := (con_interpret D nf).mp ((proves_iff_models _).mp (internal_nf R) D)
  exact obstruction ⟨D,(con_iff D nf).mp hnf,q,hq⟩

end BoffaF.Obstruction.PA.Macro

/-!
## Bounded proof verification

The class below is syntactic. Its bounded universal quantifier uses
`∃ y, x + y = t` as the guard. Negation and implication also give
bounded existential quantification. The guard may refer to parameters
and previously bound variables. A formula in this class need not be
quantifier-free. Thus we can use a bounded verifier directly without
an assumed Diophantine representation of the proof relation.

For such verifiers we can isolate the remaining conversion problem at
nonstandard proof numbers.
-/

namespace BoffaF.Obstruction.PA.Macro

open FirstOrder Language StrictHomogeneity NatIn

set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

variable {α : Type} {n : ℕ}

/-- Summands of a standard natural number are standard. Induction is
on the external natural number, even if the model is nonstandard. -/
theorem summands (D : BM) (n : ℕ) (x y : NatIn D)
    (h : (addition D).run x y = numeral D n) :
    ∃ a b : ℕ, x = numeral D a ∧ y = numeral D b ∧ a + b = n := by
  induction n generalizing y with
  | zero =>
    by_cases hz : y = (clock D).zero
    · rw [hz, (addition D).run_zero] at h
      exact ⟨0, 0, h, hz, rfl⟩
    · obtain ⟨u, rfl⟩ := (clock D).pred y hz
      rw [(addition D).run_next] at h
      exact (next_ne_zero ((addition D).run x u) h).elim
  | succ n ih =>
    by_cases hz : y = (clock D).zero
    · rw [hz, (addition D).run_zero] at h
      exact ⟨n+1, 0, h, hz, rfl⟩
    · obtain ⟨u, rfl⟩ := (clock D).pred y hz
      rw [(addition D).run_next] at h
      have hu : (addition D).run x u = numeral D n := next_injective D h
      obtain ⟨a, b, ha, hb, he⟩ := ih u hu
      exact ⟨a, b+1, ha, congrArg (clock D).next hb, congrArg Nat.succ he⟩

/-- The last variable x satisfies x ≤ t. The term t is formed before
x and its auxiliary summand y are introduced. -/
def leGuard (t : lang.Term (α ⊕ Fin n)) : lang.BoundedFormula α (n+1) :=
  ((plus (.var (.inr (Fin.last n).castSucc)) (.var (.inr (Fin.last (n+1))))).bdEqual
    (t.relabel (Sum.map id (fun i : Fin n => i.castSucc.castSucc)))).ex

private theorem forget_two {M : Type} (v : α → M) (w : Fin n → M) (x y : M) :
    Sum.elim v (Fin.snoc (Fin.snoc w x) y) ∘
        Sum.map id (fun i : Fin n => i.castSucc.castSucc) = Sum.elim v w := by
  funext a
  cases a with
  | inl i => rfl
  | inr i => simp

theorem guard_nat (t : lang.Term (α ⊕ Fin n))
    (v : α → ℕ) (w : Fin n → ℕ) (x : ℕ) :
    (leGuard t).Realize v (Fin.snoc w x) ↔
      ∃ y, x + y = t.realize (Sum.elim v w) := by
  rw [leGuard, BoundedFormula.realize_ex]
  apply exists_congr
  intro y
  rw [BoundedFormula.realize_bdEqual, Term.realize_relabel, forget_two]
  change ((Fin.snoc (α := fun _ => ℕ) (Fin.snoc (α := fun _ => ℕ) w x) y) (Fin.last n).castSucc +
          (Fin.snoc (α := fun _ => ℕ) (Fin.snoc (α := fun _ => ℕ) w x) y) (Fin.last (n+1)) = _) ↔ _
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

theorem guard_model (D : BM) (t : lang.Term (α ⊕ Fin n))
    (v : α → NatIn D) (w : Fin n → NatIn D) (x : NatIn D) :
    (leGuard t).Realize v (Fin.snoc w x) ↔
      ∃ y, (addition D).run x y = t.realize (Sum.elim v w) := by
  rw [leGuard, BoundedFormula.realize_ex]
  apply exists_congr
  intro y
  rw [BoundedFormula.realize_bdEqual, Term.realize_relabel, forget_two]
  change ((addition D).run
          ((Fin.snoc (α := fun _ => NatIn D) (Fin.snoc (α := fun _ => NatIn D) w x) y) (Fin.last n).castSucc)
          ((Fin.snoc (α := fun _ => NatIn D) (Fin.snoc (α := fun _ => NatIn D) w x) y) (Fin.last (n+1))) = _) ↔ _
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

private theorem term_transfer (D : BM) (t : lang.Term (α ⊕ Fin n))
    (v : α → ℕ) (w : Fin n → ℕ) :
    t.realize (Sum.elim (numeral D ∘ v) (numeral D ∘ w)) =
      numeral D (t.realize (Sum.elim v w)) := by
  rw [← Sum.comp_elim]
  exact HomClass.realize_term (inclusion D) (t := t) (v := Sum.elim v w)

/-- One concrete syntax for bounded arithmetic formulas. -/
inductive BoundedMatrix {α : Type} : {k : ℕ} → lang.BoundedFormula α k → Prop
  | qf {k : ℕ} {φ : lang.BoundedFormula α k} (h : φ.IsQF) : BoundedMatrix φ
  | imp {k : ℕ} {φ ψ : lang.BoundedFormula α k}
      (h : BoundedMatrix φ) (g : BoundedMatrix ψ) : BoundedMatrix (φ.imp ψ)
  | ball {k : ℕ} (t : lang.Term (α ⊕ Fin k)) {ψ : lang.BoundedFormula α (k+1)}
      (h : BoundedMatrix ψ) : BoundedMatrix ((leGuard t).imp ψ).all

theorem BoundedMatrix.transfer (D : BM) {φ : lang.BoundedFormula α n}
    (h : BoundedMatrix φ) (v : α → ℕ) (w : Fin n → ℕ) :
    φ.Realize (numeral D ∘ v) (numeral D ∘ w) ↔ φ.Realize v w := by
  induction h with
  | qf h => exact h.realize_embedding (inclusion D) (v := v) (xs := w)
  | imp _ _ ih jh =>
    rw [BoundedFormula.realize_imp, BoundedFormula.realize_imp]
    exact imp_congr (ih w) (jh w)
  | ball t _ ih =>
    rw [BoundedFormula.realize_all, BoundedFormula.realize_all]
    constructor
    · intro hs m
      rw [BoundedFormula.realize_imp, guard_nat]
      rintro ⟨k, hk⟩
      apply (ih (Fin.snoc w m)).mp
      rw [Fin.comp_snoc]
      apply BoundedFormula.realize_imp.mp (hs (numeral D m))
      rw [guard_model, term_transfer]
      exact ⟨numeral D k, (numeral_add D m k).symm.trans (congrArg (numeral D) hk)⟩
    · intro hs x
      rw [BoundedFormula.realize_imp, guard_model, term_transfer]
      rintro ⟨y, hy⟩
      obtain ⟨m, k, rfl, rfl, hk⟩ := summands D _ x y hy
      have hh := BoundedFormula.realize_imp.mp (hs m) ((guard_nat t v w m).mpr ⟨k, hk⟩)
      have hi := (ih (Fin.snoc w m)).mpr hh
      rw [Fin.comp_snoc] at hi
      exact hi

variable {C : Checker} {nf tt : Predicate}

/-- Reflection as well as preservation at every standard triple. -/
theorem checker_transfer (h : BoundedMatrix C) (D : BM) (a b p : ℕ) :
    C.Realize ![numeral D a, numeral D b, numeral D p] ↔ C.Realize ![a,b,p] := by
  have hv : numeral D ∘ ![a,b,p] = ![numeral D a, numeral D b, numeral D p] := by
    funext i
    fin_cases i <;> rfl
  have hw : numeral D ∘ (default : Fin 0 → ℕ) = default := Subsingleton.elim _ _
  have he := h.transfer D ![a,b,p] default
  rw [hv, hw] at he
  exact (iff_of_eq (congrArg (BoundedFormula.Realize C _) (Subsingleton.elim _ _))).trans
    (he.trans (iff_of_eq (congrArg (BoundedFormula.Realize C _) (Subsingleton.elim _ _))))

/-- Only one standard correctness query, stated in the actual checker
language. No internal arithmetized correctness assumption occurs here. -/
def DiagonalQuery (C : Checker) : Prop :=
  (∃ p : ℕ, C.Realize ![diagonalName C, diagonalName C, p]) ↔
    ProvesB (diagonalSentence C)

theorem evidence_of_bounded (h : BoundedMatrix C) (e : DiagonalQuery C) :
    DiagonalEvidence C := by
  refine ⟨e, ?_⟩
  intro D a
  obtain ⟨p, hp⟩ := (diagonal_iff C (diagonalName C)).mp a
  exact (diagonal_iff C (numeral D (diagonalName C))).mpr
    ⟨numeral D p, (checker_transfer h D _ _ _).mpr hp⟩

theorem countermodel_nonstandard (h : BoundedMatrix C) (e : DiagonalQuery C)
    (hc : Ground.Consistent B) :
    ∃ (D : BM) (p : NatIn D),
      (∀ n : ℕ, p ≠ numeral D n) ∧ predHolds D (finishCode C) p := by
  have E := evidence_of_bounded h e
  obtain ⟨D, p, hp⟩ := countermodel E hc
  refine ⟨D, p, ?_, hp⟩
  intro n eq
  rw [eq] at hp
  have hs := (checker_transfer h D _ _ n).mp ((finish_internal C D _).mp hp)
  exact hc (eliminate_finish E (E.enumerate.mp ⟨n, hs⟩))

def NonstandardExpansion (C : Checker) : Prop :=
  ∀ (D : BM) (p : NatIn D), (∀ n : ℕ, p ≠ numeral D n) →
    predHolds D (finishCode C) p → ∃ q : NatIn D, predHolds D (refutation C) q

theorem nonstandard_of_expansion (X : Expansion C) : NonstandardExpansion C :=
  fun D p _ hp => X D p hp

/-- At standard natural numbers, both arithmetizations coincide
with the repository's absence of a finite refutation. -/
theorem bounded_standard_consistency (h : BoundedMatrix C)
    (d : DiagonalQuery C) (o : OrdinaryQuery C) :
    (ℕ ⊨ con (refutation C) ↔ Ground.Consistent B) ∧
    (ℕ ⊨ con (macroCode C) ↔ Ground.Consistent B) := by
  have E := evidence_of_bounded h d
  constructor
  · rw [standard_all, ← not_exists, ordinary_of_query o] <;> rfl
  · rw [standard_all, ← not_exists, macro_of_queries E o, eliminate E] <;> rfl

/-- This has the ordinary PA conclusion. The syntactic condition,
standard query, NF reduction and nonstandard conversion are explicit
parameters. No conversion of a standard certificate is required. -/
theorem bounded_reverse_unprovable (R : Reduction nf tt)
    (h : BoundedMatrix C) (e : DiagonalQuery C)
    (X : NonstandardExpansion C) (hc : Ground.Consistent B) :
    ¬ Ground.Derivation (theory ∪ {((con nf).imp (con (refutation C))).not}) [] := by
  obtain ⟨D, p, hn, hp⟩ := countermodel_nonstandard h e hc
  obtain ⟨q, hq⟩ := X D p hn hp
  have hnf := (con_interpret D nf).mp ((proves_iff_models _).mp (internal_nf R) D)
  exact obstruction ⟨D, (con_iff D nf).mp hnf, q, hq⟩

/-- The standard meanings and the ordinary PA statement together.
The second query identifies the ordinary sentence. It is not needed
by the diagonal proof of unprovability. -/
theorem bounded_obstruction_with_meanings (R : Reduction nf tt)
    (h : BoundedMatrix C) (d : DiagonalQuery C) (o : OrdinaryQuery C)
    (X : NonstandardExpansion C) (hc : Ground.Consistent B) :
    (ℕ ⊨ con nf ↔ Ground.Consistent WeakBoffa.NFTheory) ∧
    (ℕ ⊨ con (refutation C) ↔ Ground.Consistent B) ∧
    ¬ Ground.Derivation (theory ∪ {((con nf).imp (con (refutation C))).not}) [] := by
  refine ⟨?_, (bounded_standard_consistency h d o).1, bounded_reverse_unprovable R h d X hc⟩
  rw [standard_all, ← not_exists, R.standardNF] <;> rfl

end BoffaF.Obstruction.PA.Macro
