import BoffaF.Diagonal
import BoffaF.TypedProof

/-!
# The PA converse, with the remaining proof-coding obligations explicit

The source is the original Mac Lane theory with Rank and the Scott shift.
The checker for B acts on named arithmetic instances. The NF and TT*
formulas must be provided by a proof arithmetization. The standard
comparison in `standardNF` alone would not identify their behavior at
nonstandard proof numbers.

There is no instance of `Reduction` or `CheckerLaws` supplied here.
-/

namespace BoffaF.Obstruction.PA
open FirstOrder Language StrictHomogeneity

/-- A formalization of the Specker direction would have to produce this
specific PA derivation. Both formulas are arithmetic, with the same
language, proof calculus and induction scheme used for the converse. -/
def SpeckerStep (nf tt : Predicate) : Prop :=
  Ground.Derivation (theory ∪ {((con tt).imp (con nf)).not}) []

/-- Requirements on the decoder. The same decoded syntax must work for
every tower. The least witness is fixed as a whole. No assumption that
all internal numbers are individually fixed occurs here. -/
structure Reduction (nf tt : Predicate) where
  standardNF : (∃ p : ℕ, standard nf p) ↔ Ground.Derivation WeakBoffa.NFTheory []
  specker : SpeckerStep nf tt
  decode : ∀ D : BM, NatIn D → ProofTrace D
  derivation : ∀ (D : BM) (p : NatIn D),
    predHolds D tt p → (decode D p).IsRefutation
  readings : ∀ (D : BM) (c : Chain D) (p : NatIn D),
    predHolds D tt p → c.J.act p = p → Nonempty (Fragment c (decode D p))

variable {nf tt : Predicate} {C : Checker}

theorem standard_nf (R : Reduction nf tt) :
    (ℕ ⊨ con nf) ↔ Ground.Consistent WeakBoffa.NFTheory := by
  unfold Ground.Consistent
  rw [← R.standardNF, not_exists]
  unfold con Sentence.Realize Formula.Realize
  rw [BoundedFormula.realize_all]
  apply forall_congr'
  intro i
  rw [BoundedFormula.realize_not]
  exact not_congr (iff_of_eq (congrArg₂ (BoundedFormula.Realize _)
    (Subsingleton.elim _ _) (by funext k; fin_cases k; rfl)))

/-- The ordinary external implication concerns the standard model only. -/
theorem standard_forward (R : Reduction nf tt) (L : CheckerLaws C) :
    ℕ ⊨ (con (refutation C)).imp (con nf) := by
  apply (Sentence.realize_imp _).mpr
  intro h
  exact (standard_nf R).2 (MacLane.conNF_of_conBoffaMacLane ((standard_source L).1 h))

theorem no_typed_proof (R : Reduction nf tt) (D : BM) :
    NatIn D ⊨ con tt := by
  apply (con_iff D tt).2
  intro p hp
  obtain ⟨c⟩ := chain_exists D
  obtain ⟨m,least⟩ := least_proof D tt ⟨p,hp⟩
  have fixed : c.J.act m = m :=
    first_fixed c.J (pred_auto D c.j c.auto tt) least
  obtain ⟨F⟩ := R.readings D c m least.1 fixed
  exact F.no_refutation (R.derivation D m least.1)

theorem internal_nf (R : Reduction nf tt) :
    ProvesB (conSentence (interpret nf)) := by
  apply (proves_iff_models _).mpr
  intro D
  apply (con_interpret D nf).mpr
  have h := transport ((con tt).imp (con nf)) R.specker D
  exact (Sentence.realize_imp _).mp h (no_typed_proof R D)

/-- In a countermodel the arithmetic of D can contain a purported
refutation of B even though the external theory is consistent. -/
theorem reverse_countermodel (R : Reduction nf tt) (L : CheckerLaws C)
    (hc : Ground.Consistent B) :
    ∃ D : BM, (NatIn D ⊨ con nf) ∧ ¬ (NatIn D ⊨ con (refutation C)) := by
  classical
  by_contra h
  apply checker_incompleteness L hc
  apply (proves_iff_models _).mpr
  intro D
  apply (con_interpret D _).mpr
  by_contra bad
  exact h ⟨D,(con_interpret D nf).mp ((proves_iff_models _).mp (internal_nf R) D),bad⟩

/-- Conditional obstruction for B itself. -/
theorem reverse_unprovable_B (R : Reduction nf tt) (L : CheckerLaws C)
    (hc : Ground.Consistent B) :
    ¬ ProvesB ((conSentence (interpret nf)).imp
      (conSentence (interpret (refutation C)))) := by
  intro proof
  obtain ⟨D,hn,hb⟩ := reverse_countermodel R L hc
  have imp := (Sentence.realize_imp _).mp ((proves_iff_models _).1 proof D)
  exact hb ((con_interpret D _).1 (imp ((con_interpret D _).2 hn)))

/-- Conditional obstruction for the specific arithmetic sentence in PA.
The outstanding parameters are a proof reduction and the checker laws. -/
theorem reverse_unprovable (R : Reduction nf tt) (L : CheckerLaws C)
    (hc : Ground.Consistent B) :
    ¬ Ground.Derivation (theory ∪ {((con nf).imp (con (refutation C))).not}) [] :=
  fun proof => reverse_unprovable_B R L hc (transport_con nf (refutation C) proof)

end BoffaF.Obstruction.PA
