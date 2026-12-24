import ProofCoding

/-!
# What is left to prove, in two sentences

The premises of `Barrier.conditional` can be restated without a typed
validator. The pair `Shape.Laws Q`, `TranslateAtLeast Q` has a solution Q
exactly when B proves the arithmetic consistency sentence for NF. The
premise `EliminateAtLeast` is used only to obtain that B does not prove its
own ordinary consistency sentence.

No theorem below proves either of these two statements. They are
hypotheses, or appear on one side of an equivalence.
-/

namespace ProofCoding.Barrier
open FirstOrder Language StrictHomogeneity BoffaF.Obstruction
open BoffaF.Obstruction.PA BoffaF.Obstruction.PA.Macro

/-- First remaining statement: B proves Con(NF) for the concrete checker. -/
def ProvesConNF : Prop := ProvesB (conSentence (interpret nf))

/-- Second remaining statement: the second incompleteness conclusion for
the ordinary B checker, without the extra computation cut. -/
def SecondOrdinary : Prop := ¬ ProvesB (conSentence (interpret ordinary))

theorem provesConNF_iff : ProvesConNF ↔ ∀ D : BM, NatIn D ⊨ con nf :=
  (proves_iff_models _).trans (forall_congr' fun D => con_interpret D nf)

/-- The two typed premises together say exactly that B proves Con(NF).
From right to left the validator which rejects everything suffices, so all
of the content is in the consistency statement. -/
theorem typed_premises_iff :
    (∃ Q : lang.BoundedFormula Empty 7, Shape.Laws Q ∧ TranslateAtLeast Q) ↔ ProvesConNF := by
  constructor
  · rintro ⟨Q,laws,translate⟩
    exact provesConNF_iff.mpr (nf_safe laws translate)
  · intro h
    refine ⟨⊥,fun _ _ _ _ hq => hq.elim,?_⟩
    intro D _ m hm _ _
    exact ((con_iff D nf).mp (provesConNF_iff.mp h D) m hm.1).elim

theorem second_of_eliminate (expand : EliminateAtLeast) (hc : Ground.Consistent B) :
    SecondOrdinary := by
  intro h
  obtain ⟨D,p,hp,_,fixed⟩ := least_finish hc
  obtain ⟨q,hq⟩ := expand D p hp fixed (Internal.finish_large D hc hp.1)
  exact (con_iff D _).mp ((con_interpret D ordinary).mp ((proves_iff_models _).mp h D)) q
    ((Internal.ordinary_cert D q).mpr hq)

/-- The requested obstruction from the two remaining statements. -/
theorem obstruction_of (h : ProvesConNF) (second : SecondOrdinary) : Obstruction := by
  classical
  have fails : ∃ D : BM, ¬ (NatIn D ⊨ con ordinary) := by
    by_contra no
    apply second
    apply (proves_iff_models _).mpr
    intro D
    apply (con_interpret D ordinary).mpr
    by_contra bad
    exact no ⟨D,bad⟩
  obtain ⟨D,hD⟩ := fails
  exact both_excluded D (provesConNF_iff.mp h D) hD

/-- For the calculus with the checked computation cut, the second statement
is already a theorem. Only B proves Con(NF) remains. -/
theorem obstruction_computation (h : ProvesConNF) (hc : Ground.Consistent B) :
    ¬ PAProves (reverseSentence nf Computation.verifier) ∧
    ¬ PAProves (comparison nf Computation.verifier) := by
  obtain ⟨D,p,_,_,hp⟩ := Computation.counter hc
  exact both_excluded D (provesConNF_iff.mp h D) (fun k => (con_iff D _).mp k p hp)

end ProofCoding.Barrier
