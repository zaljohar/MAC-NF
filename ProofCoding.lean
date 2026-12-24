import ProofCoding.Unbounded
import ProofCoding.Shape
import ProofCoding.Translate

/-!
# Arithmetic obstruction, with the concrete checking programs

The import graph from this root includes both the executable tableau
checkers and the bounded arithmetic verifiers. The main question is
`Obstruction` below. The hypotheses of the conditional theorems are
genuine mathematical requirements. In particular they must not be
inferred from agreement of proof systems on standard numbers.
-/

namespace ProofCoding.Barrier
open FirstOrder Language StrictHomogeneity BoffaF.Obstruction
open BoffaF.Obstruction.PA BoffaF.Obstruction.PA.Macro

set_option maxHeartbeats 6000000
set_option maxRecDepth 14000

/-- The requested unbounded conclusion for the original falsity query. -/
def Obstruction : Prop :=
  ¬ PAProves (reverseSentence nf ordinary) ∧
  ¬ PAProves (comparison nf ordinary)

/-- Eliminate the final computation cut on the least diagonal certificate.
Its input contains a fact larger than every numeral. Both the input and
the output use exactly the ordinary B program, with different goals. -/
def EliminateAtLeast : Prop :=
  ∀ (D : BM) (p : NatIn D),
    First (predHolds D (finishCode Program.source)) p →
    (∀ c : Chain D, c.J.act p = p) →
    Internal.LargeRun D Program.bRules (Internal.DiagGoal D) p →
    ∃ q : NatIn D, Internal.Certificate D Program.bRules
      (numeral D (Num.solves (Naming.code (⊥ : Predicate)) 0)) q

/-- Only an NF run at the least accepted bound needs to be translated.
The conclusion is a certificate in the selected validated typed system.
In particular, no assumption here identifies a row tag with a valid
axiom. Its validator must also satisfy Shape.Laws. -/
def TranslateAtLeast (Q : lang.BoundedFormula Empty 7) : Prop :=
  ∀ (D : BM) (c : Chain D) (m : NatIn D),
    First (predHolds D nf) m → c.J.act m = m →
    Internal.LargeRun D Program.nfRules (numeral D Program.nfGoal) m →
    ∃ t, predHolds D (Shape.validated Q) t

theorem eliminate_of_expansion (X : NonstandardExpansion Program.source) :
    EliminateAtLeast := by
  intro D p hp _ run
  have above : ∀ n : ℕ, p ≠ numeral D n := by
    obtain ⟨a,ha,b,_,l,_,_,_,i,_,z,hz,great,_⟩ := run
    intro n e
    exact (great n).not_ge ((Internal.beta_bound D hz).trans (ha.trans e.le))
  obtain ⟨q,hq⟩ := X D p above hp.1
  exact ⟨q,(Internal.ordinary_cert D q).mp hq⟩

theorem translate_of_specker {Q : lang.BoundedFormula Empty 7}
    (s : SpeckerStep nf (Shape.validated Q)) : TranslateAtLeast Q := by
  intro D _ m hm _ _
  by_contra absent
  have ct := (con_iff D (Shape.validated Q)).mpr (fun t ht => absent ⟨t,ht⟩)
  have h := transport ((con (Shape.validated Q)).imp (con nf)) s D
  exact (con_iff D nf).mp ((Sentence.realize_imp _).mp h ct) m hm.1

/-- The typed proof obstruction is applied only after validation and
minimization. The shape test by itself checks neither the truth of a
base occurrence nor the effect of raising the type indices. -/
theorem typed_safe {Q : lang.BoundedFormula Empty 7}
    (laws : Shape.Laws Q) (D : BM) : NatIn D ⊨ con (Shape.validated Q) := by
  apply (con_iff D _).mpr
  intro t ht
  obtain ⟨c⟩ := chain_exists D
  obtain ⟨w,hw⟩ := least_proof D (Shape.validated Q) ⟨t,ht⟩
  have fixed := first_fixed c.J (pred_auto D c.j c.auto _) hw
  obtain ⟨f⟩ := Shape.validated_readings Q laws D c w hw.1 fixed
  exact f.no_refutation (Shape.validated_derivation Q D w hw.1)

theorem nf_safe {Q : lang.BoundedFormula Empty 7}
    (laws : Shape.Laws Q) (translate : TranslateAtLeast Q)
    (D : BM) : NatIn D ⊨ con nf := by
  apply (con_iff D _).mpr
  intro p hp
  obtain ⟨c⟩ := chain_exists D
  obtain ⟨m,hm⟩ := least_proof D nf ⟨p,hp⟩
  have fixed := first_fixed c.J (pred_auto D c.j c.auto _) hm
  obtain ⟨t,ht⟩ := translate D c m hm fixed (Internal.nf_large D hm.1)
  exact (con_iff D _).mp (typed_safe laws D) t ht

/-- Conditional reduction to two proof operations and typed validation.
See the types of the three premises. -/
theorem conditional {Q : lang.BoundedFormula Empty 7}
    (laws : Shape.Laws Q) (translate : TranslateAtLeast Q)
    (expand : EliminateAtLeast) (hc : Ground.Consistent B) : Obstruction := by
  obtain ⟨D,p,hp,_,fixed⟩ := least_finish hc
  obtain ⟨q,hq⟩ := expand D p hp fixed (Internal.finish_large D hc hp.1)
  exact both_excluded D (nf_safe laws translate D)
    (fun h => (con_iff D _).mp h q ((Internal.ordinary_cert D q).mpr hq))

/-- The extended calculus accepts the computation cut directly and
therefore needs no conversion to an ordinary tableau. -/
theorem conditional_computation {Q : lang.BoundedFormula Empty 7}
    (laws : Shape.Laws Q) (translate : TranslateAtLeast Q)
    (hc : Ground.Consistent B) :
    ¬ PAProves (reverseSentence nf Computation.verifier) ∧
    ¬ PAProves (comparison nf Computation.verifier) := by
  obtain ⟨D,p,_,_,hp⟩ := Computation.counter hc
  exact both_excluded D (nf_safe laws translate D)
    (fun h => (con_iff D _).mp h p hp)

/-- The original proof interface instantiated with the concrete source
and NF programs. No correctness axiom for either program occurs here. -/
theorem via_specker {Q : lang.BoundedFormula Empty 7}
    (laws : Shape.Laws Q) (sp : SpeckerStep nf (Shape.validated Q))
    (expand : NonstandardExpansion Program.source) (hc : Ground.Consistent B) :
    (ℕ ⊨ comparison nf ordinary) ∧ Obstruction :=
  bounded_comparison (Shape.reduction Q laws Num.target_standard sp)
    Program.source_bounded diagonal falsity expand hc

end ProofCoding.Barrier
