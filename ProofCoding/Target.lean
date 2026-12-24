import ProofCoding.AxSound
import ProofCoding.EmitNF
import ProofCoding.Tableau
import ExactMac.NFBridge

/-!
# The NF predicate on standard proof numbers

The proof of adequacy works uniformly from a model of the finite basis.
The external construction of a model is used only after adequacy has
been proved. In a source model the transfer theorem below concerns each
standard numeral separately.
-/

namespace ProofCoding.Num
open FirstOrder Language StrictHomogeneity
open BoffaF.Obstruction

set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

/-- The NF program has no extra sentence and introduces no auxiliary
relations after the common rules. -/
theorem nf_sound (M : AxSound.NFModel) {z : ℕ} (h : Derives Program.nfRules z) :
    (AxSound.nfModel M).fact (fun _ => True) (fun _ _ => True) z := by
  induction h with
  | step r hr v tests prev ih =>
    rw [Program.nfRules,List.mem_append,List.mem_singleton] at hr
    rcases hr with shared | rfl
    · exact (AxSound.nfModel M).shared_sound (fun _ => True) (fun _ _ => True)
        r shared v tests ih
    · exact ((AxSound.nfModel M).fact_ax (fun _ => True) (fun _ _ => True)
        (Expr.eval v Program.nfInput)).mpr (AxSound.nf_input M v)

/-- A model excludes the empty branch of the NF program. -/
theorem nf_no_closure (M : AxSound.NFModel) :
    ¬ Derives Program.nfRules Program.nfGoal := by
  intro h
  have closed := ((AxSound.nfModel M).fact_closes (fun _ => True)
    (fun _ _ => True) 0 0).mp (nf_sound M h)
  exact (AxSound.nfModel M).closed_zero closed trivial

/-- Both directions for the concrete finite-basis checker. -/
theorem target_basis :
    (∃ p : ℕ, PA.standard Program.target p) ↔ Ground.Derivation BoffaF.FO.nfTheory [] := by
  rw [Program.target_meaning]
  refine ⟨?_,embedNFBasis⟩
  intro h
  by_contra safe
  letI := BoffaF.FO.nf_countable
  obtain ⟨M⟩ := (Ground.consistent_iff_satisfiable (T := BoffaF.FO.nfTheory)).mp safe
  exact nf_no_closure M h

/-- The field called standardNF in the PA reduction, for the actual
stratified comprehension theory of this repository. -/
theorem target_standard :
    (∃ p : ℕ, PA.standard Program.target p) ↔ Ground.Derivation WeakBoffa.NFTheory [] := by
  constructor
  · intro h
    by_contra safe
    exact (Program.nf_basis_correct.mpr safe) (target_basis.mp h)
  · exact fun h => Program.target_meaning.mpr (embedNF h)

/-- Agreement with the checker on trees carrying explicit rule data. -/
theorem target_tableau :
    (∃ p : ℕ, PA.standard Program.target p) ↔
      ∃ t, ProofCoding.Tableau.checkNF t = true :=
  target_standard.trans ProofCoding.Tableau.acceptNF_iff.symm

theorem target_consistency_iff :
    (ℕ ⊨ PA.con Program.target) ↔ Ground.Consistent WeakBoffa.NFTheory := by
  unfold Ground.Consistent
  rw [← target_standard,not_exists]
  unfold PA.con Sentence.Realize Formula.Realize
  rw [BoundedFormula.realize_all]
  apply forall_congr'
  intro i
  rw [BoundedFormula.realize_not]
  exact not_congr (iff_of_eq (congrArg₂ (BoundedFormula.Realize _)
    (Subsingleton.elim _ _) (by funext k; fin_cases k; rfl)))

theorem target_consistent : ¬ ∃ p : ℕ, PA.standard Program.target p :=
  fun h => ExactMac.nfConsistency (target_standard.mp h)

theorem target_transfer (D : BM) (p : ℕ) :
    PA.predHolds D Program.target (PA.numeral D p) ↔ PA.standard Program.target p := by
  have he : PA.numeral D ∘ (Empty.elim : Empty → ℕ) = Empty.elim :=
    Subsingleton.elim _ _
  have hw : PA.numeral D ∘ ![p] = ![PA.numeral D p] := by
    funext k
    fin_cases k <;> rfl
  have h := Program.target_bounded.transfer D Empty.elim ![p]
  rw [he,hw] at h
  exact h

/-- This localizes a possible internal failure of consistency to a
nonstandard proof number. -/
theorem target_nonstandard (D : BM) {p : NatIn D}
    (h : PA.predHolds D Program.target p) :
    ∀ n : ℕ, p ≠ PA.numeral D n := by
  intro n e
  rw [e] at h
  exact target_consistent ⟨n,(target_transfer D n).mp h⟩

end ProofCoding.Num
