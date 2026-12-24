import ExactMac.Theory
import ExactMac.MacModel
import ExactMac.NFBridge

/-!
# External consistency of NF and of pure Mac with Rank

These are propositions of Lean. The proof constructs the two models
independently. The implications therefore work by weakening. This does
not give an arithmetized relative-consistency proof in PA.
-/

namespace ExactMac
open FirstOrder Language StrictHomogeneity

theorem macConsistency : Ground.Consistent Mac :=
  Ground.soundness (mac_sat.mpr macModel)

theorem conNF_of_conMac (_h : Ground.Consistent Mac) :
    Ground.Consistent WeakBoffa.NFTheory :=
  nfConsistency

theorem conMac_of_conNF (_h : Ground.Consistent WeakBoffa.NFTheory) :
    Ground.Consistent Mac :=
  macConsistency

theorem equiconsistency :
    Ground.Consistent WeakBoffa.NFTheory ↔ Ground.Consistent Mac :=
  ⟨conMac_of_conNF, conNF_of_conMac⟩

theorem no_refutation_iff :
    (¬ Ground.Derivation WeakBoffa.NFTheory []) ↔ (¬ Ground.Derivation Mac []) :=
  equiconsistency

theorem countable_models :
    (∃ D : Theory.ModelType.{0,0,0} WeakBoffa.NFTheory, Countable D) ∧
    (∃ D : Theory.ModelType.{0,0,0} Mac, Countable D) := by
  letI : Countable WeakBoffa.NFLanguage.Symbols := MacLane.target_countable
  exact ⟨Ground.countable_model nfConsistency, Ground.countable_model macConsistency⟩

end ExactMac
