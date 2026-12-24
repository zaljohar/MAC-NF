import Consistency
import TransferTests

/-!
# The pure membership reduct

The language contains just membership and equality. The source of the
image is precisely the inductively specified set of base axioms in MacLane.
In particular there is no symbol for a shift, an external bijection, or a
satisfaction predicate. Both sides use the same ground tableau calculus.
-/

namespace ExactMac
open FirstOrder Language StrictHomogeneity

abbrev NF : WeakBoffa.NFLanguage.Theory := WeakBoffa.NFTheory
def Mac : WeakBoffa.NFLanguage.Theory := WeakBoffa.nfFormula '' MacLane.base
abbrev BoffaMac := MacLane.boffa

def HasMac : Prop :=
  ∃ (M : Type) (E : M → M → Prop), Nonempty M ∧ MacLane.BaseProperties E

theorem exact_mac (D : Type) [WeakBoffa.NFLanguage.Structure D] :
    D ⊨ Mac ↔ MacLane.BaseProperties (SemanticTests.R D) := by
  rw [Theory.model_iff, ← MacLane.eval_base]
  constructor
  · intro h φ hφ
    exact (SemanticTests.sentence D φ).mp (h _ ⟨φ,hφ,rfl⟩)
  · rintro h _ ⟨φ,hφ,rfl⟩
    exact (SemanticTests.sentence D φ).mpr (h φ hφ)

theorem mac_sat : Mac.IsSatisfiable ↔ HasMac := by
  constructor
  · rintro ⟨D⟩
    exact ⟨D, SemanticTests.R D, inferInstance,
      (exact_mac D).mp (inferInstance : D ⊨ Mac)⟩
  · rintro ⟨M,E,ne,h⟩
    letI : Nonempty M := ne
    letI := WeakBoffa.nfStructure E
    haveI : M ⊨ Mac := (exact_mac M).mpr h
    exact Theory.Model.isSatisfiable M

theorem mac_iff : Ground.Consistent Mac ↔ HasMac := by
  letI : Countable WeakBoffa.NFLanguage.Symbols := MacLane.target_countable
  exact (Ground.consistent_iff_satisfiable (T := Mac)).trans mac_sat

/-- Forget the automorphism on exactly the same underlying structure. -/
theorem mac_of_boffa (h : Ground.Consistent BoffaMac) :
    Ground.Consistent Mac := by
  obtain ⟨M,ne,E,hb,_,_,_⟩ :=
    MacLane.boffa_iff.mp (MacLane.source_consistency_iff.mp h)
  exact mac_iff.mpr ⟨M,E,ne,hb⟩

end ExactMac
