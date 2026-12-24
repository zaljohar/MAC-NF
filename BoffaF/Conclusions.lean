import BoffaF.Equiconsistency
import BoffaF.OriginalNF
import BoffaF.Syntax

/-!
# Equiconsistency in the supplied finite tableau calculus

The left hand side uses the original comprehension schema. The right
hand side is the theory in the expanded signature E, S, F. The finite
presentation is also available as a separate endpoint.
-/

namespace BoffaF
open StrictHomogeneity

theorem finite_basis_equiconsistency : FO.ConNF ↔ FO.ConBoffa :=
  (FO.transfer models_iff).symm

theorem equiconsistency :
    Ground.Consistent WeakBoffa.NFTheory ↔ Ground.Consistent FO.boffaTheory :=
  original_iff.trans (models_iff.symm.trans FO.conBoffa_iff.symm)

theorem conNF_of_conBoffaF :
    Ground.Consistent FO.boffaTheory → Ground.Consistent WeakBoffa.NFTheory :=
  equiconsistency.mpr

theorem conBoffaF_of_conNF :
    Ground.Consistent WeakBoffa.NFTheory → Ground.Consistent FO.boffaTheory :=
  equiconsistency.mp

end BoffaF
