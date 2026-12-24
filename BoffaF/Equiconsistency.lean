import BoffaF.Separation
import BoffaF.Incidence
import BoffaF.Forward

namespace BoffaF

/-- The external map matches copies of the same object at types zero and one.
The quotient itself uses different maps, namely the iterated singleton lifts. -/
theorem NF.expansion (M : NF) :
    Model M.Obj M.E M.S (graph (M.emb 0) (M.emb 1)) := by
  refine of_incidence M.N M.E M.S (M.emb 0) (M.emb 1)
    M.ext (M.emb_inj 0) M.at_zero (fun z a => M.members 0 a z) ?_
    M.extensional M.pairing M.unions M.powers M.separation M.quine
  intro y hy
  exact M.lower 0 y (fun z hz => (M.at_zero z).mp (hy z hz))

theorem boffaF_of_nf : HasNF → HasBoffaF := by
  rintro ⟨A,N,h⟩
  let M : NF := ⟨A,N,h⟩
  exact ⟨M.Obj,M.E,M.S,graph (M.emb 0) (M.emb 1),M.expansion⟩

theorem models_iff : HasBoffaF ↔ HasNF :=
  ⟨nf_of_boffaF, boffaF_of_nf⟩

end BoffaF
