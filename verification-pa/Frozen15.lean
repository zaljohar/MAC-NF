import PAProof
set_option linter.concreteInstances false
/-! Lock 1. Fifteen frozen statements. Each is written out again here. -/
open FirstOrder Language PAProof
open StrictHomogeneity (WeakBoffa.NFTheory extensionalitySentence)
open BoffaF.Obstruction (PA.lang PA.theory)
namespace FrozenPA
theorem f01 :
    ((ℕ ⊨ conMac) ↔ Ground.Consistent ExactMac.Mac) ∧
    ((ℕ ⊨ conNF) ↔ Ground.Consistent StrictHomogeneity.WeakBoffa.NFTheory) ∧
    Provable (conMac.iff conNF) := PAProof.main
theorem f02 : Ground.Derivation (PA.theory ∪ {(conMac.iff conNF).not}) [] := pa_proves
theorem f03 : Ground.Derivation (PA.theory ∪ {(conMac.imp conNF).not}) [] := pa_proves_mac_nf
theorem f04 : Ground.Derivation (PA.theory ∪ {(conNF.imp conMac).not}) [] := pa_proves_nf_mac
theorem f05 : (ℕ ⊨ conMac) ↔ Ground.Consistent ExactMac.Mac := conMac_true
theorem f06 : (ℕ ⊨ conNF) ↔ Ground.Consistent StrictHomogeneity.WeakBoffa.NFTheory := conNF_true
theorem f07 {σ : PA.lang.Sentence} (h : ∀ [Gnd], N ⊨ σ) : Provable σ := provable_of_true h
section
variable [G : Gnd]
theorem f08 : Con Fml0 AxMac ↔ Con Fml0 AxNF := mac_iff_nf
theorem f09 : Con Fml0 AxMac → Con Fml0 (fun a => a = PAProof.code six) := six_of_mac
theorem f10 : Con Fml0 (fun a => a = PAProof.code six) → Con Fml0 AxNF := nf_of_six
theorem f11 : Con Fml0 AxNF → Con Fml0 AxMac := mac_of_nf
theorem f12 : (N ⊨ conMac) ↔ Con Fml0 AxMac := conMac_iff'
theorem f13 : (N ⊨ conNF) ↔ Con Fml0 AxNF := conNF_iff'
theorem f14 {a : N} : AxNF a ↔ a = PAProof.code extensionalitySentence ∨
    ∃ b s t, a = Cmp b ∧ St b (pr (s + 1) (pr 0 t)) := axNF_iff
theorem f15 {a : N} : AxMac a ↔ (∃ σ ∈ macL, a = PAProof.code σ) ∨
    ∃ b t, a = Spn b ∧ Dl b (pr 1 (pr 0 t)) := axMac_iff
end
end FrozenPA
