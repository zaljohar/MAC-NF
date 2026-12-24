import PAProof.Final

/-! # PA proves that Mac is consistent if and only if NF is consistent -/

open FirstOrder Language

/-- The two arithmetical sentences have their intended meaning at the ordinary
numbers, and PA proves that they are equivalent. -/
theorem PAProof.main :
    ((ℕ ⊨ PAProof.conMac) ↔ Ground.Consistent ExactMac.Mac) ∧
    ((ℕ ⊨ PAProof.conNF) ↔ Ground.Consistent StrictHomogeneity.WeakBoffa.NFTheory) ∧
    PAProof.Provable (PAProof.conMac.iff PAProof.conNF) :=
  ⟨PAProof.conMac_true, PAProof.conNF_true, PAProof.pa_proves⟩

#print axioms PAProof.main
