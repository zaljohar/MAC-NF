import MacAndNF

open StrictHomogeneity ExactMac FirstOrder Language

namespace IndependentAudit

-- Frozen public endpoints, separately typed.
theorem lock1_forward :
    Ground.Consistent ExactMac.Mac → Ground.Consistent WeakBoffa.NFTheory :=
  MacToNF.consistency
theorem lock1_reverse :
    Ground.Consistent WeakBoffa.NFTheory → Ground.Consistent ExactMac.Mac :=
  NFToMac.consistency
theorem lock1_equiv :
    Ground.Consistent ExactMac.Mac ↔ Ground.Consistent WeakBoffa.NFTheory :=
  MacAndNF.equiconsistent

-- Pure language and exact semantics.
theorem d1_symbols :
    ∀ s : WeakBoffa.NFLanguage.Symbols, s = .inr ⟨2, RelationSymbol.membership⟩ :=
  MacLane.target_symbols
theorem d2_mac (D : Type) [WeakBoffa.NFLanguage.Structure D] :
    D ⊨ ExactMac.Mac ↔ MacLane.BaseProperties (SemanticTests.R D) :=
  ExactMac.exact_mac D

theorem d3_nf (D : Type) [WeakBoffa.NFLanguage.Structure D] :
    D ⊨ WeakBoffa.NFTheory ↔
      (∀ a b : D, (∀ x, SemanticTests.R D x a ↔ SemanticTests.R D x b) → a = b) ∧
      (∀ n (φ : Fml Empty (n+1)), (∃ ρ, Typed none φ ρ) →
        ∀ w : Fin n → D, ∃ a : D, ∀ x : D,
          SemanticTests.R D x a ↔ φ.eval (SemanticTests.R D) Empty.elim (Fin.snoc w x)) :=
  SemanticTests.exact_target D

theorem d4_forward {M : Type} {E : M → M → Prop} (h : MacLane.BaseProperties E) :
    ∃ (X : Type) (R : X → X → Prop), CoherentTagged.NFModel R :=
  MacToNF.model h

theorem d4_reverse {A : Type} {R : A → A → Prop} (h : CoherentTagged.NFModel R) :
    ∃ (M : Type) (E : M → M → Prop), Nonempty M ∧ MacLane.BaseProperties E :=
  NFToMac.model h


-- Internal induction and recursion use only represented predicates and maps.
section
variable [G : ExactMac.Internal.Gnd]
theorem d5_mac_ind {P : ExactMac.Internal.N → Prop}
    (d : ExactMac.Internal.Dp P) (h0 : P ExactMac.Internal.zero)
    (hs : ∀ n, P n → P (ExactMac.Internal.S n)) (n : ExactMac.Internal.N) : P n :=
  ExactMac.Internal.ind d h0 hs n
end

section
variable [G : ExactMac.Typed.Gnd]
theorem d5_nf_ind {P : ExactMac.Typed.N → Prop}
    (d : ExactMac.Typed.Dp P) (h0 : P ExactMac.Typed.zero)
    (hs : ∀ n, P n → P (ExactMac.Typed.S n)) (n : ExactMac.Typed.N) : P n :=
  ExactMac.Typed.ind d h0 hs n
theorem d5_rank : MacLane.RankAxiom (ExactMac.Typed.Me (G := G)) :=
  ExactMac.Typed.properties.rank
end

#check ExactMac.Internal.iterate
#check ExactMac.Typed.iterate
#check ExactMac.Internal.comparisons
#check ExactMac.GraphLimit.solution_of_comparisons
#check BoffaF.NF.compileTyped
#check ExactMac.Typed.bounded
#check Ground.completeness
#check Ground.soundness
#print axioms d5_mac_ind
#print axioms d5_nf_ind
#print axioms d5_rank
#print axioms ExactMac.Internal.comparisons
#print axioms ExactMac.GraphLimit.solution_of_comparisons
#print axioms BoffaF.NF.full
#print axioms ExactMac.Typed.properties
#print axioms Ground.completeness
#print axioms Ground.soundness

-- No-refutation in both directions, with the actual calculus expanded.
theorem d7_refutations :
    (¬ Tableau.Refute (Ground.Bad ExactMac.Mac) Ground.supp Ground.inst []) ↔
    (¬ Tableau.Refute (Ground.Bad WeakBoffa.NFTheory) Ground.supp Ground.inst []) :=
  MacAndNF.equiconsistent

theorem nf_refutation_to_mac (h : Ground.Derivation WeakBoffa.NFTheory []) :
    Ground.Derivation ExactMac.Mac [] := by
  by_contra hn
  exact lock1_forward hn h

theorem mac_refutation_to_nf (h : Ground.Derivation ExactMac.Mac []) :
    Ground.Derivation WeakBoffa.NFTheory [] := by
  by_contra hn
  exact lock1_reverse hn h

-- Negative controls for the axiom schemes.
example : ¬ ∃ ρ, Typed none (.neg (.mem (.var 0) (.var 0)) : Fml Empty 1) ρ :=
  SemanticTests.russell_rejected
example : ¬ BoundedBoffa.Delta0 (.all .bot : Fml Empty 0) := by
  intro h
  cases h

#print axioms lock1_forward
#print axioms lock1_reverse
#print axioms lock1_equiv
#print axioms d1_symbols
#print axioms d2_mac
#print axioms d3_nf
#print axioms d4_forward
#print axioms d4_reverse
#print axioms d7_refutations
#print axioms nf_refutation_to_mac
#print axioms mac_refutation_to_nf

end IndependentAudit
