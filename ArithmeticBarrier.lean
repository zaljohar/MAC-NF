import ArithmeticBarrier.Macro

/-!
# The arithmetic question for Boffa–Mac Lane

Use the PA syntax and the actual finite tableau calculus of the supplied
sources. Here "PA proves φ" means a refutation of PA with ¬φ adjoined.

The two countermodel arguments below make different uses of proof coding.

1. For an alleged reverse proof, without a Specker step or a TT* decoder,
   locate a least NF witness. It must be nonstandard and fixed under the
   induced shift. No assertion is made that all nonstandard numbers are fixed.
2. Given the typed proof reduction, the diagonal argument excludes both
   the implication and the biconditional in PA. The same biconditional
   holds on the standard numbers if B is consistent.

The predicate and checker parameters of these theorems are essential.
This module does not implement a complete arithmetization of the three
proof systems.
-/

namespace BoffaF.Obstruction.PA
open FirstOrder Language StrictHomogeneity
open Macro

def PAProves (φ : lang.Sentence) : Prop :=
  Ground.Derivation (theory ∪ {φ.not}) []

def comparison (nf src : Predicate) : lang.Sentence :=
  (con nf).iff (con src)

def reverseSentence (nf src : Predicate) : lang.Sentence :=
  (con nf).imp (con src)

variable {nf tt src : Predicate} {C : Checker}

/-- The very same nonstandard countermodel excludes both PA proofs. -/
theorem both_excluded (D : BM) (hn : NatIn D ⊨ con nf)
    (hs : ¬ (NatIn D ⊨ con src)) :
    ¬ PAProves (reverseSentence nf src) ∧ ¬ PAProves (comparison nf src) := by
  constructor
  · intro proof
    exact hs ((Sentence.realize_imp _).mp (transport (reverseSentence nf src) proof D) hn)
  · intro proof
    exact hs (((Sentence.realize_iff _).mp (transport (comparison nf src) proof D)).mp hn)

/-- For ordinary checker laws and a typed reduction, spell out the
difference between truth on the natural numbers and PA provability. -/
theorem comparison_obstruction (R : Reduction nf tt) (L : CheckerLaws C)
    (hc : Ground.Consistent B) :
    (ℕ ⊨ comparison nf (refutation C)) ∧
    (¬ PAProves (reverseSentence nf (refutation C)) ∧
      ¬ PAProves (comparison nf (refutation C))) := by
  obtain ⟨D,hn,hb⟩ := reverse_countermodel R L hc
  refine ⟨?_,both_excluded D hn hb⟩
  apply (Sentence.realize_iff _).mpr
  exact ⟨fun _ => (standard_source L).mpr hc,
    fun h => (standard_nf R).mpr (MacLane.conNF_of_conBoffaMacLane
      ((standard_source L).mp h))⟩

/-- A bounded verifier is absolute at every standard numeral. -/
theorem numeral_test (h : BoundedMatrix nf) (D : BM) (n : ℕ) :
    predHolds D nf (numeral D n) ↔ standard nf n := by
  have he : numeral D ∘ (Empty.elim : Empty → ℕ) = Empty.elim := Subsingleton.elim _ _
  have hv : numeral D ∘ ![n] = ![numeral D n] := by
    funext i
    fin_cases i
    rfl
  have ht := h.transfer D Empty.elim ![n]
  rw [he,hv] at ht
  exact ht

/-- This record describes an obstruction that any proposed PA converse
has to face. All the data are on one arithmetic reduct. -/
structure Critical (nf src : Predicate) (D : BM) (c : Chain D) (m : NatIn D) : Prop where
  sourceFails : ¬ (NatIn D ⊨ con src)
  least : First (predHolds D nf) m
  nonstandard : ∀ n : ℕ, m ≠ numeral D n
  fixed : c.J.act m = m

/-- No assumption on TT*, its arithmetization or its semantics enters
this step. Standard soundness of the NF verifier is only used to exclude
numerals. -/
theorem critical_in (D : BM) (hbad : ¬ (NatIn D ⊨ con src))
    (matrix : BoundedMatrix nf)
    (sound : ∀ n : ℕ, standard nf n → Ground.Derivation WeakBoffa.NFTheory [])
    (reverse : NatIn D ⊨ reverseSentence nf src) :
    ∃ (c : Chain D) (m : NatIn D), Critical nf src D c m := by
  classical
  have existsBad : ∃ i, predHolds D nf i := by
    by_contra none
    exact hbad ((Sentence.realize_imp _).mp reverse ((con_iff D nf).mpr
      (fun i hi => none ⟨i,hi⟩)))
  obtain ⟨m,hm⟩ := least_proof D nf existsBad
  obtain ⟨c⟩ := chain_exists D
  refine ⟨c,m,hbad,hm,?_,first_fixed c.J (pred_auto D c.j c.auto nf) hm⟩
  intro n eq
  have test := hm.1
  rw [eq] at test
  have conNF := Ground.soundness (MacLane.modelTransfer ⟨D⟩)
  exact conNF (sound n ((numeral_test matrix D n).mp test))

/-- With an ordinary source proof checker, every alleged PA reverse
proof gives such a witness. The same reasoning applies to the reverse
half of an alleged PA equivalence. -/
theorem critical_of_pa (L : CheckerLaws C) (hc : Ground.Consistent B)
    (matrix : BoundedMatrix nf)
    (sound : ∀ n : ℕ, standard nf n → Ground.Derivation WeakBoffa.NFTheory [])
    (proof : PAProves (reverseSentence nf (refutation C)) ∨
      PAProves (comparison nf (refutation C))) :
    ∃ (D : BM) (c : Chain D) (m : NatIn D), Critical nf (refutation C) D c m := by
  classical
  have fails : ∃ D : BM, ¬ (NatIn D ⊨ con (refutation C)) := by
    by_contra no
    apply checker_incompleteness L hc
    apply (proves_iff_models _).mpr
    intro D
    apply (con_interpret D _).mpr
    by_contra bad
    exact no ⟨D,bad⟩
  obtain ⟨D,hD⟩ := fails
  refine ⟨D,critical_in D hD matrix sound ?_⟩
  rcases proof with imp | iffProof
  · exact transport (reverseSentence nf (refutation C)) imp D
  · apply (Sentence.realize_imp _).mpr
    exact ((Sentence.realize_iff _).mp (transport (comparison nf (refutation C)) iffProof D)).mp

/-- Version using a bounded B checker and conversion only on nonstandard
proof codes. It refers to the original consistency sentence. -/
theorem bounded_comparison (R : Reduction nf tt) (matrix : BoundedMatrix C)
    (d : DiagonalQuery C) (o : OrdinaryQuery C) (expand : NonstandardExpansion C)
    (hc : Ground.Consistent B) :
    (ℕ ⊨ comparison nf (refutation C)) ∧
    (¬ PAProves (reverseSentence nf (refutation C)) ∧
      ¬ PAProves (comparison nf (refutation C))) := by
  obtain ⟨D,p,hp,hfinish⟩ := countermodel_nonstandard matrix d hc
  obtain ⟨q,hq⟩ := expand D p hp hfinish
  have hn := (con_interpret D nf).mp ((proves_iff_models _).mp (internal_nf R) D)
  have hb : ¬ (NatIn D ⊨ con (refutation C)) := fun h =>
    (con_iff D _).mp h q hq
  refine ⟨?_,both_excluded D hn hb⟩
  have std := (bounded_standard_consistency matrix d o).1
  apply (Sentence.realize_iff _).mpr
  exact ⟨fun _ => std.mpr hc,
    fun h => (standard_nf R).mpr (MacLane.conNF_of_conBoffaMacLane (std.mp h))⟩

end BoffaF.Obstruction.PA
