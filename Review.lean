import ExactMac
import Relative
import MacToNF
import NFToMac
import MacAndNF
import ShiftBarrier
import ArithmeticBarrier
import ProofCoding
import ProofCoding.Reduced

/-!
Optional review commands. Read the printed types as well as the axiom
lists. The conditional results retain explicit mathematical premises.
-/

#check ExactMac.equiconsistency
#check ExactMac.conNF_of_conMac
#check ExactMac.conMac_of_conNF
#print axioms ExactMac.nfConsistency
#print axioms ExactMac.macConsistency
#print axioms ExactMac.equiconsistency
#print axioms ExactMac.countable_models

#check ExactMac.seven_of_scott
#check ExactMac.nf_on_scott_points
#check ExactMac.via_macF
#print axioms ExactMac.via_macF
#print axioms ExactMac.nf_on_points
#print axioms ExactMac.finite_macF_iff

#check ShiftBarrier.graph_refutation
#check ShiftBarrier.neither_expansion
#print axioms ShiftBarrier.graph_refutation
#print axioms ShiftBarrier.neither_expansion
#print axioms ShiftBarrier.descending_chain

open BoffaF.Obstruction.PA
#print BoffaF.Obstruction.PA.Reduction
#print BoffaF.Obstruction.PA.CheckerLaws
#check comparison_obstruction
#check critical_of_pa
#check bounded_comparison
#print axioms comparison_obstruction
#print axioms critical_of_pa
#print axioms bounded_comparison

-- Concrete proof syntax and the two numerical programs
#check ProofCoding.Tableau.acceptB_iff
#check ProofCoding.Tableau.acceptNF_iff
#check ProofCoding.Num.source_instances
#check ProofCoding.Num.target_standard
#check ProofCoding.Barrier.standard_meanings
#check ProofCoding.Barrier.standard_comparison
#print axioms ProofCoding.Num.source_instances
#print axioms ProofCoding.Num.target_standard
#print axioms ProofCoding.Barrier.standard_meanings

-- Nonstandard interpretation and the extent of the translations
#check ProofCoding.Internal.checker_cert
#check ProofCoding.Internal.cert_sound_capped
#check ProofCoding.Internal.reflect_capped
#check ProofCoding.Internal.expand_small
#check ProofCoding.Internal.nf_line
#check ProofCoding.Barrier.large_alternatives
#print axioms ProofCoding.Internal.reflect_capped
#print axioms ProofCoding.Barrier.large_alternatives

-- Two separate extensions of the original falsity query
#check ProofCoding.Barrier.extended_second_PA
#check ProofCoding.Computation.replay
#check ProofCoding.Computation.standard_correct
#check ProofCoding.Computation.second
#check ProofCoding.Computation.prefix_obstruction
#print axioms ProofCoding.Computation.second
#print axioms ProofCoding.Computation.prefix_obstruction

-- All remaining conditions must be read as part of the type
#print ProofCoding.Barrier.Obstruction
#print Shape.Laws
#print ProofCoding.Barrier.TranslateAtLeast
#print ProofCoding.Barrier.EliminateAtLeast
#check ProofCoding.Barrier.conditional
#check ProofCoding.Barrier.conditional_computation
#check ProofCoding.Barrier.via_specker
#print axioms ProofCoding.Barrier.conditional
#print axioms ProofCoding.Barrier.via_specker

#check ProofCoding.Translate.ordinary_iff
#check ProofCoding.Translate.target_iff
#check ProofCoding.Translate.expand_spec
#check ProofCoding.Translate.eliminate_spec
#print axioms ProofCoding.Translate.expand_spec
#print axioms ProofCoding.Translate.eliminate_spec

-- The remaining premises in reduced form (ProofCoding/Reduced.lean)
#print ProofCoding.Barrier.ProvesConNF
#print ProofCoding.Barrier.SecondOrdinary
#check ProofCoding.Barrier.typed_premises_iff
#check ProofCoding.Barrier.second_of_eliminate
#check ProofCoding.Barrier.obstruction_of
#check ProofCoding.Barrier.obstruction_computation
#print axioms ProofCoding.Barrier.typed_premises_iff
#print axioms ProofCoding.Barrier.obstruction_of
#print axioms ProofCoding.Barrier.obstruction_computation
#print axioms ExactMac.BackForth.iso
#print axioms ExactMac.Splitting.extension
#print axioms ExactMac.transfer
#print axioms ExactMac.macF_iff_mac_and_nf

-- From an arbitrary model of Mac, with no external model
#check @ExactMac.nf_of_mac_model
#check @ExactMac.macF_from_mac
#check @ExactMac.nf_from_mac
#print axioms ExactMac.nf_of_mac_model
#print axioms ExactMac.macF_equiconsistent_mac

-- From an arbitrary model of NF, and the combined statement
#check @ExactMac.Typed.univ_infinite
#check @ExactMac.mac_of_nf_model
#check @ExactMac.mac_equiconsistent_nf
#check @ExactMac.all_equiconsistent
#print axioms ExactMac.mac_of_nf_model
#print axioms ExactMac.all_equiconsistent

-- Lemma 7 of the PA draft, for every number n of a model of Mac at once
#print ExactMac.Internal.Uniform.IsTower
#print ExactMac.Internal.Uniform.ISys
#print ExactMac.Internal.Uniform.Iso
#print ExactMac.Internal.Uniform.Lemma7
#check @ExactMac.lemma7
#check @ExactMac.Internal.Uniform.tower_exists
#check @ExactMac.nf_of_lemma7
#print axioms ExactMac.lemma7
#print axioms ExactMac.nf_of_lemma7

-- Lemma 11: the short list of sentences and the recursion on the formula
#print ShortList.FinList
#check @ShortList.finList
#check @ShortList.FinList.decide
#check @ShortList.FinList.full
#print axioms ShortList.FinList.full
#print axioms ShortList.nf_of_six

-- From Mac to NF in one chain
#print ExactMac.Solution
#check @MacToNF.mac_to_bijection
#check @MacToNF.bijection_to_six
#check @MacToNF.six_to_nf
#check @MacToNF.model
#check @MacToNF.consistency
#print axioms MacToNF.consistency

-- From NF to Mac in one chain, and the two directions together
#check @NFToMac.nf_to_six
#check @NFToMac.universe_infinite
#check @NFToMac.numbers
#check @NFToMac.levels
#check @NFToMac.levels_to_mac
#check @NFToMac.model
#check @NFToMac.consistency
#check @MacAndNF.equiconsistent
#print axioms NFToMac.consistency
#print axioms MacAndNF.equiconsistent
