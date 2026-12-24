import MacAndNF
open StrictHomogeneity ExactMac FirstOrder Language

-- A proof of True cannot stand in for the main theorem.
example : Ground.Consistent Mac ↔ Ground.Consistent WeakBoffa.NFTheory := by
  fail_if_success exact True.intro
  exact MacAndNF.equiconsistent

-- An implication cannot silently stand in for an equivalence.
example : Ground.Consistent Mac ↔ Ground.Consistent WeakBoffa.NFTheory := by
  fail_if_success exact MacToNF.consistency
  fail_if_success exact NFToMac.consistency
  exact MacAndNF.equiconsistent

-- An expanded Boffa hypothesis cannot be silently substituted for Mac.
example : Ground.Consistent Mac → Ground.Consistent WeakBoffa.NFTheory := by
  fail_if_success exact MacLane.conNF_of_conBoffaMacLane
  exact MacToNF.consistency

-- Refutation theory is not just True or a model-existence definition.
example : Ground.Consistent Mac = (¬ Ground.Derivation Mac []) := by
  fail_if_success exact (rfl : Ground.Consistent Mac = True)
  rfl

example : ¬ ∃ ρ, Typed none (.neg (.mem (.var 0) (.var 0)) : Fml Empty 1) ρ :=
  SemanticTests.russell_rejected

example : ¬ ∃ ρ, Typed none
    (.imp (.equal (.var 0) (.var 1)) (.mem (.var 0) (.var 1)) : Fml Empty 2) ρ :=
  SemanticTests.conflicting_levels_rejected

example : ¬ BoundedBoffa.Delta0 (.all .bot : Fml Empty 0) := by intro h; cases h

example : BoundedBoffa.Delta0 (.all (.imp (.mem (.var 1) (.var 0)) .bot) : Fml Empty 1) :=
  .ball (.var 0) .bot

example : ¬ BoundedBoffa.Delta0 (.all (.imp (.mem (.var 0) (.var 0)) .bot) : Fml Empty 0) := by
  intro h
  obtain ⟨a⟩ := SourceTests.guard_from_outer_context _ h
  cases a with
  | constant c => exact c.elim
  | var i => exact i.elim0

example : Typed none (.imp (.all (.mem (.var 0) (.var 1)))
    (.all (.mem (.var 1) (.var 0))) : Fml Empty 1) (fun _ => 0) :=
  TransferTests.independent_binders

example : ¬ Ground.Consistent ({.falsum} : WeakBoffa.NFLanguage.Theory) :=
  fun h => h (Ground.refute_falsum (by simp))
