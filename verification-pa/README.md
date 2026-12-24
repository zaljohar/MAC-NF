# The five locks and D1-D7 for the PA theorem

These checks follow the independent verification of the first theorem
(folder `verification`, release v1.0). They are written again for

    PAProof.main : PA proves Con(Mac) <-> Con(NF), and the two arithmetical
    sentences are true in the ordinary numbers exactly when Mac and NF are consistent.

Run `bash verification-pa/verify.sh`. GitHub runs it on this branch.

## The five locks
1. **Frozen statements.** Fifteen statements written out again (`Frozen15.lean`).
2. **Fresh build and semantic checks**, at trust level 0.
3. **Principles.** Every declaration of the 163 files uses only `propext`,
   `Classical.choice` and `Quot.sound` (`AxiomScan.lean`).
4. **Separate checkers.** `PAProof.main`, both directions and `mac_iff_nf` go through six
   checkers: Lean, Lean paranoid, Lean4Lean, Nanoda, Con-Leche, Con-Ron. Every declaration of the
   project goes through two of them.
5. **Frozen sources and attempts to cheat.** `proof-sources.sha256`, `source_scan.py`, and twelve
   attempts in `AdversarialAudit.lean`.

## The semantic checks (`SemanticAudit.lean`)
- **D1. The language and axioms are those of PA.** The language has 0, successor, + and · only.
  `d1_pa`: a structure satisfies the theory exactly when the six usual axioms hold, with induction for
  every formula with parameters. So the theory is not stronger than PA.
- **D2. What the two sentences say.** In every model of PA: no coded finite sequence, each line
  following by a rule from earlier lines, ends in the closed empty branch.
- **D3. Full schemes.** In every model of PA, every stratified comprehension axiom is an axiom of the
  coded NF, and every bounded formula is accepted by the coded Separation. The only other axioms are
  the listed ones.
- **D4. No hidden hypothesis.** `d4_every_model`: in every model of PA the two sentences have the same
  truth value. The statement does not mention the working class `Gnd`.
- **D5. Induction.** In a general model induction is used only for properties given by a formula with
  parameters.
- **D6. Principles.** See lock 3.
- **D7. "PA proves" is an actual finite derivation.** `d7_expanded` shows the calculus. `d7_models`:
  provable is the same as true in every model of PA. `d7_finite`: finitely many axioms are used.
  `d7_recovers`: the first theorem follows from this one.

## What these checks do not do
They do not replace a person reading the rules in `PAProof/Calc.lean` and `PAProof/Theories.lean` to
see that they describe refutations in the natural way. They do not compare the written paper with the
Lean proof line by line. They were written by Claude, which also wrote the Lean proof, so they are not
an audit by an independent person. The checkers in lock 4 are separate programs.
