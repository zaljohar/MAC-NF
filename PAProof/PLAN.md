# Plan: Lean proof of PA ⊢ Con(Mac) ↔ Con(NF)

PA ⊢ σ iff σ holds in every model N of PA (Ground.completeness). So fix any model N (`Gnd`), possibly nonstandard.

1. Base, World, Tactic: arithmetic of N; `Dp`/`Df` = definable over N with parameters; tactic `df`. Seq: beta coding, recursion.
2. Horn: finite rule lists compiled to an explicit PA formula; `Der rules x` in N: closed under rules, definable induction.
3. Calc: formulas are codes with de Bruijn indices; a node is (formula, environment list of parameters). LK tableau with cut.
   A theory = definable set of nodes. Truth: definable structure K + definable D(φ,w) obeying Tarski for ALL codes.
   sound: truth set making axioms true → Con. complete: Con → such K, D definable.
4. Cut elimination in N (rank induction, Lfp derivations), then: partial truth on subformulas of axioms → Con.
5. Mac→Six. K ⊨ Mac real structure (ExactMac.lemma7 applies). Inner statement Game(e,s): set Z of positions of length e.
   For each r∈N some closed system s with Game(num r). T* = Mac + constant (e,s), Game(e,s), e > num r all r∈N. Con by sound.
   complete gives K*, chain in Z gives f : points ≃ sets, E x y := x ∈ f y satisfies Six. Finish with 4.
6. Six→NF: complete, then D ⊨ σ_φ by N-induction on φ (paper Lemma/Prop 11), so all NF axioms true, sound.
7. NF→Mac: complete; levels D_i, G_i, i∈N; limit L; bounded truth via φ^(i); Rank; finish with 4.
8. At N = ℕ the sentences mean Ground.Consistent Mac / NFTheory (via 3 at ℕ). Final theorem.

## Revised design (supersedes 3, 4)
- No cut elimination. `Ref F T Γ`: signed tableau with cut where only formulas in the class F are added. F closed under subformulas.
  complete(F,T): ¬Ref nil → definable K + truth D for F-formulas, T true. sound(F,T): truth for F, T true → ¬Ref nil.
  Rank step: truth for F_n gives truth for F_{n+1} (one more connective), so C_n → C_{n+1}; N-induction on n. Every refutation lies in some F_n.
  F_0 = atoms+Δ0+non-formulas (Δ0 truth supplied for Mac). So: definable K + F_0-truth + T true, T ⊆ F_{n0} → Con T.
- formulas: bot, eq i j, mem i j, imp, all; env = pr-list, look nil i = 0; param 0 = free constant; fresh c > code of Γ.
  Atoms normalised to canonical atoms on [c,d]. Strat/Δ0 with flag/type lists (0 = unusable) so no renaming needed.
- Henkin: Γ_{k+1} from Γ_k deciding node k, witness c = code Γ. Definable recursion.
- Step 5 game: K-set Z(i,(I,J)) of matchings with i moves left. Finitely many classes: outer rep sequences by N-induction on rounds.
- Horn facts only for the explicit official sentence.

## Status and details (files: Base Arith World Tactic Seq Lists Rules Calc Truth Complete Raise done)
- Raise.consistent: truth for a class F ⊇ T (atoms in F) gives Con U T. Gnd.full: only for ℕ (all properties definable there).
- Theories.lean: official rule lists macR, nfR (core + formulas + axioms); Con sentences = never macR/nfR (ref nil).
- Step 6 SixNF: complete Six → N-induction over formulas (paper Prop 11) → all NF comprehension true → sound.
- Step 7 NFMac: levels D_i,G_i.
- Step 5 MacSix: K ⊨ Mac, every Int type is Cd. Configurations c=(p,t,u): p index of frame, t : labels→points, u : labels→relations.
  c ~_0 c' same table; c ~_{i+1} c' iff ~_0 and forth/back adding label i. Rep lemma with explicit bound (bits lemma m*2^B).
  Outer Ramsey (Lemma 6) picks a<b<c<d. Raw predicate Good(E,c) (no sorts), γ_r "level e has r predecessors", T* = Mac+Good+γ_r.
  complete T* → K*, recursion along positions gives f, Solution, (X,E) ⊨ Six; Raise.
- Step 8 Adequacy at ℕ with full := True.

## Finished
MacWorld, Stage, Ladder, Gamma, MacSix, StageModel: step 5. MacNF: `mac_iff_nf`, in every model of PA.
Adequate: step 8. Final: `pa_proves`, `conMac_true`, `conNF_true`. Root file: `PAProof.main`.
