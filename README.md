# Mac and NF are equiconsistent

- `MacToNF.lean`: if Mac is consistent, then NF is consistent. Written proof: `paper/Mac-to-NF.pdf`.
- `NFToMac.lean`: if NF is consistent, then Mac is consistent. Written proof: `paper/NF-to-Mac.pdf`.
- `MacAndNF.lean`: the two together.

- `PAProof.lean`: PA proves that Mac is consistent if and only if NF is consistent. Written proof: `paper/Mac-NF-in-PA.pdf`.

The 91 Lean files of the first proof are unchanged on this branch. The PA proof is in the folder `PAProof`.
The other files are earlier work, described in `PROJECT-NOTES.md`.

```sh
lake exe cache get
lake build
lake build PAProof
```

The build prints the axioms used by the main theorems:
`propext`, `Classical.choice` and `Quot.sound`.

## The theorem about PA

```lean
theorem PAProof.main :
    ((ℕ ⊨ PAProof.conMac) ↔ Ground.Consistent ExactMac.Mac) ∧
    ((ℕ ⊨ PAProof.conNF) ↔ Ground.Consistent StrictHomogeneity.WeakBoffa.NFTheory) ∧
    PAProof.Provable (PAProof.conMac.iff PAProof.conNF)
```

`Provable` means that there is a finite formal proof from the axioms of PA.
The two sentences are written out in `PAProof/Theories.lean`.
The workflow `.github/workflows/lean.yml` checks all of this on GitHub.
The five locks and the semantic checks D1-D7 for this theorem are in `verification-pa` (workflow `verify-pa.yml`).
