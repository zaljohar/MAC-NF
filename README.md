# Mac and NF are equiconsistent

- `MacToNF.lean`: if Mac is consistent, then NF is consistent. Written proof: `paper/Mac-to-NF.pdf`.
- `NFToMac.lean`: if NF is consistent, then Mac is consistent. Written proof: `paper/NF-to-Mac.pdf`.
- `MacAndNF.lean`: the two together.

The other files are exactly those these need.

```sh
lake exe cache get
lake build
```

The build prints the axioms used by the main theorems:
`propext`, `Classical.choice` and `Quot.sound`.
