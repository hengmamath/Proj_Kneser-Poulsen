# The Kneser–Poulsen Conjecture in Lean 4

This repository contains **Lean 4** proofs of both main theorems in the [paper](Kneser-Poulsen.pdf), built on Mathlib.

In every dimension $n \ge 2$, consider a finite nonempty family of closed Euclidean balls of arbitrary radii. If each radius stays fixed and no pair of centers moves farther apart, the volume of the union cannot increase and the volume of the intersection cannot decrease. The same inequalities hold for the areas of unions and intersections of open or closed spherical caps.

The Lean theorem [`KneserPoulsen.kneser_poulsen`](Lean/KneserPoulsen/Conclusion.lean) proves both results. [CheckStatements.lean](Lean/CheckStatements.lean) spells out all six inequalities.

## Verify the proofs

After installing `elan`, run the following commands from the repository root.

```sh
cd Lean
lake exe cache get
sh verify.sh
```

The script builds the Lean project, audits axiom dependencies, and checks the main theorems and selected intermediate results. See the [verification notes](Lean/PROGRESS.md) (in Chinese) for details.
