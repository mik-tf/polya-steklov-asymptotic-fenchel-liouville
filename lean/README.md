# SteklovPolya: standalone Lean 4 algebraic verification

Zero-Mathlib Lean 4 package (toolchain `leanprover/lean4:v4.36.0`) for the algebraic layer of the paper.

## Modules

- `SteklovPolya/OrderedField.lean`: ordered-field abstraction and a concrete exact-rational model `ExactRat.Q`, used as a constructive consistency witness.
- `SteklovPolya/BallAsymptotics.lean`: exact interior and exterior ball counting identities, the all-sigma ball enclosures for d >= 3, the d = 3 equality versus d >= 4 strictness, and the d = 2 disk failure.
- `SteklovPolya/CurvatureDuality.lean`: Fenchel-Liouville constant bookkeeping, d = 3 rank-1 shape-operator exclusion, the non-convex curvature criterion, its d = 3 obstruction, and exact peanut waist curvatures.
- `SteklovPolya/MasterAssembly.lean`: conditional master theorems for the convex, non-convex and exterior cases, with the analytic inputs stated as hypotheses.
- `SteklovPolya.lean`: root file. `AxiomsCheck.lean`: `#print axioms` for the 28 exported theorems.

## Scope

The package does not formalize the microlocal analysis, the wave-trace argument, Fenchel's theorem, the Codazzi equations or the ball's spherical-harmonic multiplicities. These enter `MasterAssembly` as explicit hypotheses; the package checks that the conclusions follow with the stated constants. There is no `sorry` and no `native_decide`.

## Reproduce

```
lake build
lake env lean AxiomsCheck.lean
ulimit -s unlimited && lake env leanchecker SteklovPolya
```

Recorded outputs are in `../results/lean_build.log`, `../results/axioms_check.txt` and `../results/leanchecker.txt`.
