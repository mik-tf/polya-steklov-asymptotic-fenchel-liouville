# Provenance of the verification artifacts

All numbers quoted in the manuscript about verification come from the files listed here.

| Artifact | Source | Output |
|---|---|---|
| Interval certificate for peanut ratios | `code/certify_steklov_peanut_c99.c` (C99, zero libm, FMA=0, `-O0` and `-O2` byte-identical) | `results/certify_steklov_peanut_c99.txt` |
| Exact-rational constants and telescoping checks | `code/verify_steklov_constants_exact.py` | `results/verify_steklov_constants_exact.txt` |
| Build and parity record for the above | `code/build_and_verify.sh` | `results/build_and_parity.log`, `code/c99_build_check.log` |
| Lean build | `lean/` (`lake clean && lake build`, 12 jobs) | `results/lean_build.log` |
| Lean axiom audit (28 theorems) | `lean/AxiomsCheck.lean` | `results/axioms_check.txt` |
| Lean kernel check | `lake env leanchecker SteklovPolya` (exit 0) | `results/leanchecker.txt` |
| Figures | `code/make_figures.py` (deterministic) | `figures/`, `intro/figures/` |
| Digests | `sha256sum` of the files in `results/` | `results/SHA256SUMS.txt` |

Lean and C99 runs were performed on a Linux build host with Lean v4.36.0 and gcc. The recorded Lean run has build peak memory about 527 MB and audit peak memory about 1178 MB.

## Honest limits

- The main theorems are asymptotic with a non-effective threshold sigma_0; the numerical certificates cover only the listed parameters.
- The Lean package covers the algebraic layer; analytic inputs are hypotheses.
- No external comparator log exists; the kernel check is `leanchecker` exit status 0.
