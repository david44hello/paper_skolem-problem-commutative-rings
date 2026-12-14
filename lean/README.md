# Unconditional $p$-adic Skolem–Mahler–Lech theorem and sharp mixed-characteristic ring splitting

The [single compared theorem](RegistryChallenge.lean) proves the unconditional $p$-adic Skolem–Mahler–Lech theorem over `ℚ` and `ℤ` for linear recurrences of arbitrary order `d`, the exact sharpness of `ℤ`-torsion-freeness in `ℤ × 𝔽_p[X]` (Theorem 2(b)), and the mixed-characteristic ring splitting `R ↪ (R/T) × (R/eR)` with exact zero-set intersection and Cayley–Hamilton progression closure over every commutative ring (Theorem 2(c)), formalizing [Theorem 2 and Proposition 5.1 (lines 276–283, 602–627, 778–790)](https://doi.org/10.5281/zenodo.25179553).

The [statement](RegistryChallenge.lean) imports only Mathlib and uses zero custom definitions, zero custom interface structures, and zero custom axioms. The [proof](RegistrySolution.lean) imports Mathlib together with the unconditional modules `SkolemSemiabelian.Skolem.SkolemMahlerLech` and `SkolemSemiabelian.Skolem.RingReduction` (backed by `Defs.Core` and `Lift.PadicMahlerLift`, with zero conditional interfaces). The [guide](WHAT_TO_READ.md) explains the zero-root stripping, companion-matrix lifting to `ℤ_[p]`, Mahler binomial expansion, univariate Strassmann finiteness, Frobenius sharpness in `ℤ × 𝔽_p[X]`, and mixed-characteristic ring splitting, and lists the [10 mapped declarations](CLAIM_MAP.tsv). Effective computability of the semilinear witness, arbitrary nonreduced finitely generated rings and algebraic targets in Theorem 2(a), positive-characteristic $p_i$-normal decision algorithms in Theorem 2(c), and Theorems 1, 3, and 4 remain outside the comparison.

## How to verify

Install Lean through elan, Git, Bash, Python 3 and GNU coreutils. From this directory run

```bash
./scripts/check.sh
```

The first run downloads pinned dependencies. The independent statement module has one deliberate placeholder warning; the solution and component library compile with zero warnings and zero open proofs. The command checks axiom dependencies for 10 declarations and ends with

```text
PASS Build, source scan and mapped declaration audit.
```

Use `lake comparator` here to compare the proof against the statement.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
