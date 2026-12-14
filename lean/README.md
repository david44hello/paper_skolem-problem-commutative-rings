# Quantitative $p$-adic Strassmann theorem and multivariate full-rank coset classification

The [single compared theorem](RegistryChallenge.lean) proves and sharpens the `ℤ_[p]`-coefficient $p$-adic analytic vanishing engine of [Proposition 5.1](https://doi.org/10.5281/zenodo.25179553) (the paper works over the ring of integers `𝒪` of an unramified completion; the extension from `ℤ_[p]` to `𝒪` remains outside this comparison). For every prime `p`, it proves the quantitative univariate Strassmann theorem over `ℤ_[p]` (unique Weierstrass degree `N` and Gauss norm `R > 0`, finite zero set with `Set.ncard ≤ N`, and exact attainment `= N` at `R = 1` for every `N : ℕ`); for every `r : ℕ`, `w₀ : Fin r → ℤ`, and subgroup `Λ ≤ ℤ^r`, it proves the exact three-way vanishing equivalence on every full-rank coset `w₀ + Λ` and the necessary-and-sufficient characterization that `IsFullRank Λ` holds iff every restricted series over `ℤ_[p]` vanishing on `w₀ + Λ` is identically zero; and for odd primes `p > 2`, it proves the Legendre–Mahler valuation estimate `|j| / 2 ≤ |j| (1 - 1 / (p - 1)) ≤ |j| - ∑ i, v_p(j_i!)` used with `c_j ∈ p^{|j|} 𝒪` in the paper's convergence argument.

The [proof](RegistrySolution.lean) imports only Mathlib. The [guide](WHAT_TO_READ.md) explains the $p$-adic construction and lists the [21 separate supporting declarations](CLAIM_MAP.tsv). The comparison excludes extending coefficients from `ℤ_[p]` to an unramified completion ring `𝒪`, scheme-theoretic semiabelian varieties, formal group laws and Mahler-series interpolation, the effective truncated Vojta inequality, constructive resolution of singularities, positive-characteristic Skolem algorithms, Turing-machine decidability encodings, and Theorems 1–4.

## How to verify

Install Lean through elan, Git, Bash, Python 3 and GNU coreutils. From this directory run

```bash
./scripts/check.sh
```

The first run downloads pinned dependencies. The independent statement module has one deliberate placeholder warning; the solution and supporting library compile with zero warnings and zero open proofs. The command checks axiom dependencies for 22 declarations and ends with

```text
PASS Build, source scan and mapped declaration audit.
```

Use `lake comparator` here to compare the proof against the statement.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
