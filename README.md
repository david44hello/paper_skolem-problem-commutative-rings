# Quantitative $p$-adic Strassmann theorem and multivariate full-rank coset classification

For restricted $p$-adic power series over `ℤ_[p]`, Lean proves the quantitative univariate Strassmann theorem (unique Weierstrass degree `N` and Gauss norm `R > 0`, finite zero set with sharp root-count bound `Set.ncard ≤ N`, and exact attainment `= N` for every `N : ℕ`), establishes the exact multivariate Strassmann vanishing and necessary-and-sufficient full-rank coset classification over `ℤ_[p]` (a subgroup `Λ ≤ ℤ^r` has full rank if and only if every restricted power series over `ℤ_[p]` vanishing on `w₀ + Λ` is identically zero), and proves the odd-prime Legendre–Mahler valuation estimate used with `c_j ∈ p^{|j|} 𝒪` in the convergence argument of [Proposition 5.1](https://doi.org/10.5281/zenodo.25179553).

| Component | Verified result |
|---|---|
| Univariate Strassmann (every prime `p`) | Every nonzero restricted series `a : ℕ → ℤ_[p]` (`a k → 0`) has a unique Weierstrass degree `N : ℕ` and Gauss norm `R > 0`; its zero set `{z : ℤ_[p] \| evalRestricted1 a z = 0}` is finite with `Set.ncard ≤ N`, and for every `N : ℕ` this bound is attained exactly at `R = 1`. |
| Multivariate full-rank cosets (every prime `p`, `r : ℕ`) | Whenever `IsFullRank Λ` (`∃ d ≥ 1, d • ℤ^r ⊆ Λ`), every restricted series `a : (Fin r → ℕ) → ℤ_[p]` (`‖a α‖ → 0` along `cofinite`) satisfies `(∀ α, a α = 0) ↔ (∀ w ∈ ℤ_[p]^r, evalRestricted a w = 0) ↔ (∀ w ∈ w₀ + Λ, evalRestricted a w = 0)`. |
| Full-rank converse (every prime `p`, `r : ℕ`) | `IsFullRank Λ` holds if and only if every `ℤ_[p]`-restricted series vanishing on `w₀ + Λ` is identically zero. |
| Legendre–Mahler estimate (`p > 2`, `r : ℕ`) | For every `j : Fin r → ℕ`, `(p - 1) v_p(j_i!) ≤ j_i` and `\|j\| / 2 ≤ \|j\| (1 - 1 / (p - 1)) ≤ \|j\| - ∑ i, v_p(j_i!)` in `ℚ`. |

[Statement](lean/RegistryChallenge.lean) · [Proof](lean/RegistrySolution.lean) · [Guide](lean/WHAT_TO_READ.md) · [How to verify](lean/README.md)

The sole comparison covers `PadicStrassmann.multivariate_strassmann_coset_classification` over `ℤ_[p]` coefficients. Extending coefficients from `ℤ_[p]` to the ring of integers `𝒪` of an unramified completion `L_v`, scheme-theoretic semiabelian varieties, formal group laws and Mahler-series interpolation on integral models, the effective truncated Vojta inequality, constructive resolution of singularities, positive-characteristic Skolem algorithms, Turing-machine decidability encodings, and Theorems 1–4 remain outside it. The [supporting library](lean/CLAIM_MAP.tsv) contains 21 separate declarations (13 unconditional supporting engines, 2 abstract non-vacuity consistency witnesses, and 6 abstract conditional headline derivations).

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
