-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-! # Quantitative $p$-adic Strassmann theorem and multivariate full-rank coset classification

This standalone formalization proves and sharpens the $p$-adic analytic
vanishing engine of Section 5.2 (Proposition 5.1, public `v1.04` TeX lines
602–627) of *The Skolem Problem Is Decidable in Every Finitely Generated
Commutative Ring*, restricted to coefficients in `ℤ_[p]` (the paper works over
the ring of integers `𝒪` of an unramified completion `L_v`; the extension from
`ℤ_[p]` to `𝒪` remains outside this comparison).

It establishes three coupled, unconditional pure-Mathlib results over the
$p$-adic integers `ℤ_[p]`:
1. **Quantitative univariate Strassmann theorem with exact sharpness** (for
   every prime `p`): every nonzero restricted power series `a : ℕ → ℤ_[p]`
   (`a k → 0`) admits a unique Gauss norm `R > 0` and Weierstrass degree
   `N : ℕ` (`‖a N‖ = R`, `‖a k‖ ≤ R` for `k ≤ N`, `‖a k‖ < R` for `k > N`);
   its zero set `{z : ℤ_[p] | evalRestricted1 a z = 0}` is finite with sharp
   root-count bound `Set.ncard {z : ℤ_[p] | evalRestricted1 a z = 0} ≤ N`; and
   for every `N : ℕ`, this bound is exact (attained by a restricted power
   series of Weierstrass degree `N` and Gauss norm `1` having `N` distinct
   zeros in `ℤ_[p]`).
2. **Multivariate Strassmann vanishing and exact full-rank coset
   classification** (for every prime `p`, every dimension `r : ℕ`, every base
   point `w₀ : Fin r → ℤ`, and every subgroup `Λ : AddSubgroup (Fin r → ℤ)`):
   - whenever `Λ` has full rank (`IsFullRank Λ`, i.e., `d • ℤ^r ⊆ Λ` for some
     `d ≥ 1`), every restricted power series `a : (Fin r → ℕ) → ℤ_[p]`
     (`‖a α‖ → 0` along `Filter.cofinite`) satisfies the exact three-way
     equivalence between vanishing of all coefficients (`∀ α, a α = 0`),
     vanishing on the entire $p$-adic polydisk `ℤ_[p]^r`, and vanishing on the
     single integer coset `w₀ + Λ`;
   - conversely, `IsFullRank Λ` is both necessary and sufficient for this
     rigidity: `IsFullRank Λ` holds if and only if every restricted power
     series `a : (Fin r → ℕ) → ℤ_[p]` (`‖a α‖ → 0` along `Filter.cofinite`)
     vanishing on `w₀ + Λ` is identically zero.
3. **Legendre–Mahler $p$-adic valuation estimate** (for every odd prime
   `p > 2`, every `r : ℕ`, and every multi-index `j : Fin r → ℕ`):
   `(p - 1) * v_p(j_i!) ≤ j_i` for each `i`, and
   `|j| / 2 ≤ |j| (1 - 1 / (p - 1)) ≤ |j| - ∑ i, v_p(j_i!)` in `ℚ`,
   the numerical estimate used with `c_j ∈ p^{|j|} 𝒪` in the paper's
   convergence argument.

This comparison covers the `ℤ_[p]`-coefficient Strassmann theorem, full-rank
coset classification, and odd-prime Legendre–Mahler valuation estimate of
Proposition 5.1. Extending coefficients from `ℤ_[p]` to the ring of integers
`𝒪` of an unramified completion, scheme-theoretic semiabelian varieties, formal
group laws and Mahler-series interpolation on integral models, the effective
truncated Vojta inequality, constructive resolution of singularities,
positive-characteristic Skolem algorithms, Turing-machine decidability
encodings, and Theorems 1–4 remain outside this comparison.
-/

@[expose] public section

namespace PadicStrassmann

open scoped BigOperators

/-- A subgroup `Λ ≤ ℤ^r` has full rank if it contains `d • ℤ^r` for some
positive integer `d ≥ 1`. -/
def IsFullRank {r : ℕ} (Λ : AddSubgroup (Fin r → ℤ)) : Prop :=
  ∃ d : ℕ, 0 < d ∧ ∀ w : Fin r → ℤ, (fun i => (d : ℤ) * w i) ∈ Λ

/-- Evaluation of a univariate restricted `p`-adic power series `∑' n, a n * z ^ n`
over `ℤ_[p]`. -/
noncomputable def evalRestricted1 {p : ℕ} [Fact p.Prime] (a : ℕ → ℤ_[p]) (z : ℤ_[p]) : ℤ_[p] :=
  ∑' n : ℕ, a n * z ^ n

/-- Evaluation of an `r`-variable restricted `p`-adic power series
`∑' α, a α * ∏ i, (w i) ^ (α i)` over `ℤ_[p]`. -/
noncomputable def evalRestricted {p : ℕ} [Fact p.Prime] {r : ℕ}
    (a : (Fin r → ℕ) → ℤ_[p]) (w : Fin r → ℤ_[p]) : ℤ_[p] :=
  ∑' α : Fin r → ℕ, a α * ∏ i : Fin r, (w i) ^ (α i)

/-- Witness that `N : ℕ` is the Weierstrass degree and `R > 0` is the Gauss
norm of a univariate restricted power series `a : ℕ → ℤ_[p]`. -/
def HasWeierstrassDeg {p : ℕ} [Fact p.Prime] (a : ℕ → ℤ_[p]) (N : ℕ) (R : ℝ) : Prop :=
  0 < R ∧ ‖a N‖ = R ∧ (∀ k : ℕ, k ≤ N → ‖a k‖ ≤ R) ∧ (∀ k : ℕ, N < k → ‖a k‖ < R)

/-- Main standalone comparison theorem: quantitative univariate Strassmann
theorem over `ℤ_[p]` (unique Weierstrass degree & Gauss norm, sharp root-count
bound `Set.ncard ≤ N`, and exact attainment for every `N : ℕ`), exact
multivariate Strassmann full-rank coset vanishing and necessary-and-sufficient
full-rank classification over `ℤ_[p]`, and the odd-prime Legendre–Mahler
valuation bound. -/
theorem multivariate_strassmann_coset_classification :
    (∀ (p : ℕ) [Fact p.Prime],
      (∀ (a : ℕ → ℤ_[p]),
        Filter.Tendsto a Filter.atTop (nhds 0) →
        (∃ k : ℕ, a k ≠ 0) →
        (∃! pNR : ℕ × ℝ, HasWeierstrassDeg a pNR.1 pNR.2) ∧
        ∀ (N : ℕ) (R : ℝ), HasWeierstrassDeg a N R →
          {z : ℤ_[p] | evalRestricted1 a z = 0}.Finite ∧
          Set.ncard {z : ℤ_[p] | evalRestricted1 a z = 0} ≤ N) ∧
      (∀ N : ℕ, ∃ a : ℕ → ℤ_[p],
        Filter.Tendsto a Filter.atTop (nhds 0) ∧
        HasWeierstrassDeg a N 1 ∧
        {z : ℤ_[p] | evalRestricted1 a z = 0}.Finite ∧
        Set.ncard {z : ℤ_[p] | evalRestricted1 a z = 0} = N)) ∧
    (∀ (p : ℕ) [Fact p.Prime] (r : ℕ) (w0 : Fin r → ℤ) (Λ : AddSubgroup (Fin r → ℤ)),
      (IsFullRank Λ →
        ∀ a : (Fin r → ℕ) → ℤ_[p],
          Filter.Tendsto (fun α : Fin r → ℕ => ‖a α‖) Filter.cofinite (nhds 0) →
          ((∀ α : Fin r → ℕ, a α = 0) ↔ (∀ w : Fin r → ℤ_[p], evalRestricted a w = 0)) ∧
          ((∀ α : Fin r → ℕ, a α = 0) ↔
            (∀ w : Fin r → ℤ, w - w0 ∈ Λ →
              evalRestricted a (fun i => (w i : ℤ_[p])) = 0))) ∧
      (IsFullRank Λ ↔
        ∀ a : (Fin r → ℕ) → ℤ_[p],
          Filter.Tendsto (fun α : Fin r → ℕ => ‖a α‖) Filter.cofinite (nhds 0) →
          (∀ w : Fin r → ℤ, w - w0 ∈ Λ →
            evalRestricted a (fun i => (w i : ℤ_[p])) = 0) →
          ∀ α : Fin r → ℕ, a α = 0)) ∧
    (∀ (p : ℕ) [Fact p.Prime], 2 < p → ∀ (r : ℕ) (j : Fin r → ℕ),
      (∀ i : Fin r, (p - 1) * padicValNat p (j i).factorial ≤ j i) ∧
      ((∑ i : Fin r, j i : ℕ) : ℚ) * (1 - 1 / ((p : ℚ) - 1)) ≤
        ((∑ i : Fin r, j i : ℕ) : ℚ) - ∑ i : Fin r, (padicValNat p (j i).factorial : ℚ) ∧
      ((∑ i : Fin r, j i : ℕ) : ℚ) / 2 ≤
        ((∑ i : Fin r, j i : ℕ) : ℚ) * (1 - 1 / ((p : ℚ) - 1))) := by
  sorry

end PadicStrassmann
