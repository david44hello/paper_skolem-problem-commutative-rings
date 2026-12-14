-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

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

/-! ### Part 1 Helpers: Quantitative Univariate Strassmann Theorem & Sharpness -/

section Univariate

variable {p : ℕ} [Fact p.Prime]

private lemma padicInt_norm_mul_le_left (x y : ℤ_[p]) : ‖x * y‖ ≤ ‖x‖ := by
  calc ‖x * y‖ ≤ ‖x‖ * ‖y‖ := norm_mul_le x y
    _ ≤ ‖x‖ * 1 := mul_le_mul_of_nonneg_left (PadicInt.norm_le_one y) (norm_nonneg x)
    _ = ‖x‖ := mul_one _

private lemma padicInt_norm_finset_sum_le {ι : Type*} (s : Finset ι)
    (f : ι → ℤ_[p]) {B : ℝ} (hB : 0 ≤ B) (hf : ∀ i ∈ s, ‖f i‖ ≤ B) :
    ‖∑ i ∈ s, f i‖ ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha]
    refine (IsUltrametricDist.norm_add_le_max (f a) (∑ i ∈ t, f i)).trans (max_le ?_ ?_)
    · exact hf a (Finset.mem_insert_self a t)
    · exact ih fun i hi => hf i (Finset.mem_insert_of_mem hi)

private lemma padicInt_norm_tsum_le {ι : Type*} {f : ι → ℤ_[p]} {B : ℝ}
    (hB : 0 ≤ B) (hsum : Summable f) (hf : ∀ i, ‖f i‖ ≤ B) :
    ‖∑' i, f i‖ ≤ B := by
  have hmem : ∀ s : Finset ι, (∑ i ∈ s, f i) ∈ Metric.closedBall (0 : ℤ_[p]) B := by
    intro s
    rw [Metric.mem_closedBall, dist_zero_right]
    exact padicInt_norm_finset_sum_le s f hB (fun i _ => hf i)
  have hlim : (∑' i, f i) ∈ Metric.closedBall (0 : ℤ_[p]) B :=
    Metric.isClosed_closedBall.mem_of_tendsto hsum.hasSum (Filter.Eventually.of_forall hmem)
  rwa [Metric.mem_closedBall, dist_zero_right] at hlim

private lemma padicInt_summable_of_tendsto_atTop {f : ℕ → ℤ_[p]}
    (hf : Filter.Tendsto f Filter.atTop (nhds 0)) : Summable f := by
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero]
  rwa [Nat.cofinite_eq_atTop]

private lemma padicInt_tendsto_mul_pow {a : ℕ → ℤ_[p]}
    (ha : Filter.Tendsto a Filter.atTop (nhds 0)) (z : ℤ_[p]) :
    Filter.Tendsto (fun n : ℕ => a n * z ^ n) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop] at ha ⊢
  intro ε hε
  obtain ⟨M, hM⟩ := ha ε hε
  refine ⟨M, fun n hn => ?_⟩
  have hdist := hM n hn
  rw [dist_zero_right] at hdist ⊢
  exact (padicInt_norm_mul_le_left (a n) (z ^ n)).trans_lt hdist

private lemma padicInt_summable_mul_pow {a : ℕ → ℤ_[p]}
    (ha : Filter.Tendsto a Filter.atTop (nhds 0)) (z : ℤ_[p]) :
    Summable (fun n : ℕ => a n * z ^ n) :=
  padicInt_summable_of_tendsto_atTop (padicInt_tendsto_mul_pow ha z)

private lemma exists_strict_tail_bound {a : ℕ → ℤ_[p]} {N : ℕ} {R : ℝ}
    (ha : Filter.Tendsto a Filter.atTop (nhds 0)) (hR : 0 < R)
    (htail : ∀ k, N < k → ‖a k‖ < R) :
    ∃ R' : ℝ, 0 ≤ R' ∧ R' < R ∧ ∀ k, N < k → ‖a k‖ ≤ R' := by
  rw [Metric.tendsto_atTop] at ha
  obtain ⟨M, hM⟩ := ha (R / 2) (half_pos hR)
  let S : Finset ℕ := (Finset.range (M + 1)).filter (fun k => N < k)
  let mNN : NNReal := S.sup (fun k => ‖a k‖₊)
  refine ⟨max (R / 2) (mNN : ℝ), le_max_of_le_left (by linarith), ?_, ?_⟩
  · refine max_lt (by linarith) ?_
    by_cases hS : S.Nonempty
    · obtain ⟨k0, hk0, hmax⟩ := Finset.exists_mem_eq_sup S hS (fun k => ‖a k‖₊)
      change ((S.sup fun k => ‖a k‖₊ : NNReal) : ℝ) < R
      rw [hmax]
      exact htail k0 (Finset.mem_filter.mp hk0).2
    · simp only [Finset.not_nonempty_iff_eq_empty] at hS
      simp [mNN, hS, hR]
  · intro k hk
    by_cases hle : k ≤ M
    · refine le_max_of_le_right ?_
      have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hk⟩
      exact_mod_cast (Finset.le_sup (f := fun i => ‖a i‖₊) hkS)
    · refine le_max_of_le_left ?_
      have hdist := hM k (by omega)
      rw [dist_zero_right] at hdist
      exact hdist.le

private lemma weierstrass_deg_unique {a : ℕ → ℤ_[p]} {N1 N2 : ℕ} {R1 R2 : ℝ}
    (h1 : HasWeierstrassDeg a N1 R1) (h2 : HasWeierstrassDeg a N2 R2) :
    N1 = N2 ∧ R1 = R2 := by
  have hN : N1 = N2 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hlt1 : ‖a N2‖ < R1 := h1.2.2.2 N2 hlt
      have hle2 : ‖a N1‖ ≤ R2 := h2.2.2.1 N1 hlt.le
      rw [h2.2.1] at hlt1
      rw [h1.2.1] at hle2
      linarith
    · have hlt2 : ‖a N1‖ < R2 := h2.2.2.2 N1 hgt
      have hle1 : ‖a N2‖ ≤ R1 := h1.2.2.1 N2 hgt.le
      rw [h1.2.1] at hlt2
      rw [h2.2.1] at hle1
      linarith
  subst hN
  exact ⟨rfl, by rw [← h1.2.1, h2.2.1]⟩

private lemma weierstrass_deg_exists_unique (a : ℕ → ℤ_[p])
    (ha : Filter.Tendsto a Filter.atTop (nhds 0)) (hne : ∃ k : ℕ, a k ≠ 0) :
    ∃! pNR : ℕ × ℝ, HasWeierstrassDeg a pNR.1 pNR.2 := by
  obtain ⟨k0, hk0⟩ := hne
  have hk0_pos : 0 < ‖a k0‖ := norm_pos_iff.mpr hk0
  have ha' := ha
  rw [Metric.tendsto_atTop] at ha'
  obtain ⟨M, hM⟩ := ha' ‖a k0‖ hk0_pos
  let S : Finset ℕ := Finset.range (max M k0 + 1)
  have hk0S : k0 ∈ S := Finset.mem_range.mpr (by omega)
  obtain ⟨kmax, hkmaxS, hmax_ge⟩ := Finset.exists_max_image S (fun k => ‖a k‖) ⟨k0, hk0S⟩
  let R : ℝ := ‖a kmax‖
  have hR_pos : 0 < R := lt_of_lt_of_le hk0_pos (hmax_ge k0 hk0S)
  have hR_ge_all : ∀ k : ℕ, ‖a k‖ ≤ R := by
    intro k
    by_cases hk : k ≤ max M k0
    · exact hmax_ge k (Finset.mem_range.mpr (by omega))
    · have hlt := hM k (by omega)
      rw [dist_zero_right] at hlt
      exact hlt.le.trans (hmax_ge k0 hk0S)
  let T : Finset ℕ := S.filter (fun k => ‖a k‖ = R)
  have hTne : T.Nonempty := ⟨kmax, Finset.mem_filter.mpr ⟨hkmaxS, rfl⟩⟩
  let N : ℕ := T.max' hTne
  have hNT : N ∈ T := Finset.max'_mem T hTne
  have hN_eq : ‖a N‖ = R := (Finset.mem_filter.mp hNT).2
  have hN_tail : ∀ k, N < k → ‖a k‖ < R := by
    intro k hk
    refine lt_of_le_of_ne (hR_ge_all k) ?_
    intro heq
    by_cases hS : k ∈ S
    · have hkT : k ∈ T := Finset.mem_filter.mpr ⟨hS, heq⟩
      have := Finset.le_max' T k hkT
      omega
    · have hgt : max M k0 < k := by
        simp only [S, Finset.mem_range] at hS; omega
      have hlt := hM k (by omega)
      rw [dist_zero_right] at hlt
      have : R < R := by
        calc R = ‖a k‖ := heq.symm
          _ < ‖a k0‖ := hlt
          _ ≤ R := hmax_ge k0 hk0S
      exact lt_irrefl R this
  have hex : HasWeierstrassDeg a N R := ⟨hR_pos, hN_eq, fun k _ => hR_ge_all k, hN_tail⟩
  refine ⟨(N, R), hex, ?_⟩
  rintro ⟨N', R'⟩ h'
  obtain ⟨h1, h2⟩ := weierstrass_deg_unique h' hex
  exact Prod.ext h1 h2

private lemma strassmann_ncard_le_of_weierstrass_deg :
    ∀ (N : ℕ) (a : ℕ → ℤ_[p]) (R : ℝ),
      Filter.Tendsto a Filter.atTop (nhds 0) →
      HasWeierstrassDeg a N R →
      {z : ℤ_[p] | evalRestricted1 a z = 0}.Finite ∧
      Set.ncard {z : ℤ_[p] | evalRestricted1 a z = 0} ≤ N := by
  intro N
  induction N with
  | zero =>
    intro a R ha ⟨hR, hN, _, htail⟩
    obtain ⟨R', hR'_nn, hR'_lt, hR'_le⟩ := exists_strict_tail_bound ha hR htail
    have hempty : {z : ℤ_[p] | evalRestricted1 a z = 0} = ∅ := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      have hsum := padicInt_summable_mul_pow ha z
      have hsplit : evalRestricted1 a z = a 0 + ∑' k : ℕ, a (k + 1) * z ^ (k + 1) := by
        unfold evalRestricted1
        rw [hsum.tsum_eq_zero_add]
        simp
      have hsum_shift : Summable (fun k : ℕ => a (k + 1) * z ^ (k + 1)) :=
        hsum.comp_injective Nat.succ_injective
      have htail_norm : ‖∑' k : ℕ, a (k + 1) * z ^ (k + 1)‖ ≤ R' := by
        refine padicInt_norm_tsum_le hR'_nn hsum_shift fun k => ?_
        exact (padicInt_norm_mul_le_left _ _).trans (hR'_le (k + 1) (Nat.succ_pos k))
      have hne_norm : ‖a 0‖ ≠ ‖∑' k : ℕ, a (k + 1) * z ^ (k + 1)‖ := by
        rw [hN]
        exact ne_of_gt (lt_of_le_of_lt htail_norm hR'_lt)
      have hnorm : ‖evalRestricted1 a z‖ = R := by
        rw [hsplit, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne_norm, hN,
          max_eq_left (htail_norm.trans hR'_lt.le)]
      intro hzero
      rw [hzero, norm_zero] at hnorm
      linarith
    rw [hempty]
    exact ⟨Set.finite_empty, by simp⟩
  | succ N ih =>
    intro a R ha ⟨hR, hN, hle, htail⟩
    by_cases hroot : ∃ z0 : ℤ_[p], evalRestricted1 a z0 = 0
    · obtain ⟨z0, hz0⟩ := hroot
      let b : ℕ → ℤ_[p] := fun m => ∑' j : ℕ, a (m + 1 + j) * z0 ^ j
      have hshift_tendsto : ∀ m : ℕ, Filter.Tendsto (fun j : ℕ => a (m + 1 + j)) Filter.atTop (nhds 0) := by
        intro m
        have h1 : (fun j : ℕ => a (m + 1 + j)) = fun j : ℕ => a (j + (m + 1)) := by
          ext j; rw [Nat.add_comm]
        rw [h1]
        exact ha.comp (Filter.tendsto_add_atTop_nat (m + 1))
      have hb_summable : ∀ m : ℕ, Summable (fun j : ℕ => a (m + 1 + j) * z0 ^ j) :=
        fun m => padicInt_summable_mul_pow (hshift_tendsto m) z0
      have hb_tendsto : Filter.Tendsto b Filter.atTop (nhds 0) := by
        rw [Metric.tendsto_atTop] at ha ⊢
        intro ε hε
        obtain ⟨M, hM⟩ := ha (ε / 2) (half_pos hε)
        refine ⟨M, fun m hm => ?_⟩
        rw [dist_zero_right]
        have hle_eps : ‖b m‖ ≤ ε / 2 := by
          refine padicInt_norm_tsum_le (by linarith) (hb_summable m) fun j => ?_
          have ha_lt := hM (m + 1 + j) (by omega)
          rw [dist_zero_right] at ha_lt
          exact (padicInt_norm_mul_le_left _ _).trans ha_lt.le
        linarith
      have hb_rec : ∀ m : ℕ, b m = a (m + 1) + z0 * b (m + 1) := by
        intro m
        dsimp only [b]
        rw [(hb_summable m).tsum_eq_zero_add]
        simp only [add_zero, pow_zero, mul_one]
        congr 1
        rw [← (hb_summable (m + 1)).tsum_mul_left]
        refine tsum_congr fun j => ?_
        have hidx : m + 1 + (j + 1) = m + 1 + 1 + j := by omega
        rw [hidx, pow_succ']
        ring
      have hfac : ∀ z : ℤ_[p], evalRestricted1 a z = (z - z0) * evalRestricted1 b z := by
        intro z
        have hsum_b := padicInt_summable_mul_pow hb_tendsto z
        have hsum_a := padicInt_summable_mul_pow ha z
        have hsum_a0 := padicInt_summable_mul_pow ha z0
        have hb0_eq : z0 * b 0 = -a 0 := by
          have h0 : evalRestricted1 a z0 = a 0 + z0 * b 0 := by
            unfold evalRestricted1
            rw [hsum_a0.tsum_eq_zero_add]
            simp only [pow_zero, mul_one]
            congr 1
            dsimp only [b]
            rw [← (hb_summable 0).tsum_mul_left]
            refine tsum_congr fun j => ?_
            have hidx : 0 + 1 + j = j + 1 := by omega
            rw [hidx, pow_succ']
            ring
          rw [hz0] at h0
          exact eq_neg_of_add_eq_zero_right h0.symm
        have h1 : z * evalRestricted1 b z = ∑' n : ℕ, b n * z ^ (n + 1) := by
          unfold evalRestricted1
          rw [← hsum_b.tsum_mul_left]
          refine tsum_congr fun n => ?_
          rw [pow_succ']
          ring
        have h2 : z0 * evalRestricted1 b z =
            z0 * b 0 + ∑' n : ℕ, (z0 * b (n + 1)) * z ^ (n + 1) := by
          unfold evalRestricted1
          rw [← hsum_b.tsum_mul_left]
          have hsum_zb : Summable (fun n : ℕ => z0 * (b n * z ^ n)) := hsum_b.mul_left z0
          rw [hsum_zb.tsum_eq_zero_add]
          simp only [pow_zero, mul_one]
          congr 1
          refine tsum_congr fun n => ?_
          ring
        have hsum1 : Summable (fun n : ℕ => b n * z ^ (n + 1)) := by
          have := hsum_b.mul_left z
          exact this.congr fun n => by rw [pow_succ']; ring
        have hsum2 : Summable (fun n : ℕ => (z0 * b (n + 1)) * z ^ (n + 1)) := by
          have := (hsum_b.mul_left z0).comp_injective Nat.succ_injective
          refine this.congr fun n => ?_
          change z0 * (b (n + 1) * z ^ (n + 1)) = z0 * b (n + 1) * z ^ (n + 1)
          ring
        symm
        calc (z - z0) * evalRestricted1 b z
            = z * evalRestricted1 b z - z0 * evalRestricted1 b z := sub_mul _ _ _
          _ = (∑' n : ℕ, b n * z ^ (n + 1)) -
              (z0 * b 0 + ∑' n : ℕ, (z0 * b (n + 1)) * z ^ (n + 1)) := by rw [h1, h2]
          _ = (- (z0 * b 0)) +
              ((∑' n : ℕ, b n * z ^ (n + 1)) - ∑' n : ℕ, (z0 * b (n + 1)) * z ^ (n + 1)) := by
              ring
          _ = a 0 + ∑' n : ℕ, (b n - z0 * b (n + 1)) * z ^ (n + 1) := by
              rw [hb0_eq, neg_neg, ← hsum1.tsum_sub hsum2]
              congr 1
              refine tsum_congr fun n => ?_
              ring
          _ = a 0 + ∑' n : ℕ, a (n + 1) * z ^ (n + 1) := by
              congr 1
              refine tsum_congr fun n => ?_
              have hr := hb_rec n
              have : b n - z0 * b (n + 1) = a (n + 1) := by
                rw [hr]; ring
              rw [this]
          _ = evalRestricted1 a z := by
              unfold evalRestricted1
              rw [hsum_a.tsum_eq_zero_add]
              simp
      obtain ⟨R', hR'_nn, hR'_lt, hR'_le⟩ := exists_strict_tail_bound ha hR htail
      have hb_tail : ∀ m, N < m → ‖b m‖ ≤ R' := by
        intro m hm
        refine padicInt_norm_tsum_le hR'_nn (hb_summable m) fun j => ?_
        exact (padicInt_norm_mul_le_left _ _).trans (hR'_le (m + 1 + j) (by omega))
      have hb_le : ∀ m, m ≤ N → ‖b m‖ ≤ R := by
        intro m _
        refine padicInt_norm_tsum_le hR.le (hb_summable m) fun j => ?_
        have ha_le : ‖a (m + 1 + j)‖ ≤ R := by
          by_cases hlt : m + 1 + j ≤ N + 1
          · exact hle _ hlt
          · exact (htail _ (by omega)).le
        exact (padicInt_norm_mul_le_left _ _).trans ha_le
      have hb_N : ‖b N‖ = R := by
        rw [hb_rec N]
        have htail_N : ‖z0 * b (N + 1)‖ ≤ R' := by
          calc ‖z0 * b (N + 1)‖ ≤ ‖z0‖ * ‖b (N + 1)‖ := norm_mul_le _ _
            _ ≤ 1 * R' := mul_le_mul (PadicInt.norm_le_one z0) (hb_tail (N + 1) (Nat.lt_succ_self N))
                (norm_nonneg _) zero_le_one
            _ = R' := one_mul R'
        have hne : ‖a (N + 1)‖ ≠ ‖z0 * b (N + 1)‖ := by
          rw [hN]
          exact ne_of_gt (lt_of_le_of_lt htail_N hR'_lt)
        rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne, hN,
          max_eq_left (htail_N.trans hR'_lt.le)]
      obtain ⟨hfin_b, hcard_b⟩ :=
        ih b R hb_tendsto ⟨hR, hb_N, hb_le, fun m hm => lt_of_le_of_lt (hb_tail m hm) hR'_lt⟩
      have hsub : {z : ℤ_[p] | evalRestricted1 a z = 0} ⊆
          insert z0 {z : ℤ_[p] | evalRestricted1 b z = 0} := by
        intro z hz
        simp only [Set.mem_ofPred_eq, Set.mem_insert_iff] at hz ⊢
        rw [hfac z, mul_eq_zero, sub_eq_zero] at hz
        exact hz
      refine ⟨(hfin_b.insert z0).subset hsub, ?_⟩
      calc Set.ncard {z : ℤ_[p] | evalRestricted1 a z = 0}
          ≤ Set.ncard (insert z0 {z : ℤ_[p] | evalRestricted1 b z = 0}) :=
            Set.ncard_le_ncard hsub (hfin_b.insert z0)
        _ ≤ Set.ncard {z : ℤ_[p] | evalRestricted1 b z = 0} + 1 := Set.ncard_insert_le _ _
        _ ≤ N + 1 := Nat.add_le_add_right hcard_b 1
    · push Not at hroot
      have hempty : {z : ℤ_[p] | evalRestricted1 a z = 0} = ∅ := by
        ext z; simp [hroot z]
      rw [hempty]
      exact ⟨Set.finite_empty, by simp⟩

private lemma strassmann_one_var_finite (a : ℕ → ℤ_[p])
    (ha : Filter.Tendsto a Filter.atTop (nhds 0)) (hne : ∃ k : ℕ, a k ≠ 0) :
    {z : ℤ_[p] | evalRestricted1 a z = 0}.Finite := by
  obtain ⟨⟨N, R⟩, hNR, _⟩ := weierstrass_deg_exists_unique a ha hne
  exact (strassmann_ncard_le_of_weierstrass_deg N a R ha hNR).1

private lemma strassmann_sharp (N : ℕ) :
    ∃ a : ℕ → ℤ_[p],
      Filter.Tendsto a Filter.atTop (nhds 0) ∧
      HasWeierstrassDeg a N 1 ∧
      {z : ℤ_[p] | evalRestricted1 a z = 0}.Finite ∧
      Set.ncard {z : ℤ_[p] | evalRestricted1 a z = 0} = N := by
  let P : Polynomial ℤ_[p] := ∏ i ∈ Finset.range N, (Polynomial.X - Polynomial.C (i : ℤ_[p]))
  have hmonic : P.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C (i : ℤ_[p])
  have hdeg : P.natDegree = N := by
    have hgen : ∀ n : ℕ,
        (∏ i ∈ Finset.range n, (Polynomial.X - Polynomial.C (i : ℤ_[p]))).natDegree = n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.prod_range_succ]
        have hmon1 : (∏ i ∈ Finset.range n, (Polynomial.X - Polynomial.C (i : ℤ_[p]))).Monic :=
          Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C (i : ℤ_[p])
        have hmon2 : (Polynomial.X - Polynomial.C (n : ℤ_[p])).Monic :=
          Polynomial.monic_X_sub_C (n : ℤ_[p])
        rw [Polynomial.natDegree_mul hmon1.ne_zero hmon2.ne_zero, ih, Polynomial.natDegree_X_sub_C]
    exact hgen N
  let a : ℕ → ℤ_[p] := fun k => P.coeff k
  have ha_zero : ∀ k, N < k → a k = 0 := fun k hk =>
    Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hdeg]; exact hk)
  have ha_tendsto : Filter.Tendsto a Filter.atTop (nhds 0) := by
    refine tendsto_atTop_of_eventually_const (i₀ := N + 1) ?_
    intro k hk
    exact ha_zero k (by omega)
  have hWD : HasWeierstrassDeg a N 1 := by
    refine ⟨zero_lt_one, ?_, ?_, ?_⟩
    · have hlead : a N = 1 := by
        change P.coeff N = 1
        rw [← hdeg]
        exact hmonic.leadingCoeff
      rw [hlead, norm_one]
    · intro k _
      exact PadicInt.norm_le_one (a k)
    · intro k hk
      rw [ha_zero k hk, norm_zero]
      exact zero_lt_one
  have heval : ∀ z : ℤ_[p], evalRestricted1 a z = P.eval z := by
    intro z
    unfold evalRestricted1
    rw [tsum_eq_sum (s := Finset.range (N + 1))]
    · rw [Polynomial.eval_eq_sum_range' (n := N + 1) (by rw [hdeg]; omega)]
    · intro k hk
      simp only [Finset.mem_range, not_lt] at hk
      rw [ha_zero k (by omega), zero_mul]
  have hzeros : {z : ℤ_[p] | evalRestricted1 a z = 0} =
      (fun i : ℕ => (i : ℤ_[p])) '' (Finset.range N : Set ℕ) := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, Finset.mem_range, heval z,
      P, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      Finset.prod_eq_zero_iff, Finset.mem_range, sub_eq_zero]
    constructor
    · rintro ⟨i, hi, hz⟩; exact ⟨i, hi, hz.symm⟩
    · rintro ⟨i, hi, hz⟩; exact ⟨i, hi, hz.symm⟩
  refine ⟨a, ha_tendsto, hWD, ?_, ?_⟩
  · rw [hzeros]
    exact (Finset.range N).finite_toSet.image _
  · rw [hzeros, Set.ncard_image_of_injective _ Nat.cast_injective, Set.ncard_coe_finset,
      Finset.card_range]

end Univariate

/-! ### Part 2 Helpers: Multivariate Strassmann Vanishing & Full-Rank Converse -/

section Multivariate

variable {p : ℕ} [Fact p.Prime]

private lemma padicInt_summable_multivar {r : ℕ} {a : (Fin r → ℕ) → ℤ_[p]}
    (ha : Filter.Tendsto (fun α : Fin r → ℕ => ‖a α‖) Filter.cofinite (nhds 0))
    (w : Fin r → ℤ_[p]) :
    Summable (fun α : Fin r → ℕ => a α * ∏ i : Fin r, (w i) ^ (α i)) := by
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero]
  rw [tendsto_zero_iff_norm_tendsto_zero]
  rw [Metric.tendsto_nhds] at ha ⊢
  intro ε hε
  filter_upwards [ha ε hε] with α hα
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hα ⊢
  exact (padicInt_norm_mul_le_left _ _).trans_lt hα

private lemma multivar_strassmann_aux :
    ∀ (r : ℕ) (a : (Fin r → ℕ) → ℤ_[p]) (w0 : Fin r → ℤ) (d : ℕ),
      0 < d →
      Filter.Tendsto (fun α : Fin r → ℕ => ‖a α‖) Filter.cofinite (nhds 0) →
      (∀ v : Fin r → ℤ,
        evalRestricted a (fun i => ((w0 i + (d : ℤ) * v i : ℤ) : ℤ_[p])) = 0) →
      ∀ α : Fin r → ℕ, a α = 0 := by
  intro r
  induction r with
  | zero =>
    intro a w0 d _ _ hvan α
    have h0 := hvan (fun i => i.elim0)
    simp only [evalRestricted, Finset.univ_eq_empty, Finset.prod_empty, mul_one,
      tsum_fintype, Fintype.sum_unique] at h0
    convert h0 using 2
  | succ r ih =>
    intro a w0 d hd ha hvan
    have hcons_inj : ∀ m : ℕ, Function.Injective (fun β : Fin r → ℕ => Fin.cons (α := fun _ => ℕ) m β) := by
      intro m β1 β2 heq
      ext i
      have := congrFun heq i.succ
      simpa using this
    have hslice_zero : ∀ (k : ℕ) (v' : Fin r → ℤ),
        evalRestricted (fun β : Fin r → ℕ => a (Fin.cons (α := fun _ => ℕ) k β))
          (fun i : Fin r => ((w0 i.succ + (d : ℤ) * v' i : ℤ) : ℤ_[p])) = 0 := by
      intro k v'
      let w' : Fin r → ℤ_[p] := fun i => ((w0 i.succ + (d : ℤ) * v' i : ℤ) : ℤ_[p])
      let c : ℕ → ℤ_[p] := fun m =>
        evalRestricted (fun β : Fin r → ℕ => a (Fin.cons (α := fun _ => ℕ) m β)) w'
      have ha_slice : ∀ m : ℕ,
          Filter.Tendsto (fun β : Fin r → ℕ => ‖a (Fin.cons (α := fun _ => ℕ) m β)‖) Filter.cofinite (nhds 0) :=
        fun m => ha.comp (hcons_inj m).tendsto_cofinite
      have hc_tendsto : Filter.Tendsto c Filter.atTop (nhds 0) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        have ha_ev := (Metric.tendsto_nhds.mp ha) (ε / 2) (half_pos hε)
        rw [Filter.eventually_cofinite] at ha_ev
        let bad : Set (Fin (r + 1) → ℕ) := {α | ¬ dist ‖a α‖ 0 < ε / 2}
        have hbad_fin : bad.Finite := ha_ev
        let bad0 : Finset ℕ := hbad_fin.toFinset.image (fun α => α 0)
        let M : ℕ := bad0.sup id + 1
        refine ⟨M, fun m hm => ?_⟩
        rw [dist_zero_right]
        have hle : ‖c m‖ ≤ ε / 2 := by
          refine padicInt_norm_tsum_le (by linarith) (padicInt_summable_multivar (ha_slice m) w')
            fun β => ?_
          have hnotbad : Fin.cons (α := fun _ => ℕ) m β ∉ bad := by
            intro hmem
            have hmem0 : m ∈ bad0 := by
              refine Finset.mem_image.mpr
                ⟨Fin.cons (α := fun _ => ℕ) m β, hbad_fin.mem_toFinset.mpr hmem, by simp⟩
            have hle_sup : m ≤ bad0.sup id := Finset.le_sup (f := id) hmem0
            omega
          simp only [bad, Set.mem_ofPred_eq, not_not, Real.dist_eq, sub_zero,
            abs_of_nonneg (norm_nonneg _)] at hnotbad
          exact (padicInt_norm_mul_le_left _ _).trans hnotbad.le
        linarith
      have hfubini : ∀ z : ℤ_[p], evalRestricted a (Fin.cons (α := fun _ => ℤ_[p]) z w') = evalRestricted1 c z := by
        intro z
        let e : (ℕ × (Fin r → ℕ)) ≃ (Fin (r + 1) → ℕ) :=
          { toFun := fun q => Fin.cons (α := fun _ => ℕ) q.1 q.2
            invFun := fun α => (α 0, Fin.tail α)
            left_inv := fun ⟨m, β⟩ => by ext <;> simp
            right_inv := fun α => by ext i; refine Fin.cases (by simp) (fun j => rfl) i }
        have hsum_all := padicInt_summable_multivar ha (Fin.cons (α := fun _ => ℤ_[p]) z w')
        have hsum_prod : Summable (fun q : ℕ × (Fin r → ℕ) =>
            a (Fin.cons (α := fun _ => ℕ) q.1 q.2) * (z ^ q.1 * ∏ i : Fin r, (w' i) ^ (q.2 i))) := by
          have h1 := hsum_all.comp_injective e.injective
          refine h1.congr fun ⟨m, β⟩ => ?_
          simp [e, Fin.prod_univ_succ]
        unfold evalRestricted evalRestricted1
        rw [← Equiv.tsum_eq e]
        have heq_f : (fun q : ℕ × (Fin r → ℕ) =>
            a (e q) * ∏ i : Fin (r + 1), (Fin.cons (α := fun _ => ℤ_[p]) z w' i) ^ (e q i)) =
            (fun q : ℕ × (Fin r → ℕ) =>
              a (Fin.cons (α := fun _ => ℕ) q.1 q.2) * (z ^ q.1 * ∏ i : Fin r, (w' i) ^ (q.2 i))) := by
          ext ⟨m, β⟩
          simp [e, Fin.prod_univ_succ]
        rw [heq_f, hsum_prod.tsum_prod]
        refine tsum_congr fun m => ?_
        dsimp only [c, evalRestricted]
        rw [← (padicInt_summable_multivar (ha_slice m) w').tsum_mul_right]
        refine tsum_congr fun β => ?_
        ring
      have hvan_c : ∀ v0 : ℤ, evalRestricted1 c ((w0 0 + (d : ℤ) * v0 : ℤ) : ℤ_[p]) = 0 := by
        intro v0
        rw [← hfubini]
        have harg : Fin.cons (α := fun _ => ℤ_[p]) ((w0 0 + (d : ℤ) * v0 : ℤ) : ℤ_[p]) w' =
            fun i : Fin (r + 1) =>
              ((w0 i + (d : ℤ) * Fin.cons (α := fun _ => ℤ) v0 v' i : ℤ) : ℤ_[p]) := by
          ext i
          refine Fin.cases ?_ ?_ i
          · simp
          · intro j; simp [w']
        rw [harg]
        exact hvan (Fin.cons (α := fun _ => ℤ) v0 v')
      by_contra hck
      have hfin := strassmann_one_var_finite c hc_tendsto ⟨k, hck⟩
      have hinj : Function.Injective (fun v0 : ℤ => ((w0 0 + (d : ℤ) * v0 : ℤ) : ℤ_[p])) := by
        intro x y hxy
        have h1 : w0 0 + (d : ℤ) * x = w0 0 + (d : ℤ) * y := Int.cast_injective hxy
        have hd0 : (d : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hd.ne'
        exact mul_left_cancel₀ hd0 (add_left_cancel h1)
      have hinf : (Set.range (fun v0 : ℤ => ((w0 0 + (d : ℤ) * v0 : ℤ) : ℤ_[p]))).Infinite :=
        Set.infinite_range_of_injective hinj
      have hsub : Set.range (fun v0 : ℤ => ((w0 0 + (d : ℤ) * v0 : ℤ) : ℤ_[p])) ⊆
          {z : ℤ_[p] | evalRestricted1 c z = 0} := by
        rintro z ⟨v0, rfl⟩
        exact hvan_c v0
      exact hinf (hfin.subset hsub)
    intro α
    have ha_k := ha.comp (hcons_inj (α 0)).tendsto_cofinite
    have hzero := ih (fun β => a (Fin.cons (α := fun _ => ℕ) (α 0) β)) (Fin.tail w0) d hd ha_k
      (fun v' => hslice_zero (α 0) v') (Fin.tail α)
    have hα : Fin.cons (α := fun _ => ℕ) (α 0) (Fin.tail α) = α := by
      ext i
      refine Fin.cases (by simp) (fun j => rfl) i
    rwa [hα] at hzero

private lemma int_mul_rat_eq_int (d : ℕ) (q : ℚ) (hdvd : q.den ∣ d) :
    ∃ m : ℤ, (m : ℚ) = (d : ℚ) * q := by
  obtain ⟨k, hk⟩ := hdvd
  refine ⟨(k : ℤ) * q.num, ?_⟩
  have hq : q * (q.den : ℚ) = (q.num : ℚ) := Rat.mul_den_eq_num q
  calc (((k : ℤ) * q.num : ℤ) : ℚ)
      = (k : ℚ) * (q.num : ℚ) := by push_cast; rfl
    _ = (k : ℚ) * (q * (q.den : ℚ)) := by rw [← hq]
    _ = ((q.den * k : ℕ) : ℚ) * q := by push_cast; ring
    _ = (d : ℚ) * q := by rw [← hk]

private lemma span_Q_eq_top_imp_isFullRank {r : ℕ} (Λ : AddSubgroup (Fin r → ℤ))
    (hspan : Submodule.span ℚ
      ((fun u : Fin r → ℤ => (fun j : Fin r => (u j : ℚ))) '' (Λ : Set (Fin r → ℤ))) = ⊤) :
    IsFullRank Λ := by
  classical
  have hbasis : ∀ i : Fin r, ∃ di : ℕ, 0 < di ∧ Pi.single (M := fun _ => ℤ) i (di : ℤ) ∈ Λ := by
    intro i
    have hmem : Pi.single (M := fun _ => ℚ) i (1 : ℚ) ∈ Submodule.span ℚ
        ((fun u : Fin r → ℤ => (fun j : Fin r => (u j : ℚ))) '' (Λ : Set (Fin r → ℤ))) := by
      rw [hspan]; trivial
    rw [Finsupp.mem_span_image_iff_linearCombination] at hmem
    obtain ⟨f, hf_supp, hf_eq⟩ := hmem
    let di : ℕ := ∏ u ∈ f.support, (f u).den
    have hdi_pos : 0 < di := Finset.prod_pos fun u _ => (f u).pos
    have hcoeff : ∀ u ∈ f.support, ∃ m : ℤ, (m : ℚ) = (di : ℚ) * f u := fun u hu =>
      int_mul_rat_eq_int di (f u) (Finset.dvd_prod_of_mem _ hu)
    choose m hm using hcoeff
    let vec : Fin r → ℤ := ∑ u ∈ f.support.attach, m u.1 u.2 • u.1
    have hvec_mem : vec ∈ Λ := by
      refine AddSubgroup.sum_mem Λ fun u _ => ?_
      have huΛ : u.1 ∈ (Λ : Set (Fin r → ℤ)) := hf_supp u.2
      exact Λ.zsmul_mem huΛ _
    have hvec_eq : vec = Pi.single (M := fun _ => ℤ) i (di : ℤ) := by
      ext j
      apply Int.cast_injective (α := ℚ)
      have h1 : ((vec j : ℤ) : ℚ) =
          ∑ u ∈ f.support, ((di : ℚ) * f u) * (u j : ℚ) := by
        simp only [vec, Finset.sum_apply, Pi.smul_apply, Int.cast_sum]
        rw [← Finset.sum_attach (s := f.support) (f := fun u => ((di : ℚ) * f u) * (u j : ℚ))]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [zsmul_eq_mul, Int.cast_mul, Int.cast_id, hm u.1 u.2]
      have h2 : (∑ u ∈ f.support, f u * (u j : ℚ)) = Pi.single (M := fun _ => ℚ) i (1 : ℚ) j := by
        have hlin := congrFun hf_eq j
        simpa [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul] using hlin
      rw [h1]
      calc ∑ u ∈ f.support, ((di : ℚ) * f u) * (u j : ℚ)
          = (di : ℚ) * ∑ u ∈ f.support, f u * (u j : ℚ) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => by ring
        _ = (di : ℚ) * Pi.single (M := fun _ => ℚ) i (1 : ℚ) j := by rw [h2]
        _ = ((Pi.single (M := fun _ => ℤ) i (di : ℤ) j : ℤ) : ℚ) := by
              by_cases hj : j = i
              · subst hj; simp
              · simp [hj]
    refine ⟨di, hdi_pos, ?_⟩
    rw [← hvec_eq]
    exact hvec_mem
  choose dVec hdPos hdMem using hbasis
  let d : ℕ := ∏ i : Fin r, dVec i
  have hd_pos : 0 < d := Finset.prod_pos fun i _ => hdPos i
  refine ⟨d, hd_pos, fun w => ?_⟩
  have hsingle : ∀ i : Fin r, Pi.single (M := fun _ => ℤ) i (d : ℤ) ∈ Λ := by
    intro i
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem dVec (Finset.mem_univ i)
    have hmul : Pi.single (M := fun _ => ℤ) i (d : ℤ) =
        (k : ℤ) • Pi.single (M := fun _ => ℤ) i (dVec i : ℤ) := by
      ext j
      by_cases hj : j = i
      · subst hj
        simp only [Pi.smul_apply, Pi.single_eq_same, zsmul_eq_mul, Int.cast_id]
        change (d : ℤ) = (k : ℤ) * (dVec j : ℤ)
        dsimp only [d]
        rw [hk]
        push_cast
        ring
      · simp [hj]
    rw [hmul]
    exact Λ.zsmul_mem (hdMem i) _
  have hw_eq : (fun i : Fin r => (d : ℤ) * w i) =
      ∑ i : Fin r, w i • Pi.single (M := fun _ => ℤ) i (d : ℤ) := by
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply]
    rw [Finset.sum_eq_single j]
    · simp [mul_comm]
    · intro i _ hij
      simp [Pi.single_eq_of_ne (Ne.symm hij)]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  rw [hw_eq]
  exact AddSubgroup.sum_mem Λ fun i _ => Λ.zsmul_mem (hsingle i) _

private lemma not_isFullRank_exists_ortho {r : ℕ} (Λ : AddSubgroup (Fin r → ℤ))
    (hnot : ¬ IsFullRank Λ) :
    ∃ c : Fin r → ℤ, (∃ i0 : Fin r, c i0 ≠ 0) ∧ ∀ u ∈ Λ, ∑ i : Fin r, c i * u i = 0 := by
  classical
  let castQ : (Fin r → ℤ) → (Fin r → ℚ) := fun u j => (u j : ℚ)
  let W : Submodule ℚ (Fin r → ℚ) := Submodule.span ℚ (castQ '' (Λ : Set (Fin r → ℤ)))
  have hW_ne : W ≠ ⊤ := fun htop => hnot (span_Q_eq_top_imp_isFullRank Λ htop)
  obtain ⟨W', hcompl⟩ := Submodule.exists_isCompl W
  have hW'_ne : W' ≠ ⊥ := by
    intro hbot
    apply hW_ne
    have h1 := hcompl.sup_eq_top
    rw [hbot, sup_bot_eq] at h1
    exact h1
  obtain ⟨w', hw'_mem, hw'_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW'_ne
  let eProd : (W × W') ≃ₗ[ℚ] (Fin r → ℚ) := Submodule.prodEquivOfIsCompl W W' hcompl
  let proj : (Fin r → ℚ) →ₗ[ℚ] W' := (LinearMap.snd ℚ W W').comp eProd.symm.toLinearMap
  have hproj_W : ∀ x ∈ W, proj x = 0 := by
    intro x hx
    have h1 : eProd.symm x = (⟨x, hx⟩, 0) := by
      apply eProd.injective
      rw [eProd.apply_symm_apply]
      change x = (⟨x, hx⟩ : W).1 + (0 : W').1
      simp
    simp [proj, h1]
  have hproj_w' : proj w' = ⟨w', hw'_mem⟩ := by
    have h1 : eProd.symm w' = (0, ⟨w', hw'_mem⟩) := by
      apply eProd.injective
      rw [eProd.apply_symm_apply]
      change w' = (0 : W).1 + (⟨w', hw'_mem⟩ : W').1
      simp
    simp [proj, h1]
  let bW' := Module.Basis.ofVectorSpace ℚ W'
  have hne_repr : bW'.repr ⟨w', hw'_mem⟩ ≠ 0 := by
    intro h0
    apply hw'_ne
    have h1 : (⟨w', hw'_mem⟩ : W') = 0 := bW'.repr.injective (by simpa using h0)
    exact congrArg Subtype.val h1
  obtain ⟨idx, hidx⟩ : ∃ idx, bW'.repr ⟨w', hw'_mem⟩ idx ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hne_repr
    ext idx
    exact hall idx
  let coord : W' →ₗ[ℚ] ℚ := (Finsupp.lapply idx).comp bW'.repr.toLinearMap
  let φ : (Fin r → ℚ) →ₗ[ℚ] ℚ := coord.comp proj
  have hφ_W : ∀ x ∈ W, φ x = 0 := fun x hx => by simp [φ, hproj_W x hx]
  have hφ_ne : φ w' ≠ 0 := by
    change bW'.repr (proj w') idx ≠ 0
    rw [hproj_w']
    exact hidx
  let v : Fin r → ℚ := fun i => φ (Pi.single i 1)
  have hv_ne : ∃ i0 : Fin r, v i0 ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hφ_ne
    have hw'_sum : w' = ∑ i : Fin r, w' i • Pi.single i (1 : ℚ) := by
      ext j
      simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
    rw [hw'_sum, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_smul]
    change w' i * v i = 0
    rw [hall i, mul_zero]
  let D : ℕ := ∏ i : Fin r, (v i).den
  have hD_pos : 0 < D := Finset.prod_pos fun i _ => (v i).pos
  have hc_ex : ∀ i : Fin r, ∃ ci : ℤ, (ci : ℚ) = (D : ℚ) * v i := fun i =>
    int_mul_rat_eq_int D (v i) (Finset.dvd_prod_of_mem (fun j => (v j).den) (Finset.mem_univ i))
  choose c hc using hc_ex
  refine ⟨c, ?_, ?_⟩
  · obtain ⟨i0, hi0⟩ := hv_ne
    refine ⟨i0, ?_⟩
    intro h0
    have hq0 : (D : ℚ) * v i0 = 0 := by rw [← hc i0, h0, Int.cast_zero]
    have hD0 : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
    exact hi0 ((mul_eq_zero.mp hq0).resolve_left hD0)
  · intro u hu
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_zero, Int.cast_sum]
    have hsum : ∑ i : Fin r, ((c i * u i : ℤ) : ℚ) = (D : ℚ) * φ (castQ u) := by
      have hu_sum : castQ u = ∑ i : Fin r, (u i : ℚ) • Pi.single i (1 : ℚ) := by
        ext j
        simp [castQ, Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
      rw [hu_sum, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul, Int.cast_mul, hc i]
      ring
    rw [hsum]
    have huW : castQ u ∈ W := Submodule.subset_span ⟨u, hu, rfl⟩
    rw [hφ_W _ huW, mul_zero]

private lemma not_isFullRank_exists_vanishing {r : ℕ} (w0 : Fin r → ℤ)
    (Λ : AddSubgroup (Fin r → ℤ)) (hnot : ¬ IsFullRank Λ) :
    ∃ a : (Fin r → ℕ) → ℤ_[p],
      Filter.Tendsto (fun α : Fin r → ℕ => ‖a α‖) Filter.cofinite (nhds 0) ∧
      (∀ w : Fin r → ℤ, w - w0 ∈ Λ → evalRestricted a (fun i => (w i : ℤ_[p])) = 0) ∧
      ¬ (∀ α : Fin r → ℕ, a α = 0) := by
  classical
  obtain ⟨c, ⟨i0, hi0⟩, hortho⟩ := not_isFullRank_exists_ortho Λ hnot
  let a : (Fin r → ℕ) → ℤ_[p] := fun α =>
    if α = 0 then -(∑ i : Fin r, (c i : ℤ_[p]) * (w0 i : ℤ_[p]))
    else if h : ∃ i : Fin r, α = Pi.single i 1 then (c h.choose : ℤ_[p])
    else 0
  have hsingle_ne0 : ∀ i : Fin r, Pi.single i (1 : ℕ) ≠ (0 : Fin r → ℕ) := by
    intro i h0
    have := congrFun h0 i
    simp at this
  have hsingle_inj : Function.Injective (fun i : Fin r => Pi.single i (1 : ℕ)) := by
    intro i j hij
    by_contra hne
    have := congrFun hij i
    simp [hne] at this
  have ha_single : ∀ i : Fin r, a (Pi.single i 1) = (c i : ℤ_[p]) := by
    intro i
    have hex : ∃ j : Fin r, Pi.single (M := fun _ => ℕ) i 1 = Pi.single j 1 := ⟨i, rfl⟩
    simp only [a, hsingle_ne0 i, ↓reduceIte, hex, ↓reduceDIte]
    have heq : hex.choose = i := (hsingle_inj hex.choose_spec).symm
    rw [heq]
  have ha_zero_pt : a 0 = -(∑ i : Fin r, (c i : ℤ_[p]) * (w0 i : ℤ_[p])) := by
    simp [a]
  let supp : Finset (Fin r → ℕ) := insert 0 (Finset.univ.image (fun i : Fin r => Pi.single i 1))
  have ha_out : ∀ α : Fin r → ℕ, α ∉ supp → a α = 0 := by
    intro α hα
    simp only [supp, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, not_or,
      not_exists] at hα
    have hnotex : ¬ ∃ i : Fin r, α = Pi.single i 1 := fun ⟨i, hi⟩ => hα.2 i hi.symm
    simp [a, hα.1, hnotex]
  refine ⟨a, ?_, ?_, ?_⟩
  · rw [Metric.tendsto_nhds]
    intro ε hε
    rw [Filter.eventually_cofinite]
    refine supp.finite_toSet.subset ?_
    intro α hα
    by_contra hnotmem
    have h0 : a α = 0 := ha_out α hnotmem
    apply hα
    simpa [h0] using hε
  · intro w hw
    unfold evalRestricted
    rw [tsum_eq_sum (s := supp)]
    · rw [Finset.sum_insert]
      · have hprod0 : ∏ i : Fin r, (w i : ℤ_[p]) ^ ((0 : Fin r → ℕ) i) = 1 := by simp
        rw [hprod0, mul_one, ha_zero_pt, Finset.sum_image (fun i _ j _ hij => hsingle_inj hij)]
        have hterm : ∀ i : Fin r,
            a (Pi.single i 1) * ∏ j : Fin r, (w j : ℤ_[p]) ^ (Pi.single i (1 : ℕ) j) =
            (c i : ℤ_[p]) * (w i : ℤ_[p]) := by
          intro i
          rw [ha_single i]
          congr 1
          rw [Finset.prod_eq_single i]
          · simp
          · intro j _ hji; simp [Pi.single_eq_of_ne hji]
          · intro hi; exact (hi (Finset.mem_univ i)).elim
        rw [Finset.sum_congr rfl fun i _ => hterm i]
        have hsub_eq : -(∑ i : Fin r, (c i : ℤ_[p]) * (w0 i : ℤ_[p])) +
            ∑ i : Fin r, (c i : ℤ_[p]) * (w i : ℤ_[p]) =
            ((∑ i : Fin r, c i * (w - w0) i : ℤ) : ℤ_[p]) := by
          push_cast
          rw [add_comm, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [Pi.sub_apply, Int.cast_sub]
          ring
        rw [hsub_eq, hortho (w - w0) hw, Int.cast_zero]
      · simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        intro i hi
        exact hsingle_ne0 i hi
    · intro α hα
      rw [ha_out α hα, zero_mul]
  · intro hall
    have h0 : a (Pi.single i0 1) = 0 := hall (Pi.single i0 1)
    rw [ha_single i0] at h0
    exact hi0 (Int.cast_injective (α := ℤ_[p]) (by simpa using h0))

end Multivariate

/-! ### Part 3 Helpers: Odd-Prime Legendre--Mahler Valuation Bound -/

private lemma padic_legendre_mahler_bound
    (p : ℕ) [Fact p.Prime] (hp2 : 2 < p) (r : ℕ) (j : Fin r → ℕ) :
    (∀ i : Fin r, (p - 1) * padicValNat p (j i).factorial ≤ j i) ∧
    ((∑ i : Fin r, j i : ℕ) : ℚ) * (1 - 1 / ((p : ℚ) - 1)) ≤
      ((∑ i : Fin r, j i : ℕ) : ℚ) - ∑ i : Fin r, (padicValNat p (j i).factorial : ℚ) ∧
    ((∑ i : Fin r, j i : ℕ) : ℚ) / 2 ≤
      ((∑ i : Fin r, j i : ℕ) : ℚ) * (1 - 1 / ((p : ℚ) - 1)) := by
  have hleg : ∀ i : Fin r, (p - 1) * padicValNat p (j i).factorial ≤ j i := by
    intro i
    by_cases h0 : j i = 0
    · simp [h0]
    · exact le_of_lt (sub_one_mul_padicValNat_factorial_lt_of_ne_zero p h0)
  have hp1_pos : (0 : ℚ) < (p : ℚ) - 1 := by
    have : (2 : ℚ) < (p : ℚ) := by exact_mod_cast hp2
    linarith
  have hsum_leg : ((p : ℚ) - 1) * (∑ i : Fin r, (padicValNat p (j i).factorial : ℚ)) ≤
      ((∑ i : Fin r, j i : ℕ) : ℚ) := by
    rw [Finset.mul_sum, Nat.cast_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hq : (((p - 1) * padicValNat p (j i).factorial : ℕ) : ℚ) ≤ (j i : ℚ) := by
      exact_mod_cast hleg i
    have hsub : ((p - 1 : ℕ) : ℚ) = (p : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
    simpa [Nat.cast_mul, hsub] using hq
  have hdiv : ∑ i : Fin r, (padicValNat p (j i).factorial : ℚ) ≤
      ((∑ i : Fin r, j i : ℕ) : ℚ) / ((p : ℚ) - 1) := by
    rw [le_div_iff₀ hp1_pos, mul_comm]
    exact hsum_leg
  have hmid : ((∑ i : Fin r, j i : ℕ) : ℚ) * (1 - 1 / ((p : ℚ) - 1)) ≤
      ((∑ i : Fin r, j i : ℕ) : ℚ) - ∑ i : Fin r, (padicValNat p (j i).factorial : ℚ) := by
    have hmul : ((∑ i : Fin r, j i : ℕ) : ℚ) * (1 - 1 / ((p : ℚ) - 1)) =
        ((∑ i : Fin r, j i : ℕ) : ℚ) - ((∑ i : Fin r, j i : ℕ) : ℚ) / ((p : ℚ) - 1) := by
      ring
    linarith
  have hhalf : ((∑ i : Fin r, j i : ℕ) : ℚ) / 2 ≤
      ((∑ i : Fin r, j i : ℕ) : ℚ) * (1 - 1 / ((p : ℚ) - 1)) := by
    have hp3 : (2 : ℚ) ≤ (p : ℚ) - 1 := by
      have : (3 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (show 3 ≤ p by omega)
      linarith
    have hinv : 1 / ((p : ℚ) - 1) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 2) hp3
    have hnn : (0 : ℚ) ≤ ((∑ i : Fin r, j i : ℕ) : ℚ) := Nat.cast_nonneg _
    have h1 : (1 : ℚ) / 2 ≤ 1 - 1 / ((p : ℚ) - 1) := by linarith
    calc ((∑ i : Fin r, j i : ℕ) : ℚ) / 2
        = ((∑ i : Fin r, j i : ℕ) : ℚ) * (1 / 2) := by ring
      _ ≤ ((∑ i : Fin r, j i : ℕ) : ℚ) * (1 - 1 / ((p : ℚ) - 1)) :=
          mul_le_mul_of_nonneg_left h1 hnn
  exact ⟨hleg, hmid, hhalf⟩

/-! ### Main Theorem -/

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
  refine ⟨?_, ?_, ?_⟩
  · intro p _
    refine ⟨?_, strassmann_sharp⟩
    intro a ha hne
    exact ⟨weierstrass_deg_exists_unique a ha hne,
      fun N R hNR => strassmann_ncard_le_of_weierstrass_deg N a R ha hNR⟩
  · intro p _ r w0 Λ
    have hfull : IsFullRank Λ →
        ∀ a : (Fin r → ℕ) → ℤ_[p],
          Filter.Tendsto (fun α : Fin r → ℕ => ‖a α‖) Filter.cofinite (nhds 0) →
          (∀ w : Fin r → ℤ, w - w0 ∈ Λ → evalRestricted a (fun i => (w i : ℤ_[p])) = 0) →
          ∀ α : Fin r → ℕ, a α = 0 := by
      rintro ⟨d, hd, hdΛ⟩ a ha hvan
      refine multivar_strassmann_aux r a w0 d hd ha fun v => hvan _ ?_
      have hsub : (fun i => w0 i + (d : ℤ) * v i) - w0 = (fun i => (d : ℤ) * v i) := by
        ext i; simp
      rw [hsub]
      exact hdΛ v
    refine ⟨?_, ?_⟩
    · intro hΛ a ha
      refine ⟨⟨fun ha0 w => by simp [evalRestricted, ha0],
        fun hall => hfull hΛ a ha (fun w _ => hall _)⟩,
        ⟨fun ha0 w _ => by simp [evalRestricted, ha0], hfull hΛ a ha⟩⟩
    · refine ⟨hfull, ?_⟩
      intro hall
      by_contra hnot
      obtain ⟨a, ha, hvan, hne⟩ := not_isFullRank_exists_vanishing (p := p) w0 Λ hnot
      exact hne (hall a ha hvan)
  · exact padic_legendre_mahler_bound

end PadicStrassmann
