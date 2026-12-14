/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import SkolemSemiabelian.Defs.Core
public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
public import Mathlib.Tactic

/-!
# Single-Disk `p`-Adic Mahler--Tate Interpolation, Multivariate Strassmann, and Parallel Certificates

Unconditional pure-Mathlib proofs of:
- Section 5.2, Proposition 5.1 (Legendre--Mahler `p`-adic valuation lower bound for `p > 2`)
- Section 5.2, Proposition 5.1 (1-variable Strassmann root finiteness in `ℤ_[p]⟨X⟩` and
  multivariate Strassmann vanishing on full-rank cosets in `ℤ^r`)
- Sections 5.1--5.2 (Certificate 1 whole-class soundness and converse, Certificate 2
  rank-reduction soundness, `IsFullRank → ¬ HasRankLt Λ r`, and mutual exhaustion)
-/

@[expose] public section

namespace SkolemSemiabelian

universe u

open scoped BigOperators

/-! ### Part 1: Legendre--Mahler `p`-Adic Valuation Bound -/

/-- Section 5.2, Proposition 5.1 (Legendre--Mahler `p`-adic valuation bound for odd primes). -/
theorem padic_legendre_mahler_valuation_bound_impl :
    ∀ (p : ℕ) [Fact p.Prime], 2 < p → ∀ (r : ℕ) (j : Fin r → ℕ),
      (∀ i : Fin r, (p - 1) * padicValNat p (j i).factorial ≤ j i) ∧
      ((∑ i : Fin r, j i : ℕ) : ℚ) * (1 - 1 / ((p : ℚ) - 1)) ≤
        ((∑ i : Fin r, j i : ℕ) : ℚ) - ∑ i : Fin r, (padicValNat p (j i).factorial : ℚ) ∧
      ((∑ i : Fin r, j i : ℕ) : ℚ) / 2 ≤
        ((∑ i : Fin r, j i : ℕ) : ℚ) * (1 - 1 / ((p : ℚ) - 1)) := by
  intro p hp hp2 r j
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

/-! ### Part 2: Univariate and Multivariate Strassmann Vanishing over `ℤ_[p]` -/

section PadicStrassmann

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

/-- Existence of a strict upper bound `< R` on all tail terms `k > N` when `a k → 0`
and `‖a k‖ < R` for every `k > N`. -/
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

/-- Inductive Strassmann root-finiteness: a restricted series of Weierstrass degree `N`
has at most `N` zeros in `ℤ_[p]` (in particular, finitely many). -/
private lemma strassmann_finite_of_weierstrass_deg :
    ∀ (N : ℕ) (a : ℕ → ℤ_[p]) (R : ℝ),
      Filter.Tendsto a Filter.atTop (nhds 0) →
      0 < R →
      ‖a N‖ = R →
      (∀ k, k ≤ N → ‖a k‖ ≤ R) →
      (∀ k, N < k → ‖a k‖ < R) →
      {z : ℤ_[p] | evalRestricted1 a z = 0}.Finite := by
  intro N
  induction N with
  | zero =>
    intro a R ha hR hN _ htail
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
    exact Set.finite_empty
  | succ N ih =>
    intro a R ha hR hN hle htail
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
      -- `b m → 0` as `m → ∞`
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
      -- Recurrence `b m = a (m + 1) + z0 * b (m + 1)`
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
      -- Factorization `evalRestricted1 a z = (z - z0) * evalRestricted1 b z`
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
      -- Check Weierstrass degree `N` for `b`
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
      have hfin_b : {z : ℤ_[p] | evalRestricted1 b z = 0}.Finite :=
        ih b R hb_tendsto hR hb_N hb_le (fun m hm => lt_of_le_of_lt (hb_tail m hm) hR'_lt)
      refine (hfin_b.insert z0).subset ?_
      intro z hz
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff] at hz ⊢
      rw [hfac z, mul_eq_zero, sub_eq_zero] at hz
      exact hz
    · push Not at hroot
      have hempty : {z : ℤ_[p] | evalRestricted1 a z = 0} = ∅ := by
        ext z; simp [hroot z]
      rw [hempty]
      exact Set.finite_empty

private lemma strassmann_one_var (a : ℕ → ℤ_[p])
    (ha : Filter.Tendsto a Filter.atTop (nhds 0)) (hne : ∃ k : ℕ, a k ≠ 0) :
    {z : ℤ_[p] | evalRestricted1 a z = 0}.Finite := by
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
  exact strassmann_finite_of_weierstrass_deg N a R ha hR_pos hN_eq
    (fun k _ => hR_ge_all k) hN_tail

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
      have hfin := strassmann_one_var c hc_tendsto ⟨k, hck⟩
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

end PadicStrassmann

/-- Section 5.2, Proposition 5.1 (Univariate and multivariate Strassmann vanishing on
full-rank cosets in `ℤ^r`). -/
theorem multivariate_strassmann_full_rank_coset_vanishing_impl :
    (∀ (p : ℕ) [Fact p.Prime] (a : ℕ → ℤ_[p]),
      Filter.Tendsto a Filter.atTop (nhds 0) →
      (∃ k : ℕ, a k ≠ 0) →
      {z : ℤ_[p] | evalRestricted1 a z = 0}.Finite) ∧
    (∀ (p : ℕ) [Fact p.Prime] (r : ℕ) (a : (Fin r → ℕ) → ℤ_[p])
        (w0 : Fin r → ℤ) (Λ : AddSubgroup (Fin r → ℤ)),
      Filter.Tendsto (fun α : Fin r → ℕ => ‖a α‖) Filter.cofinite (nhds 0) →
      IsFullRank Λ →
      (∀ w : Fin r → ℤ, w - w0 ∈ Λ → evalRestricted a (fun i => (w i : ℤ_[p])) = 0) →
      (∀ α : Fin r → ℕ, a α = 0) ∧ (∀ w : Fin r → ℤ_[p], evalRestricted a w = 0)) := by
  refine ⟨fun p _ a ha hne => strassmann_one_var a ha hne, ?_⟩
  intro p _ r a w0 Λ ha ⟨d, hd, hdΛ⟩ hvan
  have hvan_grid : ∀ v : Fin r → ℤ,
      evalRestricted a (fun i => ((w0 i + (d : ℤ) * v i : ℤ) : ℤ_[p])) = 0 := by
    intro v
    have hmem : (fun i => w0 i + (d : ℤ) * v i) - w0 ∈ Λ := by
      have : (fun i => w0 i + (d : ℤ) * v i) - w0 = (fun i => (d : ℤ) * v i) := by
        ext i; simp
      rw [this]
      exact hdΛ v
    exact hvan _ hmem
  have ha0 : ∀ α : Fin r → ℕ, a α = 0 := multivar_strassmann_aux r a w0 d hd ha hvan_grid
  refine ⟨ha0, ?_⟩
  intro w
  simp [evalRestricted, ha0]

/-! ### Part 3: Parallel Certificate Soundness and Full-Rank vs. Rank-Drop Exclusion -/

/-- Sections 5.1--5.2 (Certificate 1 whole-class soundness/converse, Certificate 2
rank-reduction soundness, `IsFullRank → ¬ HasRankLt Λ r`, and mutual exhaustion). -/
theorem parallel_certificate_soundness_and_rank_drop_impl :
    (∀ {G : Type u} [AddCommGroup G] (r : ℕ) (b : G) (g : Fin r → G) (X : Set G)
        (N : ℕ) (c : Fin r → ℤ),
      ((∃ Y : Set G, Y ⊆ X ∧ evalAffineGroup b g c ∈ Y ∧
          ∀ i : Fin r, ∀ y ∈ Y, y + (N : ℤ) • g i ∈ Y ∧ y - (N : ℤ) • g i ∈ Y) ↔
        residueClass N c ⊆ returnSet b g X)) ∧
    (∀ {G : Type u} [AddCommGroup G] (r : ℕ) (b : G) (g : Fin r → G) (X : Set G)
        (N : ℕ) (c : Fin r → ℤ) (R_s : Set (Fin r → ℤ)) (L : List (IntCoset r)),
      returnSet b g X ⊆ R_s →
      {w : Fin r → ℤ | affineShiftZ N c w ∈ R_s} = (⋃ C ∈ L, C.toSet) →
      residueClass N c ∩ returnSet b g X ⊆
        ⋃ C ∈ L, {z : Fin r → ℤ | ∃ w ∈ C.toSet, z = affineShiftZ N c w}) ∧
    (∀ (r : ℕ) (Λ : AddSubgroup (Fin r → ℤ)),
      1 ≤ r → IsFullRank Λ → ¬ HasRankLt Λ r) ∧
    (∀ (r : ℕ) (W_sc : Set (Fin r → ℤ)) (L : List (IntCoset r)),
      1 ≤ r →
      W_sc = (⋃ C ∈ L, C.toSet) →
      (∀ C : IntCoset r, C.toSet ⊆ W_sc → IsFullRank C.sub → W_sc = Set.univ) →
      (∃ w_c : Fin r → ℤ, w_c ∉ W_sc) →
      ∀ C ∈ L, ¬ IsFullRank C.sub) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: Certificate 1 soundness & converse
    intro G _ r b g X N c
    constructor
    · rintro ⟨Y, hYX, hcY, hinv⟩ z ⟨w, rfl⟩
      have hinv_z : ∀ (i : Fin r) (k : ℤ) (y : G), y ∈ Y → y + (k * (N : ℤ)) • g i ∈ Y := by
        intro i k y hy
        induction k using Int.induction_on with
        | zero => simpa using hy
        | succ n ih =>
          have hstep := (hinv i _ ih).1
          have heq : y + ((n : ℤ) * (N : ℤ)) • g i + (N : ℤ) • g i =
              y + (((n : ℤ) + 1) * (N : ℤ)) • g i := by
            rw [add_assoc, ← add_zsmul]; congr 2; ring
          rwa [← heq]
        | pred n ih =>
          have hstep := (hinv i _ ih).2
          have heq : y + ((-(n : ℤ)) * (N : ℤ)) • g i - (N : ℤ) • g i =
              y + ((-(n : ℤ) - 1) * (N : ℤ)) • g i := by
            rw [sub_eq_add_neg, add_assoc, ← neg_zsmul, ← add_zsmul]; congr 2; ring
          rwa [← heq]
      have hsum_mem : ∀ (S : Finset (Fin r)),
          evalAffineGroup b g c + ∑ i ∈ S, ((N : ℤ) * w i) • g i ∈ Y := by
        intro S
        induction S using Finset.induction_on with
        | empty => simpa using hcY
        | @insert a t ha ih =>
          rw [Finset.sum_insert ha]
          have hstep := hinv_z a (w a) _ ih
          have heq : evalAffineGroup b g c + ∑ i ∈ t, ((N : ℤ) * w i) • g i +
              (w a * (N : ℤ)) • g a =
              evalAffineGroup b g c + (((N : ℤ) * w a) • g a + ∑ i ∈ t, ((N : ℤ) * w i) • g i) := by
            rw [mul_comm (w a) (N : ℤ)]
            abel
          rwa [← heq]
      have hmemY : evalAffineGroup b g (fun i => c i + (N : ℤ) * w i) ∈ Y := by
        have heq : evalAffineGroup b g (fun i => c i + (N : ℤ) * w i) =
            evalAffineGroup b g c + ∑ i : Fin r, ((N : ℤ) * w i) • g i := by
          unfold evalAffineGroup
          simp only [add_zsmul, Finset.sum_add_distrib]
          abel
        rw [heq]
        exact hsum_mem Finset.univ
      exact hYX hmemY
    · intro hsub
      refine ⟨{y | ∃ w : Fin r → ℤ, y = evalAffineGroup b g (affineShiftZ N c w)}, ?_, ?_, ?_⟩
      · rintro y ⟨w, rfl⟩
        exact hsub ⟨w, rfl⟩
      · refine ⟨0, ?_⟩
        show evalAffineGroup b g c = evalAffineGroup b g (affineShiftZ N c 0)
        congr 1
        ext i
        simp [affineShiftZ]
      · rintro i y ⟨w, rfl⟩
        constructor
        · refine ⟨fun j => w j + (Pi.single i (1 : ℤ) : Fin r → ℤ) j, ?_⟩
          unfold evalAffineGroup affineShiftZ
          have h1 : ∀ j : Fin r,
              (c j + (N : ℤ) * (w j + (Pi.single i (1 : ℤ) : Fin r → ℤ) j)) • g j =
              (c j + (N : ℤ) * w j) • g j +
                ((N : ℤ) * (Pi.single i (1 : ℤ) : Fin r → ℤ) j) • g j := by
            intro j; rw [mul_add, ← add_assoc, add_zsmul]
          simp only [h1, Finset.sum_add_distrib]
          have h2 : ∑ j : Fin r, ((N : ℤ) * (Pi.single i (1 : ℤ) : Fin r → ℤ) j) • g j =
              (N : ℤ) • g i := by
            rw [Finset.sum_eq_single i]
            · simp
            · intro j _ hj; simp [Pi.single_eq_of_ne hj]
            · intro h; exact absurd (Finset.mem_univ i) h
          rw [h2]; abel
        · refine ⟨fun j => w j - (Pi.single i (1 : ℤ) : Fin r → ℤ) j, ?_⟩
          unfold evalAffineGroup affineShiftZ
          have h1 : ∀ j : Fin r,
              (c j + (N : ℤ) * (w j - (Pi.single i (1 : ℤ) : Fin r → ℤ) j)) • g j =
              (c j + (N : ℤ) * w j) • g j -
                ((N : ℤ) * (Pi.single i (1 : ℤ) : Fin r → ℤ) j) • g j := by
            intro j; rw [mul_sub, ← add_sub_assoc, sub_zsmul, sub_eq_add_neg]
          simp only [h1, Finset.sum_sub_distrib]
          have h2 : ∑ j : Fin r, ((N : ℤ) * (Pi.single i (1 : ℤ) : Fin r → ℤ) j) • g j =
              (N : ℤ) • g i := by
            rw [Finset.sum_eq_single i]
            · simp
            · intro j _ hj; simp [Pi.single_eq_of_ne hj]
            · intro h; exact absurd (Finset.mem_univ i) h
          rw [h2]; abel
  · -- Part 2: Certificate 2 soundness
    intro G _ r b g X N c R_s L hsub hcover z ⟨⟨w, hz⟩, hzR⟩
    have hz' : z = affineShiftZ N c w := hz
    have hwRs : affineShiftZ N c w ∈ R_s := by
      rw [← hz']; exact hsub hzR
    have hwU : w ∈ ⋃ C ∈ L, C.toSet := by
      rw [← hcover]; exact hwRs
    simp only [Set.mem_iUnion] at hwU ⊢
    obtain ⟨C, hCL, hwC⟩ := hwU
    exact ⟨C, hCL, w, hwC, hz'⟩
  · -- Part 3: Full-rank subgroup cannot have rank < r
    intro r Λ _ ⟨m, hm, hmΛ⟩ ⟨d, B, hdr, hB⟩
    let BQ : (Fin d → ℚ) →ₗ[ℚ] (Fin r → ℚ) :=
      { toFun := fun q i => ∑ j : Fin d, q j * (B (Pi.single j 1) i : ℚ)
        map_add' := fun x y => by ext i; simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun c x => by
          ext i; simp [Finset.mul_sum, mul_assoc] }
    have hBQ_int : ∀ v : Fin d → ℤ, BQ (fun j => (v j : ℚ)) = fun i => (B v i : ℚ) := by
      intro v
      ext i
      have hv : v = ∑ j : Fin d, v j • Pi.single j (1 : ℤ) := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hv, map_sum]
      simp only [BQ, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, map_zsmul,
        Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul]
    have hsurj : Function.Surjective BQ := by
      intro y
      have hbasis : ∀ i : Fin r, ∃ v : Fin d → ℤ,
          B v = fun k => (m : ℤ) * (Pi.single i (1 : ℤ) : Fin r → ℤ) k := by
        intro i
        exact hB _ (hmΛ (Pi.single i 1))
      choose vs hvs using hbasis
      refine ⟨fun j => ∑ i : Fin r, (y i / (m : ℚ)) * (vs i j : ℚ), ?_⟩
      have hmQ : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
      have hlin : (fun j => ∑ i : Fin r, (y i / (m : ℚ)) * (vs i j : ℚ)) =
          ∑ i : Fin r, (y i / (m : ℚ)) • (fun j => (vs i j : ℚ)) := by
        ext j; simp [Finset.sum_apply]
      rw [hlin, map_sum]
      ext k
      simp only [map_smul, hBQ_int, hvs, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Int.cast_mul, Int.cast_natCast]
      rw [Finset.sum_eq_single k]
      · simp [hmQ]
      · intro i _ hik; simp [Pi.single_eq_of_ne (Ne.symm hik)]
      · intro h; exact absurd (Finset.mem_univ k) h
    have hrank_le : Module.finrank ℚ (Fin r → ℚ) ≤ Module.finrank ℚ (Fin d → ℚ) :=
      LinearMap.finrank_le_finrank_of_surjective hsurj
    simp only [Module.finrank_pi, Fintype.card_fin] at hrank_le
    omega
  · -- Part 4: Mutual exhaustion
    intro r W_sc L _ hcover hdisk ⟨w_c, hw_c⟩ C hCL hfull
    have hCsub : C.toSet ⊆ W_sc := by
      rw [hcover]
      exact Set.subset_biUnion_of_mem hCL
    have huniv : W_sc = Set.univ := hdisk C hCsub hfull
    rw [huniv] at hw_c
    exact hw_c (Set.mem_univ w_c)

end SkolemSemiabelian
