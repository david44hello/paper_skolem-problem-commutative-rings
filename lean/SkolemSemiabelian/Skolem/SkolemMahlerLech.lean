/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import SkolemSemiabelian.Defs.Core
public import SkolemSemiabelian.Lift.PadicMahlerLift
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.Padics.PadicNorm
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import Mathlib.Tactic

/-!
# Unconditional `p`-Adic Skolem--Mahler--Lech Theorem over `ℚ` and `ℤ`

Complete unconditional pure-Mathlib `v4.35.0` proof of the Skolem--Mahler--Lech theorem
for arbitrary-order linear recurrences over `ℚ` (and `ℤ`):
1. Zero-root stripping (`c 0 = 0` induction) to obtain an invertible companion matrix
   `M ∈ GL_d(ℚ)` with explicit inverse `N` (`N * M = 1`).
2. Selection of an odd prime `p ≥ 3` avoiding all denominators of `M`, `N`, and initial vector `v₀`,
   lifting `M, N` to `Matrix (Fin d) (Fin d) ℤ_[p]` with `M_p * N_p = 1`.
3. Finite order `L ≥ 1` of `M_p mod p` in `GL_d(ZMod p)`, giving `M_p^L = 1 + p • B`.
4. Mahler binomial expansion using `fallingPoly`, the odd-prime Legendre--Mahler valuation
   bound (`padic_legendre_mahler_valuation_bound_impl`), ultrametric Fubini (`tsum_comm`),
   and univariate Strassmann finiteness (`multivariate_strassmann_full_rank_coset_vanishing_impl.1`)
   to conclude that `{n : ℕ | u n = 0}` is semilinear.
-/

@[expose] public section

namespace SkolemSemiabelian

open scoped BigOperators

/-! ### Part 1: Semilinear Set Combinatorics -/

private lemma isSemilinear_empty : IsSemilinear (∅ : Set ℕ) := by
  refine ⟨[], ?_⟩
  simp

private lemma isSemilinear_singleton (a : ℕ) : IsSemilinear ({a} : Set ℕ) := by
  refine ⟨[(a, 0)], ?_⟩
  ext n
  simp [arithProg]

private lemma isSemilinear_arithProg (a h : ℕ) : IsSemilinear (arithProg a h) := by
  refine ⟨[(a, h)], ?_⟩
  ext n
  simp

private lemma isSemilinear_union {S T : Set ℕ} (hS : IsSemilinear S) (hT : IsSemilinear T) :
    IsSemilinear (S ∪ T) := by
  rcases hS with ⟨LS, rfl⟩
  rcases hT with ⟨LT, rfl⟩
  refine ⟨LS ++ LT, ?_⟩
  ext n
  simp [List.mem_append, or_and_right, exists_or]

private lemma isSemilinear_of_finite {S : Set ℕ} (hfin : S.Finite) : IsSemilinear S := by
  refine ⟨hfin.toFinset.toList.map (fun a => (a, 0)), ?_⟩
  ext n
  simp [arithProg, Set.Finite.mem_toFinset]

private lemma isSemilinear_image_succ {S : Set ℕ} (hS : IsSemilinear S) :
    IsSemilinear (Nat.succ '' S) := by
  rcases hS with ⟨L, rfl⟩
  refine ⟨L.map (fun p => (p.1 + 1, p.2)), ?_⟩
  ext n
  simp only [Set.mem_image, Set.mem_iUnion, List.mem_map, Prod.exists, arithProg,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨m, ⟨a, h, hmem, k, rfl⟩, rfl⟩
    refine ⟨a + 1, h, ⟨a, h, hmem, rfl⟩, k, ?_⟩
    omega
  · rintro ⟨a', h', ⟨a, h, hmem, hpair⟩, k, rfl⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
    refine ⟨a + h * k, ⟨a, h, hmem, k, rfl⟩, ?_⟩
    omega

private lemma isSemilinear_biUnion_fin {L : ℕ} (S : Fin L → Set ℕ)
    (hS : ∀ r : Fin L, IsSemilinear (S r)) :
    IsSemilinear (⋃ r : Fin L, S r) := by
  induction L with
  | zero =>
    have hempty : (⋃ r : Fin 0, S r) = ∅ := by ext n; simp
    rw [hempty]
    exact isSemilinear_empty
  | succ L ih =>
    have hsplit : (⋃ r : Fin (L + 1), S r) = S 0 ∪ ⋃ r : Fin L, S r.succ := by
      ext n
      simp only [Set.mem_iUnion, Set.mem_union]
      constructor
      · rintro ⟨r, hr⟩
        rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨r', rfl⟩
        · exact Or.inl hr
        · exact Or.inr ⟨r', hr⟩
      · rintro (h0 | ⟨r', hr'⟩)
        · exact ⟨0, h0⟩
        · exact ⟨r'.succ, hr'⟩
    rw [hsplit]
    exact isSemilinear_union (hS 0) (ih (fun r => S r.succ) (fun r => hS r.succ))

/-! ### Part 2: Companion Matrix and Explicit Inverse when `c 0 ≠ 0` -/

private def companionMat {d : ℕ} (c : Fin (d + 1) → ℚ) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℚ :=
  Matrix.of fun i j =>
    if i.val < d then
      if j.val = i.val + 1 then 1 else 0
    else
      c j

private def companionInvMat {d : ℕ} (c : Fin (d + 1) → ℚ) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℚ :=
  Matrix.of fun i j =>
    if i.val = 0 then
      if hj : j.val < d then -(c ⟨j.val + 1, by omega⟩) / c 0
      else (c 0)⁻¹
    else
      if j.val + 1 = i.val then 1 else 0

private lemma companionInv_mul_companion {d : ℕ} (c : Fin (d + 1) → ℚ) (hc0 : c 0 ≠ 0) :
    companionInvMat c * companionMat c = 1 := by
  ext i k
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hi0 : i.val = 0
  · have hi_eq : i = 0 := Fin.ext hi0
    subst hi_eq
    by_cases hk0 : k.val = 0
    · have hk_eq : k = 0 := Fin.ext hk0
      subst hk_eq
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single (Fin.last d)]
      · simp only [companionInvMat, companionMat, Matrix.of_apply, Fin.val_zero, ↓reduceIte,
          Fin.val_last, lt_irrefl, ↓reduceDIte]
        exact inv_mul_cancel₀ hc0
      · intro j _ hjne
        have hjlt : j.val < d := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ j.2)
          (fun h => hjne (Fin.ext h))
        simp [companionMat, hjlt]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hkne : (0 : Fin (d + 1)) ≠ k := fun h => hk0 (by rw [← h]; rfl)
      simp only [hkne, ↓reduceIte]
      let kprev : Fin (d + 1) := ⟨k.val - 1, by omega⟩
      have hkprev_ne_last : kprev ≠ Fin.last d := by
        intro h
        have := congrArg Fin.val h
        dsimp [kprev] at this
        omega
      have hsub : ({kprev, Fin.last d} : Finset (Fin (d + 1))) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_pair hkprev_ne_last]
        have hkprev_lt : kprev.val < d := by dsimp [kprev]; omega
        have hkprev_succ : k.val = kprev.val + 1 := by dsimp [kprev]; omega
        have hk_mk : (⟨kprev.val + 1, by omega⟩ : Fin (d + 1)) = k := Fin.ext (by dsimp [kprev]; omega)
        simp only [companionInvMat, companionMat, Matrix.of_apply, Fin.val_zero, ↓reduceIte,
          hkprev_lt, ↓reduceDIte, hkprev_succ, mul_one, Fin.val_last, lt_irrefl, hk_mk]
        field_simp [hc0]
        ring
      · intro j _ hjnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hjnot
        have hjlt : j.val < d := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ j.2)
          (fun h => hjnot.2 (Fin.ext h))
        have hkne' : k.val ≠ j.val + 1 := by
          intro h
          exact hjnot.1 (Fin.ext (by dsimp [kprev]; omega))
        simp [companionMat, hjlt, hkne']
  · let iprev : Fin (d + 1) := ⟨i.val - 1, by omega⟩
    have hine : i ≠ 0 := fun h => hi0 (by rw [h]; rfl)
    rw [Finset.sum_eq_single iprev]
    · have hip_eq : iprev.val + 1 = i.val := by dsimp [iprev]; omega
      have hip_lt : iprev.val < d := by dsimp [iprev]; omega
      simp only [companionInvMat, companionMat, Matrix.of_apply, hi0, ↓reduceIte, hip_eq, one_mul,
        hip_lt]
      by_cases hik : i = k
      · subst hik; simp
      · have hne : k.val ≠ i.val := fun h => hik (Fin.ext h.symm)
        simp [hik, hne]
    · intro j _ hjne
      have hj_ne : j.val + 1 ≠ i.val := by
        intro h; exact hjne (Fin.ext (by dsimp [iprev]; omega))
      simp [companionInvMat, hine, hj_ne]
    · intro h; exact absurd (Finset.mem_univ _) h

private lemma companion_mulVec_state {d : ℕ} (c : Fin (d + 1) → ℚ) (u : ℕ → ℚ)
    (hu : IsLinearRecurrence (d + 1) c u) (n : ℕ) :
    (companionMat c).mulVec (fun i : Fin (d + 1) => u (n + i.val)) =
      fun i : Fin (d + 1) => u (n + 1 + i.val) := by
  funext i
  rw [Matrix.mulVec, dotProduct]
  by_cases hi : i.val < d
  · let inext : Fin (d + 1) := ⟨i.val + 1, by omega⟩
    rw [Finset.sum_eq_single inext]
    · simp only [companionMat, Matrix.of_apply, hi, ↓reduceIte, inext, one_mul]
      congr 1; omega
    · intro j _ hjne
      have hne : j.val ≠ i.val + 1 := fun h => hjne (Fin.ext h)
      simp [companionMat, hi, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · have hi_eq : i.val = d := by omega
    have hrec : u (n + 1 + i.val) = u (n + (d + 1)) := by congr 1; omega
    rw [hrec, hu n]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [companionMat, hi]

private lemma companion_pow_mulVec_zero {d : ℕ} (c : Fin (d + 1) → ℚ) (u : ℕ → ℚ)
    (hu : IsLinearRecurrence (d + 1) c u) :
    ∀ n : ℕ, ((companionMat c ^ n).mulVec (fun i : Fin (d + 1) => u i.val)) =
      fun i : Fin (d + 1) => u (n + i.val) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, companion_mulVec_state c u hu n]

/-! ### Part 3: Lifting Rational Entries Avoiding `p` to `ℤ_[p]` -/

private lemma padic_norm_rat_le_one_of_not_dvd {p : ℕ} [Fact p.Prime] (q : ℚ) (hq : ¬ p ∣ q.den) :
    ‖(q : ℚ_[p])‖ ≤ 1 := by
  have hq_eq : (q : ℚ_[p]) = (q.num : ℚ_[p]) / (q.den : ℚ_[p]) := Rat.cast_def q
  rw [hq_eq, norm_div]
  have hden_norm : ‖(q.den : ℚ_[p])‖ = 1 := by
    rw [Padic.norm_natCast_eq_one_iff]
    exact (Fact.out : Nat.Prime p).coprime_iff_not_dvd.mpr hq
  rw [hden_norm, div_one]
  exact Padic.norm_int_le_one q.num

private noncomputable def ratLiftPadicInt {p : ℕ} [Fact p.Prime] (q : ℚ) (hq : ¬ p ∣ q.den) :
    ℤ_[p] :=
  ⟨(q : ℚ_[p]), padic_norm_rat_le_one_of_not_dvd q hq⟩

private lemma ratLiftPadicInt_coe {p : ℕ} [Fact p.Prime] (q : ℚ) (hq : ¬ p ∣ q.den) :
    ((ratLiftPadicInt q hq : ℤ_[p]) : ℚ_[p]) = (q : ℚ_[p]) :=
  rfl

private lemma exists_odd_prime_avoiding_den {d : ℕ}
    (M N : Matrix (Fin d) (Fin d) ℚ) (v0 : Fin d → ℚ) :
    ∃ p : ℕ, Nat.Prime p ∧ 2 < p ∧
      (∀ i j, ¬ p ∣ (M i j).den) ∧
      (∀ i j, ¬ p ∣ (N i j).den) ∧
      (∀ i, ¬ p ∣ (v0 i).den) := by
  let D : ℕ :=
    (∏ i : Fin d, ∏ j : Fin d, (M i j).den) *
    (∏ i : Fin d, ∏ j : Fin d, (N i j).den) *
    (∏ i : Fin d, (v0 i).den)
  have hDpos : 0 < D := by
    refine Nat.mul_pos (Nat.mul_pos ?_ ?_) ?_
    · exact Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => (M i j).pos
    · exact Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => (N i j).pos
    · exact Finset.prod_pos fun i _ => (v0 i).pos
  obtain ⟨p, hpge, hp⟩ := Nat.exists_infinite_primes (D + 3)
  have hnot_dvd_of_le : ∀ m : ℕ, 0 < m → m ≤ D → ¬ p ∣ m := by
    intro m hmpos hmle hdvd
    have hple : p ≤ m := Nat.le_of_dvd hmpos hdvd
    omega
  refine ⟨p, hp, by omega, ?_, ?_, ?_⟩
  · intro i j
    apply hnot_dvd_of_le (M i j).den (M i j).pos
    have h1 : (M i j).den ∣ ∏ a : Fin d, ∏ b : Fin d, (M a b).den :=
      dvd_trans (Finset.dvd_prod_of_mem (fun b => (M i b).den) (Finset.mem_univ j))
        (Finset.dvd_prod_of_mem (fun a => ∏ b : Fin d, (M a b).den) (Finset.mem_univ i))
    have h2 : (M i j).den ∣ D := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h1 _) _
    exact Nat.le_of_dvd hDpos h2
  · intro i j
    apply hnot_dvd_of_le (N i j).den (N i j).pos
    have h1 : (N i j).den ∣ ∏ a : Fin d, ∏ b : Fin d, (N a b).den :=
      dvd_trans (Finset.dvd_prod_of_mem (fun b => (N i b).den) (Finset.mem_univ j))
        (Finset.dvd_prod_of_mem (fun a => ∏ b : Fin d, (N a b).den) (Finset.mem_univ i))
    have h2 : (N i j).den ∣ D := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h1 _) _
    exact Nat.le_of_dvd hDpos h2
  · intro i
    apply hnot_dvd_of_le (v0 i).den (v0 i).pos
    have h1 : (v0 i).den ∣ ∏ a : Fin d, (v0 a).den :=
      Finset.dvd_prod_of_mem (fun a => (v0 a).den) (Finset.mem_univ i)
    have h2 : (v0 i).den ∣ D := dvd_mul_of_dvd_right h1 _
    exact Nat.le_of_dvd hDpos h2

/-! ### Part 4: Falling Factorial Polynomials and Mahler Series Interpolation over `ℤ_[p]` -/

private noncomputable def fallingPoly : ℕ → Polynomial ℤ
  | 0 => 1
  | j + 1 => fallingPoly j * (Polynomial.X - Polynomial.C (j : ℤ))

private lemma fallingPoly_natDegree_le (j : ℕ) : (fallingPoly j).natDegree ≤ j := by
  induction j with
  | zero => simp [fallingPoly]
  | succ j ih =>
    rw [fallingPoly]
    have hdeg : (Polynomial.X - Polynomial.C (j : ℤ)).natDegree = 1 :=
      Polynomial.natDegree_X_sub_C (j : ℤ)
    calc
      (fallingPoly j * (Polynomial.X - Polynomial.C (j : ℤ))).natDegree
          ≤ (fallingPoly j).natDegree + (Polynomial.X - Polynomial.C (j : ℤ)).natDegree :=
            Polynomial.natDegree_mul_le
      _ ≤ j + 1 := by omega

private lemma fallingPoly_coeff_eq_zero_of_lt {j m : ℕ} (h : j < m) :
    (fallingPoly j).coeff m = 0 :=
  Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (fallingPoly_natDegree_le j) h)

private lemma fallingPoly_eval_nat (j k : ℕ) :
    (fallingPoly j).eval (k : ℤ) = (Nat.choose k j : ℤ) * (j.factorial : ℤ) := by
  induction j with
  | zero => simp [fallingPoly]
  | succ j ih =>
    rw [fallingPoly, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, ih]
    have hnat : k.choose (j + 1) * (j + 1).factorial = k.choose j * j.factorial * (k - j) := by
      have h1 : k.choose (j + 1) * (j + 1).factorial = k.descFactorial (j + 1) := by
        rw [mul_comm, Nat.descFactorial_eq_factorial_mul_choose]
      have h2 : k.choose j * j.factorial = k.descFactorial j := by
        rw [mul_comm, Nat.descFactorial_eq_factorial_mul_choose]
      rw [h1, h2, Nat.descFactorial_succ, mul_comm]
    by_cases hjk : j ≤ k
    · have hsub : ((k - j : ℕ) : ℤ) = (k : ℤ) - (j : ℤ) := Nat.cast_sub hjk
      have hint : ((k.choose (j + 1) * (j + 1).factorial : ℕ) : ℤ) =
          ((k.choose j * j.factorial * (k - j) : ℕ) : ℤ) := by exact_mod_cast hnat
      push_cast [hsub] at hint
      linarith
    · have hklt : k < j + 1 := by omega
      have hkj : k < j := by omega
      rw [Nat.choose_eq_zero_of_lt hklt, Nat.choose_eq_zero_of_lt hkj]
      simp

private lemma padic_pow_div_factorial_norm_le {p : ℕ} [Fact p.Prime] (hp2 : 2 < p) (j : ℕ) :
    ‖(p : ℚ_[p]) ^ j / (j.factorial : ℚ_[p])‖ ≤ ((p : ℝ) ^ (j / 2))⁻¹ := by
  have hp : Nat.Prime p := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hleg : (p - 1) * padicValNat p j.factorial ≤ j :=
    (padic_legendre_mahler_valuation_bound_impl p hp2 1 (fun _ => j)).1 0
  have h2v : 2 * padicValNat p j.factorial ≤ (p - 1) * padicValNat p j.factorial :=
    Nat.mul_le_mul_right _ (by omega)
  have hv_le : padicValNat p j.factorial + j / 2 ≤ j := by omega
  have hfac_ne : (j.factorial : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  rw [norm_div, norm_pow, Padic.norm_p]
  have hfac_norm : ‖(j.factorial : ℚ_[p])‖ = ((p : ℝ) ^ padicValNat p j.factorial)⁻¹ := by
    rw [Padic.norm_eq_zpow_neg_valuation hfac_ne, Padic.valuation_natCast, zpow_neg, zpow_natCast]
  rw [hfac_norm, inv_pow, div_inv_eq_mul]
  have hpow_le : (p : ℝ) ^ (padicValNat p j.factorial + j / 2) ≤ (p : ℝ) ^ j :=
    pow_le_pow_right₀ (by exact_mod_cast hp.one_lt.le) hv_le
  rw [pow_add] at hpow_le
  rw [inv_mul_eq_div, div_le_iff₀ (pow_pos hp_pos j)]
  calc
    (p : ℝ) ^ padicValNat p j.factorial
        = ((p : ℝ) ^ (j / 2))⁻¹ * ((p : ℝ) ^ padicValNat p j.factorial * (p : ℝ) ^ (j / 2)) := by
          field_simp [ne_of_gt (pow_pos hp_pos (j / 2))]
    _ ≤ ((p : ℝ) ^ (j / 2))⁻¹ * (p : ℝ) ^ j :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)

private noncomputable def mahlerFactor {p : ℕ} [Fact p.Prime] (hp2 : 2 < p) (j : ℕ) : ℤ_[p] :=
  ⟨(p : ℚ_[p]) ^ j / (j.factorial : ℚ_[p]), by
    refine le_trans (padic_pow_div_factorial_norm_le hp2 j) ?_
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast (Fact.out : Nat.Prime p).one_lt.le))⟩

private lemma mahlerFactor_norm_le {p : ℕ} [Fact p.Prime] (hp2 : 2 < p) (j : ℕ) :
    ‖mahlerFactor hp2 j‖ ≤ ((p : ℝ) ^ (j / 2))⁻¹ :=
  padic_pow_div_factorial_norm_le hp2 j

private lemma mahlerFactor_mul_factorial {p : ℕ} [Fact p.Prime] (hp2 : 2 < p) (j : ℕ) :
    mahlerFactor hp2 j * (j.factorial : ℤ_[p]) = (p : ℤ_[p]) ^ j := by
  apply Subtype.ext
  push_cast [mahlerFactor]
  exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j))

private lemma inv_pow_half_tendsto_zero {p : ℕ} [Fact p.Prime] :
    Filter.Tendsto (fun m : ℕ => ((p : ℝ) ^ (m / 2))⁻¹) Filter.atTop (nhds 0) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime p).one_lt
  have h1 : Filter.Tendsto (fun k : ℕ => ((p : ℝ) ^ k)⁻¹) Filter.atTop (nhds 0) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (by linarith)) (inv_lt_one_of_one_lt₀ hp1)
    simpa only [inv_pow] using h
  have hdiv : Filter.Tendsto (fun m : ℕ => m / 2) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    exact ⟨2 * b, fun m hm => by omega⟩
  exact h1.comp hdiv

/-- Core `p`-adic Mahler--Strassmann dichotomy on a single congruence class `r mod L`:
for `M_p ^ L = 1 + p • B` over `ℤ_[p]` (`p > 2`), the sequence `k ↦ ((M_p ^ (r + k * L)).mulVec v₀) 0`
either vanishes for all `k : ℕ` or has finitely many zeros `k : ℕ`. -/
private lemma mahler_residue_dichotomy {p : ℕ} [Fact p.Prime] (hp2 : 2 < p) {d : ℕ}
    (M B : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ_[p]) (v0 : Fin (d + 1) → ℤ_[p])
    (L r : ℕ) (hML : M ^ L = 1 + (p : ℤ_[p]) • B) :
    (∀ k : ℕ, ((M ^ (r + k * L)).mulVec v0) 0 = 0) ∨
    {k : ℕ | ((M ^ (r + k * L)).mulVec v0) 0 = 0}.Finite := by
  let β : ℕ → ℤ_[p] := fun j => ((M ^ r * B ^ j).mulVec v0) 0
  let c : ℕ → ℤ_[p] := fun j => mahlerFactor hp2 j * β j
  let term : ℕ × ℕ → ℤ_[p] := fun jm =>
    c jm.1 * ((fallingPoly jm.1).coeff jm.2 : ℤ_[p])
  have hc_norm : ∀ j : ℕ, ‖c j‖ ≤ ((p : ℝ) ^ (j / 2))⁻¹ := by
    intro j
    calc
      ‖c j‖ ≤ ‖mahlerFactor hp2 j‖ * ‖β j‖ := norm_mul_le _ _
      _ ≤ ‖mahlerFactor hp2 j‖ * 1 := mul_le_mul_of_nonneg_left (PadicInt.norm_le_one _) (norm_nonneg _)
      _ = ‖mahlerFactor hp2 j‖ := mul_one _
      _ ≤ ((p : ℝ) ^ (j / 2))⁻¹ := mahlerFactor_norm_le hp2 j
  have hterm_norm : ∀ j m : ℕ, ‖term (j, m)‖ ≤ ((p : ℝ) ^ (j / 2))⁻¹ := by
    intro j m
    calc
      ‖term (j, m)‖ ≤ ‖c j‖ * ‖((fallingPoly j).coeff m : ℤ_[p])‖ := norm_mul_le _ _
      _ ≤ ‖c j‖ * 1 := mul_le_mul_of_nonneg_left (PadicInt.norm_le_one _) (norm_nonneg _)
      _ = ‖c j‖ := mul_one _
      _ ≤ ((p : ℝ) ^ (j / 2))⁻¹ := hc_norm j
  have hterm_zero_of_lt : ∀ j m : ℕ, j < m → term (j, m) = 0 := by
    intro j m hlt
    simp [term, fallingPoly_coeff_eq_zero_of_lt hlt]
  have hterm_pow_summable : ∀ z : ℤ_[p], Summable (fun jm : ℕ × ℕ => term jm * z ^ jm.2) := by
    intro z
    rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero]
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hlim := (Metric.tendsto_atTop.mp (inv_pow_half_tendsto_zero (p := p))) ε hε
    obtain ⟨J, hJ⟩ := hlim
    rw [Filter.eventually_cofinite]
    have hsub : {jm : ℕ × ℕ | ¬ dist (term jm * z ^ jm.2) 0 < ε} ⊆
        (Finset.range J ×ˢ Finset.range J : Finset (ℕ × ℕ)) := by
      intro ⟨j, m⟩ hmem
      simp only [Set.mem_ofPred_eq, dist_zero_right] at hmem
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range]
      by_contra hnot
      have hge : J ≤ j ∨ j < m := by
        by_cases hj : j < J
        · by_cases hm : m < J
          · exact absurd ⟨hj, hm⟩ hnot
          · exact Or.inr (by omega)
        · exact Or.inl (by omega)
      rcases hge with hj | hlt
      · have hdist := hJ j hj
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
        have hn : ‖term (j, m) * z ^ m‖ ≤ ((p : ℝ) ^ (j / 2))⁻¹ := by
          calc
            ‖term (j, m) * z ^ m‖ ≤ ‖term (j, m)‖ * ‖z ^ m‖ := norm_mul_le _ _
            _ ≤ ‖term (j, m)‖ * 1 := mul_le_mul_of_nonneg_left (PadicInt.norm_le_one _) (norm_nonneg _)
            _ = ‖term (j, m)‖ := mul_one _
            _ ≤ ((p : ℝ) ^ (j / 2))⁻¹ := hterm_norm j m
        exact hmem (lt_of_le_of_lt hn hdist)
      · rw [hterm_zero_of_lt j m hlt, zero_mul, norm_zero] at hmem
        exact hmem hε
    exact (Finset.finite_toSet _).subset hsub
  let a : ℕ → ℤ_[p] := fun m => ∑' j : ℕ, term (j, m)
  have ha_summable : ∀ m : ℕ, Summable (fun j : ℕ => term (j, m)) := by
    intro m
    rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, Nat.cofinite_eq_atTop]
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨J, hJ⟩ := (Metric.tendsto_atTop.mp (inv_pow_half_tendsto_zero (p := p))) ε hε
    refine ⟨J, fun j hj => ?_⟩
    have hdist := hJ j hj
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
    rw [dist_zero_right]
    exact lt_of_le_of_lt (hterm_norm j m) hdist
  have ha_norm : ∀ m : ℕ, ‖a m‖ ≤ ((p : ℝ) ^ (m / 2))⁻¹ := by
    intro m
    have hB : 0 ≤ ((p : ℝ) ^ (m / 2))⁻¹ := by positivity
    have hmem : ∀ s : Finset ℕ, (∑ j ∈ s, term (j, m)) ∈ Metric.closedBall (0 : ℤ_[p]) (((p : ℝ) ^ (m / 2))⁻¹) := by
      intro s
      rw [Metric.mem_closedBall, dist_zero_right]
      induction s using Finset.induction_on with
      | empty => simp [hB]
      | @insert j t hjt ih =>
        rw [Finset.sum_insert hjt]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ih)
        by_cases hjm : j < m
        · rw [hterm_zero_of_lt j m hjm, norm_zero]; exact hB
        · have hle : m / 2 ≤ j / 2 := Nat.div_le_div_right (by omega)
          have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime p).one_lt.le
          have hpow : (p : ℝ) ^ (m / 2) ≤ (p : ℝ) ^ (j / 2) := pow_le_pow_right₀ hp1 hle
          exact le_trans (hterm_norm j m) (inv_anti₀ (by positivity) hpow)
    have hlim : a m ∈ Metric.closedBall (0 : ℤ_[p]) (((p : ℝ) ^ (m / 2))⁻¹) :=
      Metric.isClosed_closedBall.mem_of_tendsto (ha_summable m).hasSum (Filter.Eventually.of_forall hmem)
    rwa [Metric.mem_closedBall, dist_zero_right] at hlim
  have ha_tendsto : Filter.Tendsto a Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M0, hM0⟩ := (Metric.tendsto_atTop.mp (inv_pow_half_tendsto_zero (p := p))) ε hε
    refine ⟨M0, fun m hm => ?_⟩
    have hdist := hM0 m hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
    rw [dist_zero_right]
    exact lt_of_le_of_lt (ha_norm m) hdist
  have hinterp : ∀ k : ℕ, evalRestricted1 a (k : ℤ_[p]) = ((M ^ (r + k * L)).mulVec v0) 0 := by
    intro k
    have hsum_pair := hterm_pow_summable (k : ℤ_[p])
    have hswap : evalRestricted1 a (k : ℤ_[p]) = ∑' j : ℕ, ∑' m : ℕ, term (j, m) * (k : ℤ_[p]) ^ m := by
      unfold evalRestricted1
      have h1 : (fun m : ℕ => a m * (k : ℤ_[p]) ^ m) =
          fun m : ℕ => ∑' j : ℕ, term (j, m) * (k : ℤ_[p]) ^ m := by
        funext m
        dsimp only [a]
        exact ((ha_summable m).tsum_mul_right ((k : ℤ_[p]) ^ m)).symm
      rw [h1]
      exact Summable.tsum_comm' (f := fun j m => term (j, m) * (k : ℤ_[p]) ^ m)
        hsum_pair
        (fun j => by
          apply summable_of_ne_finset_zero (s := Finset.range (j + 1))
          intro m hm
          rw [Finset.mem_range, not_lt] at hm
          rw [hterm_zero_of_lt j m (by omega), zero_mul])
        (fun m => (ha_summable m).mul_right _)
    rw [hswap]
    have hinner : ∀ j : ℕ, (∑' m : ℕ, term (j, m) * (k : ℤ_[p]) ^ m) =
        (Nat.choose k j : ℤ_[p]) * (p : ℤ_[p]) ^ j * β j := by
      intro j
      rw [tsum_eq_sum (s := Finset.range (j + 1)) (fun m hm => by
        rw [Finset.mem_range, not_lt] at hm
        rw [hterm_zero_of_lt j m (by omega), zero_mul])]
      have hpoly : ∑ m ∈ Finset.range (j + 1), term (j, m) * (k : ℤ_[p]) ^ m =
          c j * (((fallingPoly j).eval (k : ℤ) : ℤ) : ℤ_[p]) := by
        dsimp only [term]
        simp_rw [mul_assoc]
        rw [← Finset.mul_sum]
        congr 1
        have hev : (fallingPoly j).eval (k : ℤ) =
            ∑ m ∈ Finset.range (j + 1), (fallingPoly j).coeff m * (k : ℤ) ^ m :=
          Polynomial.eval_eq_sum_range' (lt_of_le_of_lt (fallingPoly_natDegree_le j) (Nat.lt_succ_self j)) (k : ℤ)
        rw [hev, Int.cast_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        push_cast
        rfl
      rw [hpoly, fallingPoly_eval_nat j k]
      push_cast
      dsimp only [c]
      calc
        mahlerFactor hp2 j * β j * ((Nat.choose k j : ℤ_[p]) * (j.factorial : ℤ_[p]))
            = (Nat.choose k j : ℤ_[p]) * (mahlerFactor hp2 j * (j.factorial : ℤ_[p])) * β j := by ring
        _ = (Nat.choose k j : ℤ_[p]) * (p : ℤ_[p]) ^ j * β j := by
              rw [mahlerFactor_mul_factorial hp2 j]
    simp_rw [hinner]
    rw [tsum_eq_sum (s := Finset.range (k + 1)) (fun j hj => by
      rw [Finset.mem_range, not_lt] at hj
      rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul, zero_mul])]
    have hpow : M ^ (r + k * L) = M ^ r * (1 + (p : ℤ_[p]) • B) ^ k := by
      rw [pow_add, mul_comm k L, pow_mul, hML]
    have hcomm : Commute ((p : ℤ_[p]) • B) (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ_[p]) :=
      Commute.one_right _
    have hbinom : (1 + (p : ℤ_[p]) • B) ^ k =
        ∑ j ∈ Finset.range (k + 1), ((Nat.choose k j : ℤ_[p]) * (p : ℤ_[p]) ^ j) • B ^ j := by
      rw [add_comm (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ_[p]), hcomm.add_pow k]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [one_pow, mul_one, smul_pow, ← nsmul_eq_mul', ← Nat.cast_smul_eq_nsmul ℤ_[p], smul_smul]
    rw [hpow, hbinom, Matrix.mul_sum, Matrix.sum_mulVec, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
  by_cases hall : ∀ m : ℕ, a m = 0
  · left
    intro k
    rw [← hinterp k, evalRestricted1]
    simp [hall]
  · right
    push Not at hall
    have hfinZ : {z : ℤ_[p] | evalRestricted1 a z = 0}.Finite :=
      multivariate_strassmann_full_rank_coset_vanishing_impl.1 p a ha_tendsto hall
    have hinj : Function.Injective (fun k : ℕ => (k : ℤ_[p])) := Nat.cast_injective
    have hpre : {k : ℕ | ((M ^ (r + k * L)).mulVec v0) 0 = 0} =
        (fun k : ℕ => (k : ℤ_[p])) ⁻¹' {z : ℤ_[p] | evalRestricted1 a z = 0} := by
      ext k
      simp [hinterp k]
    rw [hpre]
    exact hfinZ.preimage hinj.injOn

/-! ### Part 5: Main Unconditional Skolem--Mahler--Lech Theorems over `ℚ` and `ℤ` -/

/-- Unconditional `p`-adic Skolem--Mahler--Lech Theorem over `ℚ`:
for every order `d : ℕ` and every linear recurrence `u : ℕ → ℚ` of order `d`,
the zero set `{n : ℕ | u n = 0}` is semilinear (a finite union of singletons
and arithmetic progressions). -/
theorem skolem_mahler_lech_rat :
    ∀ (d : ℕ) (c : Fin d → ℚ) (u : ℕ → ℚ),
      IsLinearRecurrence d c u → IsSemilinear (zeroSet u) := by
  intro d
  induction d with
  | zero =>
    intro c u hu
    have hzero : zeroSet u = arithProg 0 1 := by
      ext n
      simp only [zeroSet, arithProg, Set.mem_ofPred_eq]
      have hun : u n = 0 := by simpa using hu n
      exact ⟨fun _ => ⟨n, by omega⟩, fun _ => hun⟩
    rw [hzero]
    exact isSemilinear_arithProg 0 1
  | succ d ih =>
    intro c u hu
    by_cases hc0 : c 0 = 0
    · let c' : Fin d → ℚ := fun j => c j.succ
      let v : ℕ → ℚ := fun n => u (n + 1)
      have hv : IsLinearRecurrence d c' v := by
        intro n
        dsimp only [v, c']
        have hstep := hu n
        rw [Fin.sum_univ_succ, hc0, zero_mul, zero_add] at hstep
        have heq : n + d + 1 = n + (d + 1) := by omega
        rw [heq, hstep]
        refine Finset.sum_congr rfl fun j _ => ?_
        congr 2
      have hsem_v : IsSemilinear (zeroSet v) := ih c' v hv
      have hsem_img : IsSemilinear (Nat.succ '' zeroSet v) := isSemilinear_image_succ hsem_v
      by_cases hu0 : u 0 = 0
      · have hsplit : zeroSet u = ({0} : Set ℕ) ∪ (Nat.succ '' zeroSet v) := by
          ext n
          cases n with
          | zero => simp [zeroSet, hu0]
          | succ m => simp [zeroSet, v]
        rw [hsplit]
        exact isSemilinear_union (isSemilinear_singleton 0) hsem_img
      · have hsplit : zeroSet u = Nat.succ '' zeroSet v := by
          ext n
          cases n with
          | zero => simp [zeroSet, hu0]
          | succ m => simp [zeroSet, v]
        rw [hsplit]
        exact hsem_img
    · let M := companionMat c
      let N := companionInvMat c
      let v0 : Fin (d + 1) → ℚ := fun i => u i.val
      have hNM : N * M = 1 := companionInv_mul_companion c hc0
      have hMN : M * N = 1 := mul_eq_one_comm.mp hNM
      obtain ⟨p, hp_prime, hp2, hMden, hNden, hv0den⟩ := exists_odd_prime_avoiding_den M N v0
      have : Fact p.Prime := ⟨hp_prime⟩
      let Mp : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ_[p] :=
        Matrix.of fun i j => ratLiftPadicInt (M i j) (hMden i j)
      let Np : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ_[p] :=
        Matrix.of fun i j => ratLiftPadicInt (N i j) (hNden i j)
      let v0p : Fin (d + 1) → ℤ_[p] := fun i => ratLiftPadicInt (v0 i) (hv0den i)
      let coeHom : ℤ_[p] →+* ℚ_[p] := PadicInt.Coe.ringHom
      have hMp_map : Mp.map coeHom = M.map (Rat.castHom ℚ_[p]) := by
        ext i j; exact ratLiftPadicInt_coe (M i j) (hMden i j)
      have hNp_map : Np.map coeHom = N.map (Rat.castHom ℚ_[p]) := by
        ext i j; exact ratLiftPadicInt_coe (N i j) (hNden i j)
      have hMpNp : Mp * Np = 1 := by
        ext i j
        change ((Mp * Np).map coeHom) i j = ((1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ_[p]).map coeHom) i j
        rw [Matrix.map_mul, hMp_map, hNp_map, ← Matrix.map_mul, hMN,
          Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_one _ (map_zero _) (map_one _)]
      have hNpMp : Np * Mp = 1 := by
        ext i j
        change ((Np * Mp).map coeHom) i j = ((1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ_[p]).map coeHom) i j
        rw [Matrix.map_mul, hNp_map, hMp_map, ← Matrix.map_mul, hNM,
          Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_one _ (map_zero _) (map_one _)]
      -- Lift the recurrence equality `((Mp ^ n).mulVec v0p) 0 = (u n : ℚ_[p])`
      have hlift_val : ∀ n : ℕ, ((((Mp ^ n).mulVec v0p) 0 : ℤ_[p]) : ℚ_[p]) = (u n : ℚ_[p]) := by
        intro n
        have hpow_map : (Mp ^ n).map coeHom = (M ^ n).map (Rat.castHom ℚ_[p]) := by
          rw [Matrix.map_pow, hMp_map, Matrix.map_pow]
        have hvec : (((Mp ^ n).mulVec v0p) 0 : ℚ_[p]) =
            (((M ^ n).mulVec v0) 0 : ℚ_[p]) := by
          change coeHom (((Mp ^ n).mulVec v0p) 0) = (Rat.castHom ℚ_[p]) (((M ^ n).mulVec v0) 0)
          simp only [Matrix.mulVec, dotProduct, map_sum, map_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          have h1 : coeHom ((Mp ^ n) 0 j) = (Rat.castHom ℚ_[p]) ((M ^ n) 0 j) := by
            have := congr_fun (congr_fun hpow_map 0) j
            simpa using this
          have h2 : coeHom (v0p j) = (Rat.castHom ℚ_[p]) (v0 j) :=
            ratLiftPadicInt_coe (v0 j) (hv0den j)
          rw [h1, h2]
        rw [hvec, companion_pow_mulVec_zero c u hu n]
        simp
      have hzero_iff : ∀ n : ℕ, u n = 0 ↔ ((Mp ^ n).mulVec v0p) 0 = 0 := by
        intro n
        constructor
        · intro h0
          apply Subtype.ext
          rw [hlift_val n, h0, Rat.cast_zero, PadicInt.coe_zero]
        · intro h0
          have hq : (u n : ℚ_[p]) = 0 := by
            rw [← hlift_val n, h0, PadicInt.coe_zero]
          exact Rat.cast_eq_zero.mp hq
      -- Reduce mod `p` to obtain `L ≥ 1` and `Mp ^ L = 1 + p • B`
      let Mbar : Matrix (Fin (d + 1)) (Fin (d + 1)) (ZMod p) := Mp.map PadicInt.toZMod
      let Nbar : Matrix (Fin (d + 1)) (Fin (d + 1)) (ZMod p) := Np.map PadicInt.toZMod
      have hMNbar : Mbar * Nbar = 1 := by
        dsimp only [Mbar, Nbar]
        rw [← Matrix.map_mul, hMpNp, Matrix.map_one _ (map_zero _) (map_one _)]
      have hNMbar : Nbar * Mbar = 1 := by
        dsimp only [Mbar, Nbar]
        rw [← Matrix.map_mul, hNpMp, Matrix.map_one _ (map_zero _) (map_one _)]
      let U : (Matrix (Fin (d + 1)) (Fin (d + 1)) (ZMod p))ˣ := ⟨Mbar, Nbar, hMNbar, hNMbar⟩
      let L : ℕ := orderOf U
      have hLpos : 0 < L := orderOf_pos U
      have hMLbar : Mbar ^ L = 1 := by
        have hU : U ^ L = 1 := pow_orderOf_eq_one U
        exact congrArg Units.val hU
      have hdiv_p : ∀ i j : Fin (d + 1), ∃ b : ℤ_[p], (Mp ^ L - 1) i j = (p : ℤ_[p]) * b := by
        intro i j
        have hmod0 : PadicInt.toZMod ((Mp ^ L - 1) i j) = 0 := by
          have hmap : (Mp ^ L - 1).map PadicInt.toZMod = 0 := by
            rw [Matrix.map_sub _ (map_sub _), Matrix.map_pow,
              Matrix.map_one _ (map_zero _) (map_one _)]
            change Mbar ^ L - 1 = 0
            rw [hMLbar, sub_self]
          exact congr_fun (congr_fun hmap i) j
        have hmem : (Mp ^ L - 1) i j ∈ RingHom.ker (PadicInt.toZMod (p := p)) := hmod0
        rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hmem
        exact hmem
      choose B hB using hdiv_p
      let Bmat : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ_[p] := Matrix.of B
      have hML : Mp ^ L = 1 + (p : ℤ_[p]) • Bmat := by
        refine Matrix.ext fun i j => ?_
        have hsub : (Mp ^ L) i j - (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ_[p]) i j =
            (p : ℤ_[p]) * Bmat i j := hB i j
        rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
          add_comm ((1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ_[p]) i j)]
        exact sub_eq_iff_eq_add.mp hsub
      -- Partition `zeroSet u` by residue `r : Fin L`
      let slice : Fin L → Set ℕ := fun r =>
        {n : ℕ | ∃ k : ℕ, n = r.val + k * L ∧ u (r.val + k * L) = 0}
      have hpart : zeroSet u = ⋃ r : Fin L, slice r := by
        ext n
        simp only [zeroSet, slice, Set.mem_ofPred_eq, Set.mem_iUnion]
        constructor
        · intro hn
          have hdiv_eq : n % L + n / L * L = n := by
            have := Nat.mod_add_div n L
            rw [Nat.mul_comm] at this
            exact this
          refine ⟨⟨n % L, Nat.mod_lt n hLpos⟩, n / L, hdiv_eq.symm, ?_⟩
          dsimp
          rwa [hdiv_eq]
        · rintro ⟨r, k, rfl, h0⟩
          exact h0
      rw [hpart]
      refine isSemilinear_biUnion_fin slice fun r => ?_
      rcases mahler_residue_dichotomy hp2 Mp Bmat v0p L r.val hML with hall | hfin
      · have hslice_eq : slice r = arithProg r.val L := by
          ext n
          simp only [slice, arithProg, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨k, rfl, _⟩; exact ⟨k, by ring⟩
          · rintro ⟨k, rfl⟩
            refine ⟨k, by ring, ?_⟩
            rw [hzero_iff]
            exact hall k
        rw [hslice_eq]
        exact isSemilinear_arithProg r.val L
      · have hfin_slice : (slice r).Finite := by
          have hsub : slice r ⊆ (fun k : ℕ => r.val + k * L) ''
              {k : ℕ | ((Mp ^ (r.val + k * L)).mulVec v0p) 0 = 0} := by
            rintro n ⟨k, rfl, h0⟩
            exact ⟨k, (hzero_iff _).mp h0, rfl⟩
          exact (hfin.image _).subset hsub
        exact isSemilinear_of_finite hfin_slice

/-- Unconditional `p`-adic Skolem--Mahler--Lech Theorem over `ℤ`:
for every order `d : ℕ` and every linear recurrence `u : ℕ → ℤ` of order `d`,
the zero set `{n : ℕ | u n = 0}` is semilinear. -/
theorem skolem_mahler_lech_int :
    ∀ (d : ℕ) (c : Fin d → ℤ) (u : ℕ → ℤ),
      IsLinearRecurrence d c u → IsSemilinear (zeroSet u) := by
  intro d c u hu
  let cQ : Fin d → ℚ := fun i => (c i : ℚ)
  let uQ : ℕ → ℚ := fun n => (u n : ℚ)
  have huQ : IsLinearRecurrence d cQ uQ := by
    intro n
    dsimp only [cQ, uQ]
    exact_mod_cast hu n
  have hzero : zeroSet u = zeroSet uQ := by
    ext n
    simp [zeroSet, uQ]
  rw [hzero]
  exact skolem_mahler_lech_rat d cQ uQ huQ

end SkolemSemiabelian
