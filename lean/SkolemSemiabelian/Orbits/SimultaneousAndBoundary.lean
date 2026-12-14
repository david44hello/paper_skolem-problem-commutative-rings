/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import SkolemSemiabelian.Defs.Core

import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt

/-!
# Simultaneous Orbit Intersections and the Two-Variable Scalar Height Boundary

Unconditional pure-Mathlib proofs of the dynamical and Diophantine engines for
simultaneous orbit intersections and the two-variable polynomial-exponential boundary:
1. `polynomial_target_affine_recursion_dichotomy_and_ray_noncoverability`:
   degree forcing `deg R = 1`, rational affine recursion dichotomy (`a ≠ -1`,
   `a.den ≠ 1` finite integer cutoff, `a ∈ ℤ, |a| ≥ 2` integral subprogression recursion),
   affine reindexing invariance, strictly proper rational integrality cutoff, and
   non-coverability of exponential families by finitely many affine rays.
2. `thm_3c_norm_one_unit_counterexample_and_two_sided_bound`:
   norm-one unit `u = (3 + √5)/2` counterexample `u^n + u^{-n} - m · 1^m = 0` disproving
   the unrestricted scalar height clause, and the corrected two-sided non-torsion bound
   `max(n, m) ≤ 2 B + 4 A log(2 + 4 A)`.
-/

@[expose] public section

namespace SkolemSemiabelian

universe u

open scoped BigOperators Matrix

/-! ### Private Helpers for Declaration 12 -/

private lemma affine_rec_closed_form (a b w0 : ℚ) (ha1 : a ≠ 1) :
    ∀ k : ℕ, (Nat.rec w0 (fun _ prev => a * prev + b) k : ℚ) =
      b / (1 - a) + (w0 - b / (1 - a)) * a ^ k := by
  intro k
  have h1a : 1 - a ≠ 0 := sub_ne_zero.mpr (Ne.symm ha1)
  induction k with
  | zero =>
    change w0 = b / (1 - a) + (w0 - b / (1 - a)) * a ^ 0
    ring
  | succ k ih =>
    change a * (Nat.rec w0 (fun _ prev => a * prev + b) k : ℚ) + b =
      b / (1 - a) + (w0 - b / (1 - a)) * a ^ (k + 1)
    rw [ih]
    have hac : a * (b / (1 - a)) + b = b / (1 - a) := by
      field_simp [h1a]
      ring
    calc a * (b / (1 - a) + (w0 - b / (1 - a)) * a ^ k) + b
        = (a * (b / (1 - a)) + b) + (w0 - b / (1 - a)) * a ^ (k + 1) := by rw [pow_succ]; ring
      _ = b / (1 - a) + (w0 - b / (1 - a)) * a ^ (k + 1) := by rw [hac]

private lemma rat_poly_eval_abs_le (f : Polynomial ℚ) (k : ℕ) (hk : f.natDegree ≤ k) :
    ∃ C : ℚ, 0 ≤ C ∧ ∀ m : ℕ, 1 ≤ m → |f.eval (m : ℚ)| ≤ C * (m : ℚ) ^ k := by
  refine ⟨∑ i ∈ Finset.range (k + 1), |f.coeff i|,
    Finset.sum_nonneg (fun _ _ => abs_nonneg _), ?_⟩
  intro m hm
  have hm1 : (1 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
  have hm0 : (0 : ℚ) ≤ (m : ℚ) := by linarith
  rw [Polynomial.eval_eq_sum_range' (n := k + 1) (by omega), Finset.sum_mul]
  calc |∑ i ∈ Finset.range (k + 1), f.coeff i * (m : ℚ) ^ i|
      ≤ ∑ i ∈ Finset.range (k + 1), |f.coeff i * (m : ℚ) ^ i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range (k + 1), |f.coeff i| * (m : ℚ) ^ k := by
        apply Finset.sum_le_sum
        intro i hi
        have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [abs_mul, abs_pow, abs_of_nonneg hm0]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hm1 hik) (abs_nonneg _)

private lemma nat_sq_lt_two_pow : ∀ n : ℕ, 5 ≤ n → n * n < 2 ^ n := by
  intro n hn
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk : 5 ≤ k
    · have hih := ih hk
      have hstep : (k + 1) * (k + 1) ≤ 2 * (k * k) := by nlinarith
      calc (k + 1) * (k + 1) ≤ 2 * (k * k) := hstep
        _ < 2 * 2 ^ k := Nat.mul_lt_mul_of_pos_left hih (by omega)
        _ = 2 ^ (k + 1) := by rw [pow_succ, mul_comm]
    · have hk4 : k = 4 := by omega
      subst hk4
      decide

private lemma integralAffineRec_telescope (rec : IntegralAffineRec) :
    ∀ k : ℕ, ((rec.A : ℤ) - 1) * (rec.eval k - (rec.m0 : ℤ)) =
      (((rec.A : ℤ) - 1) * (rec.m0 : ℤ) + rec.B) * ((rec.A : ℤ) ^ k - 1) := by
  intro k
  induction k with
  | zero =>
    rw [rec.h0, pow_zero]
    ring
  | succ k ih =>
    rw [rec.hstep k, pow_succ]
    calc ((rec.A : ℤ) - 1) * ((rec.A : ℤ) * rec.eval k + rec.B - (rec.m0 : ℤ))
        = (rec.A : ℤ) * (((rec.A : ℤ) - 1) * (rec.eval k - (rec.m0 : ℤ))) +
          ((rec.A : ℤ) - 1) * (((rec.A : ℤ) - 1) * (rec.m0 : ℤ) + rec.B) := by ring
      _ = (rec.A : ℤ) * ((((rec.A : ℤ) - 1) * (rec.m0 : ℤ) + rec.B) * ((rec.A : ℤ) ^ k - 1)) +
          ((rec.A : ℤ) - 1) * (((rec.A : ℤ) - 1) * (rec.m0 : ℤ) + rec.B) := by rw [ih]
      _ = (((rec.A : ℤ) - 1) * (rec.m0 : ℤ) + rec.B) * ((rec.A : ℤ) ^ k * (rec.A : ℤ) - 1) := by
          ring

private lemma integralAffineRec_growth (rec : IntegralAffineRec)
    (hgen : (rec.A : ℤ) * (rec.m0 : ℤ) + rec.B ≠ (rec.m0 : ℤ)) :
    (∀ k : ℕ, rec.evalNat k < rec.evalNat (k + 1)) ∧
    (∀ k : ℕ, rec.A ^ k ≤ (rec.A - 1) * rec.evalNat k + 1) := by
  set d0 : ℤ := ((rec.A : ℤ) - 1) * (rec.m0 : ℤ) + rec.B
  have hd0_ne : d0 ≠ 0 := by
    intro h0
    apply hgen
    dsimp only [d0] at h0
    linarith
  have hAm1_pos : (0 : ℤ) < (rec.A : ℤ) - 1 := by
    have := rec.hA
    omega
  have hd0_pos : (1 : ℤ) ≤ d0 := by
    by_contra hlt
    have hd0_le : d0 ≤ -1 := by omega
    let k : ℕ := (rec.A - 1) * rec.m0 + 2
    have hpow_gt : (k : ℕ) < rec.A ^ k :=
      lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left rec.hA k)
    have hpow_z : ((rec.A : ℤ) - 1) * (rec.m0 : ℤ) + 1 < (rec.A : ℤ) ^ k := by
      have h1 : ((k : ℕ) : ℤ) < ((rec.A ^ k : ℕ) : ℤ) := by exact_mod_cast hpow_gt
      have hk_z : ((k : ℕ) : ℤ) = ((rec.A : ℤ) - 1) * (rec.m0 : ℤ) + 2 := by
        dsimp only [k]
        have hA1 : 1 ≤ rec.A := by have := rec.hA; omega
        push_cast [Nat.cast_sub hA1]
        ring
      push_cast at h1
      linarith
    have htel := integralAffineRec_telescope rec k
    have hAk_ge1 : (1 : ℤ) ≤ (rec.A : ℤ) ^ k := by
      have : 1 ≤ rec.A ^ k := Nat.one_le_pow k rec.A (by have := rec.hA; omega)
      exact_mod_cast this
    have hneg_rhs : d0 * ((rec.A : ℤ) ^ k - 1) ≤ -((rec.A : ℤ) ^ k - 1) := by
      have : 0 ≤ (rec.A : ℤ) ^ k - 1 := by linarith
      nlinarith
    have heval_nonneg : 0 ≤ rec.eval k := rec.hnonneg k
    have hprod_nonneg : 0 ≤ ((rec.A : ℤ) - 1) * rec.eval k := mul_nonneg (le_of_lt hAm1_pos) heval_nonneg
    nlinarith
  have hcast_eval : ∀ k : ℕ, (rec.evalNat k : ℤ) = rec.eval k := fun k =>
    Int.toNat_of_nonneg (rec.hnonneg k)
  refine ⟨?_, ?_⟩
  · intro k
    have h1 := integralAffineRec_telescope rec k
    have h2 := integralAffineRec_telescope rec (k + 1)
    have hdiff : ((rec.A : ℤ) - 1) * (rec.eval (k + 1) - rec.eval k) =
        ((rec.A : ℤ) - 1) * (d0 * (rec.A : ℤ) ^ k) := by
      rw [pow_succ] at h2
      linarith
    have hstep_diff : rec.eval (k + 1) - rec.eval k = d0 * (rec.A : ℤ) ^ k :=
      mul_left_cancel₀ (ne_of_gt hAm1_pos) hdiff
    have hAk_pos : (1 : ℤ) ≤ (rec.A : ℤ) ^ k := by
      have : 1 ≤ rec.A ^ k := Nat.one_le_pow k rec.A (by have := rec.hA; omega)
      exact_mod_cast this
    have hlt_z : rec.eval k < rec.eval (k + 1) := by nlinarith
    rw [← hcast_eval k, ← hcast_eval (k + 1)] at hlt_z
    exact_mod_cast hlt_z
  · intro k
    have htel := integralAffineRec_telescope rec k
    have hAk_ge1 : (1 : ℤ) ≤ (rec.A : ℤ) ^ k := by
      have : 1 ≤ rec.A ^ k := Nat.one_le_pow k rec.A (by have := rec.hA; omega)
      exact_mod_cast this
    have h1 : (rec.A : ℤ) ^ k - 1 ≤ d0 * ((rec.A : ℤ) ^ k - 1) := by nlinarith
    have hm0_nonneg : (0 : ℤ) ≤ (rec.m0 : ℤ) := Nat.cast_nonneg _
    have h2 : ((rec.A : ℤ) - 1) * (rec.eval k - (rec.m0 : ℤ)) ≤
        ((rec.A : ℤ) - 1) * rec.eval k := by nlinarith
    have hbound_z : (rec.A : ℤ) ^ k ≤ ((rec.A : ℤ) - 1) * (rec.evalNat k : ℤ) + 1 := by
      rw [hcast_eval k]; linarith
    have hA1 : 1 ≤ rec.A := by have := rec.hA; omega
    have hbound_nat : ((rec.A ^ k : ℕ) : ℤ) ≤ (((rec.A - 1) * rec.evalNat k + 1 : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub hA1]
      exact hbound_z
    exact_mod_cast hbound_nat

private lemma list_ray_bounds {s : ℕ} (iRef iExp : Fin s) (L : List (AffineRay s)) :
    ∃ (Bref Bexp Sexp : ℕ),
      ∀ R ∈ L, R.base iRef ≤ Bref ∧ R.base iExp ≤ Bexp ∧ R.step iExp ≤ Sexp := by
  induction L with
  | nil => exact ⟨0, 0, 0, by simp⟩
  | cons R tl ih =>
    rcases ih with ⟨Bref, Bexp, Sexp, htl⟩
    refine ⟨max (R.base iRef) Bref, max (R.base iExp) Bexp, max (R.step iExp) Sexp, ?_⟩
    intro R' hR'
    rcases List.mem_cons.mp hR' with rfl | hmem
    · exact ⟨le_max_left _ _, le_max_left _ _, le_max_left _ _⟩
    · rcases htl R' hmem with ⟨h1, h2, h3⟩
      exact ⟨le_trans h1 (le_max_right _ _), le_trans h2 (le_max_right _ _),
        le_trans h3 (le_max_right _ _)⟩

/-! ### Declaration 12: Polynomial-Target Affine Recursion & Ray Non-Coverability -/

/-- Sections 8.1--8.5 (Polynomial-target affine recursion dichotomy, rational-function
integrality cutoff, reindexing invariance, and exponential family non-coverability by
finitely many singletons and affine rays). -/
theorem polynomial_target_affine_recursion_dichotomy_and_ray_noncoverability :
    (∀ {F : Type u} [Field F] (N : ℕ) (P : Fin N → Polynomial F)
        (L : Matrix (Fin N) (Fin N) F) (R : Polynomial F),
      1 ≤ R.natDegree →
      (∃ j : Fin N, 1 ≤ (P j).natDegree) →
      (∀ j : Fin N, (P j).comp R = ∑ i : Fin N, L j i • P i) →
      R.natDegree = 1) ∧
    (∀ (a b w0 : ℚ), a ≠ 0 →
      let w : ℕ → ℚ := Nat.rec w0 (fun _ prev => a * prev + b)
      Function.Injective w →
      a ≠ -1 ∧
      (a.den ≠ 1 → ∃ K1 : ℕ, ∀ k : ℕ, K1 < k → ¬ ∃ z : ℤ, w k = (z : ℚ)) ∧
      (a.den = 1 → 2 ≤ a.num.natAbs →
        ∀ (k0 δ : ℕ), 1 ≤ δ → (a.num < 0 → Even δ) →
          (a ^ δ).den = 1 ∧ 2 ≤ (a ^ δ).num ∧
          ∀ j : ℕ,
            w (k0 + δ * (j + 1)) =
              (a ^ δ) * w (k0 + δ * j) + (w (k0 + δ) - (a ^ δ) * w k0))) ∧
    (∀ (rec : IntegralAffineRec) (r2 M2 : ℕ),
      let n : ℕ → ℤ := fun k => (r2 : ℤ) + (M2 : ℤ) * rec.eval k
      (∀ k : ℕ, n (k + 1) = (rec.A : ℤ) * n k + ((M2 : ℤ) * rec.B + (r2 : ℤ) * (1 - (rec.A : ℤ)))) ∧
      (∀ k : ℕ, 0 ≤ n k)) ∧
    (∀ (P Q D : Polynomial ℚ) (q : ℕ),
      D ≠ 0 → Q.natDegree < D.natDegree → 1 ≤ q →
      (∀ m : ℤ, ∃ z : ℤ, P.eval (m : ℚ) = (z : ℚ) / (q : ℚ)) →
      ∃ M0 : ℕ, ∀ m : ℕ, M0 ≤ m →
        D.eval (m : ℚ) ≠ 0 ∧
        ((∃ z : ℤ, P.eval (m : ℚ) + Q.eval (m : ℚ) / D.eval (m : ℚ) = (z : ℚ)) →
          Q.eval (m : ℚ) = 0)) ∧
    (∀ (s : ℕ) (iRef iExp : Fin s) (aRef hRef : ℕ) (rec : IntegralAffineRec)
        (S : Set (Fin s → ℕ)),
      1 ≤ hRef →
      (rec.A : ℤ) * (rec.m0 : ℤ) + rec.B ≠ (rec.m0 : ℤ) →
      (∀ k : ℕ, rec.evalNat k < rec.evalNat (k + 1)) ∧
      (∀ k : ℕ, rec.A ^ k ≤ (rec.A - 1) * rec.evalNat k + 1) ∧
      ((∀ k : ℕ, ∃ t ∈ S, t iRef = aRef + hRef * k ∧ t iExp = rec.evalNat k) →
        ∀ L : List (AffineRay s), ¬ (S ⊆ ⋃ R ∈ L, R.toSet))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: Degree forcing `deg R = 1`
    intro F _ N P L R hRdeg ⟨jPos, hjPos⟩ hcomp
    have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨jPos, Finset.mem_univ jPos⟩
    obtain ⟨j0, _, hj0_max⟩ := Finset.exists_max_image Finset.univ (fun i => (P i).natDegree) hne
    have hMpos : 1 ≤ (P j0).natDegree := le_trans hjPos (hj0_max jPos (Finset.mem_univ _))
    have hdeg_lhs : ((P j0).comp R).natDegree = (P j0).natDegree * R.natDegree :=
      Polynomial.natDegree_comp
    have hdeg_rhs : (∑ i : Fin N, L j0 i • P i).natDegree ≤ (P j0).natDegree := by
      refine le_trans (Polynomial.natDegree_sum_le Finset.univ (fun i => L j0 i • P i)) ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le _, ?_⟩
      intro i hi
      exact le_trans (Polynomial.natDegree_smul_le (L j0 i) (P i)) (hj0_max i hi)
    rw [hcomp j0] at hdeg_lhs
    have hmul : (P j0).natDegree * R.natDegree ≤ (P j0).natDegree := by
      rw [← hdeg_lhs]; exact hdeg_rhs
    nlinarith
  · -- Part 2: Rational affine recursion dichotomy
    intro a b w0 _ha0 w hwinj
    refine ⟨?_, ?_, ?_⟩
    · -- `a ≠ -1`
      intro ham1
      have hw2 : w 2 = w 0 := by
        change a * (a * w0 + b) + b = w0
        rw [ham1]; ring
      have h20 : (2 : ℕ) = 0 := hwinj hw2
      omega
    · -- `a.den ≠ 1 →` finite integer cutoff
      intro haden
      have ha1 : a ≠ 1 := by
        intro h1; subst h1; exact haden rfl
      have hclosed := affine_rec_closed_form a b w0 ha1
      set c : ℚ := b / (1 - a)
      set d : ℚ := w0 - c
      have hdne : d ≠ 0 := by
        intro hd0
        have hw10 : w 1 = w 0 := by
          dsimp only [w]
          rw [hclosed 1, hclosed 0, hd0]; ring
        have h10 : (1 : ℕ) = 0 := hwinj hw10
        omega
      let q : ℕ := c.den * d.den
      let cN : ℤ := c.num * (d.den : ℤ)
      let dN : ℤ := d.num * (c.den : ℤ)
      have hq_ne : (q : ℚ) ≠ 0 := by
        have hc : c.den ≠ 0 := c.den_nz
        have hd : d.den ≠ 0 := d.den_nz
        exact_mod_cast Nat.mul_ne_zero hc hd
      have hdN_ne : dN ≠ 0 := by
        have hdnum : d.num ≠ 0 := Rat.num_ne_zero.mpr hdne
        have hcden : (c.den : ℤ) ≠ 0 := by exact_mod_cast c.den_nz
        exact mul_ne_zero hdnum hcden
      have hdN_pos : 0 < dN.natAbs := Int.natAbs_pos.mpr hdN_ne
      refine ⟨dN.natAbs, ?_⟩
      rintro k hk ⟨z, hwk⟩
      have hwk_eq : c + d * a ^ k = (z : ℚ) := by
        have h := hclosed k
        change w k = c + d * a ^ k at h
        rw [← h]; exact hwk
      have hc_eq : c = (cN : ℚ) / (q : ℚ) := by
        have hc0 : c = (c.num : ℚ) / (c.den : ℚ) := (Rat.num_div_den c).symm
        have hcd : (c.den : ℚ) ≠ 0 := by exact_mod_cast c.den_nz
        have hdd : (d.den : ℚ) ≠ 0 := by exact_mod_cast d.den_nz
        rw [hc0]; dsimp only [cN, q]; push_cast; field_simp [hcd, hdd]
      have hd_eq : d = (dN : ℚ) / (q : ℚ) := by
        have hd0 : d = (d.num : ℚ) / (d.den : ℚ) := (Rat.num_div_den d).symm
        have hcd : (c.den : ℚ) ≠ 0 := by exact_mod_cast c.den_nz
        have hdd : (d.den : ℚ) ≠ 0 := by exact_mod_cast d.den_nz
        rw [hd0]; dsimp only [dN, q]; push_cast; field_simp [hcd, hdd]
      have ha_eq : a = (a.num : ℚ) / (a.den : ℚ) := (Rat.num_div_den a).symm
      have haden_ne : (a.den : ℚ) ≠ 0 := by exact_mod_cast a.den_nz
      have ha_pow : a ^ k = (a.num : ℚ) ^ k / (a.den : ℚ) ^ k := by
        conv_lhs => rw [ha_eq]
        rw [div_pow]
      have hrat_eq : ((cN * (a.den : ℤ) ^ k + dN * a.num ^ k : ℤ) : ℚ) =
          (((z * (q : ℤ) : ℤ) * (a.den : ℤ) ^ k : ℤ) : ℚ) := by
        have hmul : (c + d * a ^ k) * ((q : ℚ) * (a.den : ℚ) ^ k) =
            (z : ℚ) * ((q : ℚ) * (a.den : ℚ) ^ k) := by
          rw [hwk_eq]
        rw [hc_eq, hd_eq, ha_pow] at hmul
        have hpow_ne : (a.den : ℚ) ^ k ≠ 0 := pow_ne_zero k haden_ne
        push_cast
        have h1 : ((cN : ℚ) / (q : ℚ) + (dN : ℚ) / (q : ℚ) * ((a.num : ℚ) ^ k / (a.den : ℚ) ^ k)) *
            ((q : ℚ) * (a.den : ℚ) ^ k) =
            (cN : ℚ) * (a.den : ℚ) ^ k + (dN : ℚ) * (a.num : ℚ) ^ k := by
          field_simp [hq_ne, hpow_ne]
        linarith
      have hint_eq : cN * (a.den : ℤ) ^ k + dN * a.num ^ k = z * (q : ℤ) * (a.den : ℤ) ^ k := by
        exact_mod_cast hrat_eq
      have hdN_eq : dN * a.num ^ k = (z * (q : ℤ) - cN) * (a.den : ℤ) ^ k := by linarith
      have habs_eq : dN.natAbs * a.num.natAbs ^ k = (z * (q : ℤ) - cN).natAbs * a.den ^ k := by
        have h := congrArg Int.natAbs hdN_eq
        simpa [Int.natAbs_mul, Int.natAbs_pow] using h
      have hdvd_mul : a.den ^ k ∣ dN.natAbs * a.num.natAbs ^ k :=
        ⟨(z * (q : ℤ) - cN).natAbs, by rw [habs_eq, mul_comm]⟩
      have hcop : Nat.Coprime (a.den ^ k) (a.num.natAbs ^ k) :=
        (a.reduced.symm.pow_left k).pow_right k
      have hdvd : a.den ^ k ∣ dN.natAbs := hcop.dvd_of_dvd_mul_right hdvd_mul
      have hle : a.den ^ k ≤ dN.natAbs := Nat.le_of_dvd hdN_pos hdvd
      have haden2 : 2 ≤ a.den := by
        have := a.den_pos
        omega
      have h2pow : 2 ^ k ≤ a.den ^ k := Nat.pow_le_pow_left haden2 k
      have hklt2 : k < 2 ^ k := Nat.lt_two_pow_self
      omega
    · -- `a.den = 1`, `2 ≤ |a.num|`
      intro haden1 hanum2 k0 δ hδ heven
      have ha_cast : a = (a.num : ℚ) := by
        have h := (Rat.num_div_den a).symm
        rw [haden1] at h
        simpa using h
      have hapow_cast : a ^ δ = ((a.num ^ δ : ℤ) : ℚ) := by
        rw [ha_cast]; push_cast; rfl
      have hden_pow : (a ^ δ).den = 1 := by
        rw [hapow_cast]; exact Rat.den_intCast _
      have hnum_pow : (a ^ δ).num = a.num ^ δ := by
        rw [hapow_cast]; exact Rat.num_intCast _
      have h2le : (2 : ℤ) ≤ (a ^ δ).num := by
        rw [hnum_pow]
        by_cases hneg : a.num < 0
        · rcases heven hneg with ⟨r, hr⟩
          have hr1 : 1 ≤ r := by omega
          have hpos_abs : (2 : ℤ) ≤ -a.num := by omega
          have hsq : (4 : ℤ) ≤ a.num ^ 2 := by nlinarith
          have hpow : a.num ^ δ = (a.num ^ 2) ^ r := by
            rw [hr, ← two_mul, pow_mul]
          rw [hpow]
          have hpow_ge : (4 : ℤ) ^ r ≤ (a.num ^ 2) ^ r := by
            exact pow_le_pow_left₀ (by omega) hsq r
          have h4ge : (4 : ℤ) ≤ (4 : ℤ) ^ r := by
            calc (4 : ℤ) = (4 : ℤ) ^ 1 := (pow_one 4).symm
              _ ≤ (4 : ℤ) ^ r := pow_le_pow_right₀ (by omega) hr1
          omega
        · have hpos2 : (2 : ℤ) ≤ a.num := by omega
          calc (2 : ℤ) = (2 : ℤ) ^ 1 := (pow_one 2).symm
            _ ≤ (2 : ℤ) ^ δ := pow_le_pow_right₀ (by omega) hδ
            _ ≤ a.num ^ δ := pow_le_pow_left₀ (by omega) hpos2 δ
      refine ⟨hden_pow, h2le, ?_⟩
      have ha1 : a ≠ 1 := by
        intro h1; subst h1; simp at hanum2
      have hclosed := affine_rec_closed_form a b w0 ha1
      intro j
      dsimp only [w]
      rw [hclosed (k0 + δ * (j + 1)), hclosed (k0 + δ * j), hclosed (k0 + δ), hclosed k0]
      have h1 : a ^ (k0 + δ * (j + 1)) = a ^ δ * a ^ (k0 + δ * j) := by
        rw [← pow_add]; congr 1; ring
      have h2 : a ^ (k0 + δ) = a ^ δ * a ^ k0 := by
        rw [← pow_add]; congr 1; ring
      rw [h1, h2]
      ring
  · -- Part 3: Affine reindexing invariance
    intro rec r2 M2
    dsimp only
    refine ⟨?_, ?_⟩
    · intro k
      rw [rec.hstep k]
      ring
    · intro k
      have h1 : 0 ≤ rec.eval k := rec.hnonneg k
      positivity
  · -- Part 4: Strictly proper rational integrality cutoff
    intro P Q D q hDne hQlt hq hP
    set d : ℕ := D.natDegree
    have hd_pos : 1 ≤ d := by omega
    obtain ⟨CQ, hCQ0, hCQ⟩ := rat_poly_eval_abs_le Q (d - 1) (by omega)
    let Dtail : Polynomial ℚ := D - Polynomial.monomial d D.leadingCoeff
    have hDtail_deg : Dtail.natDegree ≤ d - 1 := by
      have hlt : Dtail.natDegree < d ∨ Dtail = 0 := by
        by_cases h0 : Dtail = 0
        · right; exact h0
        · left
          rw [Polynomial.natDegree_lt_iff_degree_lt h0]
          have hcoeff : Dtail.coeff d = 0 := by
            simp [Dtail, d]
          have hle : Dtail.natDegree ≤ d := by
            refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
            simp [d, hDne]
          have hne_d : Dtail.natDegree ≠ d := by
            intro heq
            have hlc : Dtail.leadingCoeff = 0 := by
              rw [Polynomial.leadingCoeff, heq]; exact hcoeff
            exact h0 (Polynomial.leadingCoeff_eq_zero.mp hlc)
          have hlt' : Dtail.natDegree < d := Nat.lt_of_le_of_ne hle hne_d
          exact (Polynomial.degree_lt_iff_coeff_zero _ _).mpr fun n hn =>
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rcases hlt with h1 | h0
      · omega
      · rw [h0]; simp
    obtain ⟨CD, hCD0, hCD⟩ := rat_poly_eval_abs_le Dtail (d - 1) hDtail_deg
    have hLpos : 0 < |D.leadingCoeff| := abs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hDne)
    set L : ℚ := |D.leadingCoeff|
    let M0 : ℕ := max 1 (Nat.ceil ((CD + (q : ℚ) * CQ + 1) / L))
    refine ⟨M0, ?_⟩
    intro m hm
    have hm1 : 1 ≤ m := le_trans (le_max_left _ _) hm
    have hm_rat : (CD + (q : ℚ) * CQ + 1) / L ≤ (m : ℚ) := by
      have hceil : Nat.ceil ((CD + (q : ℚ) * CQ + 1) / L) ≤ m :=
        le_trans (le_max_right _ _) hm
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast hceil)
    have hLm : CD + (q : ℚ) * CQ + 1 ≤ L * (m : ℚ) := by
      have hmul := mul_le_mul_of_nonneg_left hm_rat (le_of_lt hLpos)
      rw [mul_div_cancel₀ _ (ne_of_gt hLpos)] at hmul
      exact hmul
    have hm_pow_pos : (0 : ℚ) < (m : ℚ) ^ (d - 1) := by
      have hmpos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm1
      positivity
    have hD_eval_eq : D.eval (m : ℚ) = D.leadingCoeff * (m : ℚ) ^ d + Dtail.eval (m : ℚ) := by
      simp [Dtail, Polynomial.eval_sub, Polynomial.eval_monomial]
    have hD_abs_ge : (L * (m : ℚ) - CD) * (m : ℚ) ^ (d - 1) ≤ |D.eval (m : ℚ)| := by
      have htri : |D.leadingCoeff * (m : ℚ) ^ d| - |Dtail.eval (m : ℚ)| ≤ |D.eval (m : ℚ)| := by
        rw [hD_eval_eq]
        have := abs_sub_abs_le_abs_sub (D.leadingCoeff * (m : ℚ) ^ d) (-Dtail.eval (m : ℚ))
        simpa [sub_neg_eq_add, abs_neg] using this
      have hlead_abs : |D.leadingCoeff * (m : ℚ) ^ d| = L * (m : ℚ) * (m : ℚ) ^ (d - 1) := by
        rw [abs_mul, abs_pow, abs_of_nonneg (by positivity : (0 : ℚ) ≤ (m : ℚ))]
        have hpow : (m : ℚ) ^ d = (m : ℚ) * (m : ℚ) ^ (d - 1) := by
          conv_lhs => rw [show d = (d - 1) + 1 by omega]
          rw [pow_succ, mul_comm]
        rw [hpow]; ring
      have htail_le := hCD m hm1
      linarith
    have hQ_bound : (q : ℚ) * |Q.eval (m : ℚ)| < |D.eval (m : ℚ)| := by
      have hQ1 := hCQ m hm1
      have hq_nonneg : (0 : ℚ) ≤ (q : ℚ) := by positivity
      have h1 : (q : ℚ) * |Q.eval (m : ℚ)| ≤ (q : ℚ) * CQ * (m : ℚ) ^ (d - 1) := by
        have := mul_le_mul_of_nonneg_left hQ1 hq_nonneg
        linarith
      have h2 : (q : ℚ) * CQ * (m : ℚ) ^ (d - 1) < (L * (m : ℚ) - CD) * (m : ℚ) ^ (d - 1) := by
        have hlt : (q : ℚ) * CQ < L * (m : ℚ) - CD := by linarith
        exact mul_lt_mul_of_pos_right hlt hm_pow_pos
      linarith
    have hD_pos : 0 < |D.eval (m : ℚ)| := by
      have : (0 : ℚ) ≤ (q : ℚ) * |Q.eval (m : ℚ)| := by positivity
      linarith
    have hD_eval_ne : D.eval (m : ℚ) ≠ 0 := abs_pos.mp hD_pos
    refine ⟨hD_eval_ne, ?_⟩
    rintro ⟨z, hz⟩
    obtain ⟨zP, hzP⟩ := hP (m : ℤ)
    have hzP' : P.eval (m : ℚ) = (zP : ℚ) / (q : ℚ) := by simpa using hzP
    have hq_pos : (0 : ℚ) < (q : ℚ) := by exact_mod_cast hq
    have hquot : Q.eval (m : ℚ) / D.eval (m : ℚ) = ((z * (q : ℤ) - zP : ℤ) : ℚ) / (q : ℚ) := by
      rw [hzP'] at hz
      push_cast
      have hq_ne : (q : ℚ) ≠ 0 := ne_of_gt hq_pos
      field_simp [hq_ne] at hz ⊢
      linarith
    have hdiff_abs : |((z * (q : ℤ) - zP : ℤ) : ℚ)| * |D.eval (m : ℚ)| =
        (q : ℚ) * |Q.eval (m : ℚ)| := by
      have hmul : ((z * (q : ℤ) - zP : ℤ) : ℚ) * D.eval (m : ℚ) =
          (q : ℚ) * Q.eval (m : ℚ) := by
        have hq_ne : (q : ℚ) ≠ 0 := ne_of_gt hq_pos
        field_simp [hq_ne, hD_eval_ne] at hquot
        linarith
      have h := congrArg abs hmul
      rw [abs_mul, abs_mul, abs_of_pos hq_pos] at h
      exact h
    have hlt1 : |((z * (q : ℤ) - zP : ℤ) : ℚ)| < 1 := by
      have h1 : |((z * (q : ℤ) - zP : ℤ) : ℚ)| * |D.eval (m : ℚ)| < 1 * |D.eval (m : ℚ)| := by
        rw [hdiff_abs, one_mul]; exact hQ_bound
      exact lt_of_mul_lt_mul_right h1 (le_of_lt hD_pos)
    have hdiff0 : z * (q : ℤ) - zP = 0 := by
      have hlt_int : (z * (q : ℤ) - zP).natAbs < 1 := by
        have hcast : ((z * (q : ℤ) - zP).natAbs : ℚ) < 1 := by
          simpa [Rat.cast_abs] using hlt1
        exact_mod_cast hcast
      exact Int.natAbs_eq_zero.mp (by omega)
    rw [hdiff0] at hquot
    simp only [Int.cast_zero, zero_div] at hquot
    exact (div_eq_zero_iff.mp hquot).resolve_right hD_eval_ne
  · -- Part 5: Unconditional growth & exponential family non-coverability by finitely many affine rays
    intro s iRef iExp aRef hRef rec S hhRef hgen
    obtain ⟨hmono, hgrowth⟩ := integralAffineRec_growth rec hgen
    refine ⟨hmono, hgrowth, ?_⟩
    intro hfam L hcov
    obtain ⟨Bref, Bexp, Sexp, hL⟩ := list_ray_bounds iRef iExp L
    let C1 : ℕ := (rec.A - 1) * (Bexp + Sexp * aRef) + 1
    let C2 : ℕ := (rec.A - 1) * (Sexp * hRef)
    let m : ℕ := max Bref (C1 + C2 + 5)
    let k : ℕ := m + 3
    obtain ⟨t, htS, htRef, htExp⟩ := hfam k
    have ht_in : t ∈ ⋃ R ∈ L, R.toSet := hcov htS
    rw [Set.mem_iUnion₂] at ht_in
    rcases ht_in with ⟨R, hRL, ⟨j, hj⟩⟩
    rcases hL R hRL with ⟨hBref, hBexp, hSexp⟩
    have hRef_eq : aRef + hRef * k = R.base iRef + R.step iRef * j := by
      rw [← htRef, hj]
    have hExp_eq : rec.evalNat k = R.base iExp + R.step iExp * j := by
      rw [← htExp, hj]
    have hstep_pos : 1 ≤ R.step iRef := by
      by_contra h0
      have hstep0 : R.step iRef = 0 := by omega
      rw [hstep0, zero_mul, add_zero] at hRef_eq
      have hkm : Bref < k := by
        have : Bref ≤ m := le_max_left _ _
        omega
      have hk_le : k ≤ R.base iRef := by nlinarith
      omega
    have hj_le : j ≤ aRef + hRef * k := by
      have : j ≤ R.base iRef + R.step iRef * j := by nlinarith
      omega
    have heval_le : rec.evalNat k ≤ Bexp + Sexp * (aRef + hRef * k) := by
      rw [hExp_eq]
      have hmul : R.step iExp * j ≤ Sexp * (aRef + hRef * k) := Nat.mul_le_mul hSexp hj_le
      omega
    have hpow2 : 2 ^ k ≤ rec.A ^ k := Nat.pow_le_pow_left rec.hA k
    have hpow_le : 2 ^ k ≤ C1 + C2 * k := by
      have hg := hgrowth k
      have hmul_A : (rec.A - 1) * rec.evalNat k ≤
          (rec.A - 1) * (Bexp + Sexp * (aRef + hRef * k)) :=
        Nat.mul_le_mul_left (rec.A - 1) heval_le
      have hlin : (rec.A - 1) * (Bexp + Sexp * (aRef + hRef * k)) + 1 = C1 + C2 * k := by
        dsimp only [C1, C2]; ring
      omega
    have hk5 : 5 ≤ k := by
      have : C1 + C2 + 5 ≤ m := le_max_right _ _
      omega
    have hsq_lt : k * k < 2 ^ k := nat_sq_lt_two_pow k hk5
    have hlin_lt : C1 + C2 * k < k * k := by
      have hm_ge : C1 + C2 + 5 ≤ m := le_max_right _ _
      have hk_eq : k = m + 3 := rfl
      nlinarith
    omega

/-! ### Private Helpers for Declaration 13 -/

private lemma lucas_growth :
    ∀ n : ℕ, (n : ℤ) + 2 ≤ lucasCounterInt n ∧ lucasCounterInt n + 1 ≤ lucasCounterInt (n + 1) := by
  intro n
  induction n with
  | zero =>
    change (0 : ℤ) + 2 ≤ 2 ∧ 2 + 1 ≤ 3
    omega
  | succ k ih =>
    rcases ih with ⟨h1, h2⟩
    refine ⟨by omega, ?_⟩
    change lucasCounterInt (k + 1) + 1 ≤ 3 * lucasCounterInt (k + 1) - lucasCounterInt k
    omega

private lemma lucas_eq_unit_sum (u : ℝ) (hu_quad : u ^ 2 - 3 * u + 1 = 0) (hu_inv : u * u⁻¹ = 1) :
    ∀ n : ℕ, (lucasCounterInt n : ℝ) = u ^ n + (u⁻¹) ^ n := by
  have hsum : u + u⁻¹ = 3 := by
    have h1 : u * (u + u⁻¹) = u * 3 := by
      calc u * (u + u⁻¹) = u ^ 2 + u * u⁻¹ := by ring
        _ = u ^ 2 + 1 := by rw [hu_inv]
        _ = u * 3 := by linarith
    have hune : u ≠ 0 := fun h0 => by rw [h0, zero_mul] at hu_inv; norm_num at hu_inv
    exact mul_left_cancel₀ hune h1
  have hrec : ∀ n : ℕ,
      (lucasCounterInt n : ℝ) = u ^ n + (u⁻¹) ^ n ∧
      (lucasCounterInt (n + 1) : ℝ) = u ^ (n + 1) + (u⁻¹) ^ (n + 1) := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, ?_⟩
      · change ((2 : ℤ) : ℝ) = u ^ 0 + (u⁻¹) ^ 0; norm_num
      · change ((3 : ℤ) : ℝ) = u ^ 1 + (u⁻¹) ^ 1; rw [pow_one, pow_one, hsum]; norm_num
    | succ k ih =>
      rcases ih with ⟨h0, h1⟩
      refine ⟨h1, ?_⟩
      change ((3 * lucasCounterInt (k + 1) - lucasCounterInt k : ℤ) : ℝ) =
        u ^ (k + 2) + (u⁻¹) ^ (k + 2)
      push_cast
      rw [h1, h0]
      have hmul : (u + u⁻¹) * (u ^ (k + 1) + (u⁻¹) ^ (k + 1)) =
          (u ^ (k + 2) + (u⁻¹) ^ (k + 2)) + (u * u⁻¹) * (u ^ k + (u⁻¹) ^ k) := by
        ring
      rw [hsum, hu_inv, one_mul] at hmul
      linarith
  intro n
  exact (hrec n).1

private lemma nonDegenerate_three_of_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsNonDegenerateSum ![a, b, -(a + b)] := by
  refine ⟨?_, ?_⟩
  · intro i
    fin_cases i <;> simp <;> linarith
  · intro I hne huniv
    have hsum : ∑ i ∈ I, (![a, b, -(a + b)] : Fin 3 → ℝ) i =
        ∑ i : Fin 3, if i ∈ I then (![a, b, -(a + b)] : Fin 3 → ℝ) i else 0 := by
      rw [← Finset.sum_filter]
      congr 1
      ext i
      simp
    rw [hsum, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    by_cases h0 : (0 : Fin 3) ∈ I <;> by_cases h1 : (1 : Fin 3) ∈ I <;>
      by_cases h2 : (2 : Fin 3) ∈ I
    · exfalso
      apply huniv
      ext i
      fin_cases i <;> simp [h0, h1, h2]
    · simp only [h0, h1, h2, ↓reduceIte]; linarith
    · simp only [h0, h1, h2, ↓reduceIte]; linarith
    · simp only [h0, h1, h2, ↓reduceIte]; linarith
    · simp only [h0, h1, h2, ↓reduceIte]; linarith
    · simp only [h0, h1, h2, ↓reduceIte]; linarith
    · simp only [h0, h1, h2, ↓reduceIte]; linarith
    · exfalso
      rcases hne with ⟨i, hi⟩
      fin_cases i
      · exact h0 hi
      · exact h1 hi
      · exact h2 hi

private lemma zpow_ne_one_of_one_lt {x : ℝ} (hx : 1 < x) {k : ℤ} (hk : k ≠ 0) :
    x ^ k ≠ 1 := by
  rcases lt_or_gt_of_ne hk with hneg | hpos
  · have hlt : x ^ k < 1 := by
      have hm : 0 < -k := by omega
      obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (le_of_lt hm)
      have hn_pos : 0 < n := by omega
      have hpow_gt : 1 < x ^ n := one_lt_pow₀ hx (by omega)
      have hx_pos : 0 < x := by linarith
      have hinv : x ^ k = (x ^ n)⁻¹ := by
        have hk_eq : k = -(n : ℤ) := by omega
        rw [hk_eq, zpow_neg, zpow_natCast]
      rw [hinv]
      exact inv_lt_one_of_one_lt₀ hpow_gt
    exact ne_of_lt hlt
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (le_of_lt hpos)
    have hn_pos : 0 < n := by omega
    rw [hn, zpow_natCast]
    exact ne_of_gt (one_lt_pow₀ hx (by omega))

/-! ### Declaration 13: Theorem 3(c) Counterexample and Corrected Two-Sided Bound -/

/-- Theorem 3(c) (Unconditional norm-one unit counterexample disproving the unrestricted
two-variable scalar height clause, and the final explicit inequality step from the two
logarithmic estimates; the number-field height derivation in public TeX lines 910--918
stays external). -/
theorem thm_3c_norm_one_unit_counterexample_and_two_sided_bound :
    (let u := normOneUnit
     u ^ 2 - 3 * u + 1 = 0 ∧ u * u⁻¹ = 1 ∧ 1 < u ∧
     (∀ n : ℕ,
       2 ≤ lucasCounterNat n ∧ n + 2 ≤ lucasCounterNat n ∧
       u ^ n + (u⁻¹) ^ n - (lucasCounterNat n : ℝ) * (1 : ℝ) ^ (lucasCounterNat n) = 0 ∧
       IsNonDegenerateSum
         ![u ^ n, (u⁻¹) ^ n, -((lucasCounterNat n : ℝ) * (1 : ℝ) ^ (lucasCounterNat n))]) ∧
     (∀ k : ℤ, k ≠ 0 → (u / u⁻¹) ^ k ≠ 1 ∧ (u / 1) ^ k ≠ 1 ∧ (u⁻¹ / 1) ^ k ≠ 1) ∧
     (∀ N0 : ℕ, ∃ n mVal : ℕ, N0 < max n mVal ∧
       u ^ n + (u⁻¹) ^ n - (mVal : ℝ) * (1 : ℝ) ^ mVal = 0 ∧
       IsNonDegenerateSum ![u ^ n, (u⁻¹) ^ n, -((mVal : ℝ) * (1 : ℝ) ^ mVal)])) ∧
    (∀ (c1 c2 H0 C1' C2' : ℝ),
      0 < c1 → 0 < c2 → 0 < H0 → 0 < C1' → 0 < C2' →
      let A := max (C1' / c1) ((1 + H0 / c1) * C1' / c2)
      let B := max (C2' / c1) ((1 + H0 / c1) * C2' / c2)
      0 < A ∧ 0 < B ∧
      ∀ n m : ℕ,
        c1 * (n : ℝ) ≤ C1' * Real.log ((max n m : ℝ) + 2) + C2' →
        c2 * (m : ℝ) ≤ (1 + H0 / c1) * (C1' * Real.log ((max n m : ℝ) + 2) + C2') →
        ((max n m : ℕ) : ℝ) ≤ 2 * B + 4 * A * Real.log (2 + 4 * A)) := by
  refine ⟨?_, ?_⟩
  · -- Part 1: Norm-one unit counterexample `u = (3 + √5)/2`
    dsimp only
    set u : ℝ := normOneUnit
    have hsq5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hsqrt5_gt : (2 : ℝ) < Real.sqrt 5 := by
      have h1 : (2 : ℝ) ^ 2 < 5 := by norm_num
      have h2 : Real.sqrt ((2 : ℝ) ^ 2) < Real.sqrt 5 := Real.sqrt_lt_sqrt (by norm_num) h1
      simpa using h2
    have hu_gt1 : 1 < u := by
      change 1 < (3 + Real.sqrt 5) / 2
      linarith
    have hu_pos : 0 < u := by linarith
    have hu_inv : u * u⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hu_pos)
    have hu_quad : u ^ 2 - 3 * u + 1 = 0 := by
      change ((3 + Real.sqrt 5) / 2) ^ 2 - 3 * ((3 + Real.sqrt 5) / 2) + 1 = 0
      nlinarith [hsq5]
    have hmain : ∀ n : ℕ,
        2 ≤ lucasCounterNat n ∧ n + 2 ≤ lucasCounterNat n ∧
        u ^ n + (u⁻¹) ^ n - (lucasCounterNat n : ℝ) * (1 : ℝ) ^ (lucasCounterNat n) = 0 ∧
        IsNonDegenerateSum
          ![u ^ n, (u⁻¹) ^ n, -((lucasCounterNat n : ℝ) * (1 : ℝ) ^ (lucasCounterNat n))] := by
      intro n
      have hgrow := (lucas_growth n).1
      have hnonneg : 0 ≤ lucasCounterInt n := by omega
      have hcast_int : (lucasCounterNat n : ℤ) = lucasCounterInt n :=
        Int.toNat_of_nonneg hnonneg
      have hge_n2 : n + 2 ≤ lucasCounterNat n := by omega
      have hge_2 : 2 ≤ lucasCounterNat n := by omega
      have hcast_real : (lucasCounterNat n : ℝ) = u ^ n + (u⁻¹) ^ n := by
        rw [← lucas_eq_unit_sum u hu_quad hu_inv n]
        exact_mod_cast hcast_int
      have heq0 : u ^ n + (u⁻¹) ^ n - (lucasCounterNat n : ℝ) * (1 : ℝ) ^ (lucasCounterNat n) = 0 := by
        rw [one_pow, mul_one, hcast_real, sub_self]
      have hnd : IsNonDegenerateSum
          ![u ^ n, (u⁻¹) ^ n, -((lucasCounterNat n : ℝ) * (1 : ℝ) ^ (lucasCounterNat n))] := by
        rw [one_pow, mul_one, hcast_real]
        exact nonDegenerate_three_of_pos (pow_pos hu_pos n) (pow_pos (inv_pos.mpr hu_pos) n)
      exact ⟨hge_2, hge_n2, heq0, hnd⟩
    refine ⟨hu_quad, hu_inv, hu_gt1, hmain, ?_, ?_⟩
    · intro k hk
      have hu2_gt : 1 < u / u⁻¹ := by
        rw [div_inv_eq_mul]
        nlinarith
      have h1 : (u / u⁻¹) ^ k ≠ 1 := zpow_ne_one_of_one_lt hu2_gt hk
      have h2 : (u / 1) ^ k ≠ 1 := by
        rw [div_one]; exact zpow_ne_one_of_one_lt hu_gt1 hk
      have h3 : (u⁻¹ / 1) ^ k ≠ 1 := by
        rw [div_one, inv_zpow]
        intro hinv1
        have : u ^ k = 1 := by
          have h := congrArg Inv.inv hinv1
          simpa using h
        exact zpow_ne_one_of_one_lt hu_gt1 hk this
      exact ⟨h1, h2, h3⟩
    · intro N0
      refine ⟨N0 + 1, lucasCounterNat (N0 + 1), ?_, (hmain (N0 + 1)).2.2.1, (hmain (N0 + 1)).2.2.2⟩
      exact lt_of_lt_of_le (Nat.lt_succ_self N0) (le_max_left _ _)
  · -- Part 2: Corrected two-sided non-torsion height bound
    intro c1 c2 H0 C1' C2' hc1 hc2 hH0 hC1' hC2'
    dsimp only
    set A : ℝ := max (C1' / c1) ((1 + H0 / c1) * C1' / c2)
    set B : ℝ := max (C2' / c1) ((1 + H0 / c1) * C2' / c2)
    have hA : 0 < A := lt_of_lt_of_le (div_pos hC1' hc1) (le_max_left _ _)
    have hB : 0 < B := lt_of_lt_of_le (div_pos hC2' hc1) (le_max_left _ _)
    refine ⟨hA, hB, ?_⟩
    intro n m hn hm
    set L : ℝ := ((max n m : ℕ) : ℝ)
    have hL_eq : max (n : ℝ) (m : ℝ) = L := by
      dsimp only [L]
      rw [Nat.cast_max]
    have hL0 : 0 ≤ L := Nat.cast_nonneg _
    have hlog_nonneg : 0 ≤ Real.log (L + 2) := Real.log_nonneg (by linarith)
    have hn_le : (n : ℝ) ≤ A * Real.log (L + 2) + B := by
      rw [hL_eq] at hn
      have hdiv : (n : ℝ) ≤ (C1' / c1) * Real.log (L + 2) + (C2' / c1) := by
        have h1 : c1 * ((C1' / c1) * Real.log (L + 2) + (C2' / c1)) =
            C1' * Real.log (L + 2) + C2' := by
          field_simp [ne_of_gt hc1]
        exact le_of_mul_le_mul_left (by linarith) hc1
      have hA1 : C1' / c1 ≤ A := le_max_left _ _
      have hB1 : C2' / c1 ≤ B := le_max_left _ _
      have hmul := mul_le_mul_of_nonneg_right hA1 hlog_nonneg
      linarith
    have hm_le : (m : ℝ) ≤ A * Real.log (L + 2) + B := by
      rw [hL_eq] at hm
      have hdiv : (m : ℝ) ≤
          ((1 + H0 / c1) * C1' / c2) * Real.log (L + 2) + ((1 + H0 / c1) * C2' / c2) := by
        have h1 : c2 * (((1 + H0 / c1) * C1' / c2) * Real.log (L + 2) +
            ((1 + H0 / c1) * C2' / c2)) =
            (1 + H0 / c1) * (C1' * Real.log (L + 2) + C2') := by
          field_simp [ne_of_gt hc2]
        exact le_of_mul_le_mul_left (by linarith) hc2
      have hA2 : (1 + H0 / c1) * C1' / c2 ≤ A := le_max_right _ _
      have hB2 : (1 + H0 / c1) * C2' / c2 ≤ B := le_max_right _ _
      have hmul := mul_le_mul_of_nonneg_right hA2 hlog_nonneg
      linarith
    have hL_le : L ≤ A * Real.log (L + 2) + B := by
      conv_lhs => rw [← hL_eq]
      exact max_le hn_le hm_le
    have hpos1 : 0 < L + 2 := by linarith
    have hpos2 : 0 < 2 * A + 2 := by linarith
    have hlog_sub : Real.log (L + 2) - Real.log (2 * A + 2) ≤ (L + 2) / (2 * A + 2) - 1 := by
      rw [← Real.log_div (ne_of_gt hpos1) (ne_of_gt hpos2)]
      exact Real.log_le_sub_one_of_pos (div_pos hpos1 hpos2)
    have hfrac : (L + 2) / (2 * A + 2) - 1 ≤ L / (2 * A) := by
      rw [div_sub_one (ne_of_gt hpos2), div_le_div_iff₀ hpos2 (by linarith : 0 < 2 * A)]
      nlinarith
    have hlog_le : Real.log (L + 2) ≤ L / (2 * A) + Real.log (2 * A + 2) := by linarith
    have hAlog : A * Real.log (L + 2) ≤ L / 2 + A * Real.log (2 * A + 2) := by
      have hmul := mul_le_mul_of_nonneg_left hlog_le (le_of_lt hA)
      have hcancel : A * (L / (2 * A)) = L / 2 := by
        field_simp [ne_of_gt hA]
      linarith
    have hL_half : L ≤ 2 * B + 2 * A * Real.log (2 * A + 2) := by linarith
    have hlog_mono : Real.log (2 * A + 2) ≤ Real.log (2 + 4 * A) :=
      Real.log_le_log hpos2 (by linarith)
    have hlog_big_nonneg : 0 ≤ Real.log (2 + 4 * A) := Real.log_nonneg (by linarith)
    have h2A_le_4A : 2 * A * Real.log (2 * A + 2) ≤ 4 * A * Real.log (2 + 4 * A) := by
      have h1 : 2 * A * Real.log (2 * A + 2) ≤ 2 * A * Real.log (2 + 4 * A) :=
        mul_le_mul_of_nonneg_left hlog_mono (by linarith)
      have h2 : 2 * A * Real.log (2 + 4 * A) ≤ 4 * A * Real.log (2 + 4 * A) :=
        mul_le_mul_of_nonneg_right (by linarith) hlog_big_nonneg
      linarith
    linarith

end SkolemSemiabelian
