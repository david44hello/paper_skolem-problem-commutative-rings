/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import SkolemSemiabelian.Defs.Core
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic

/-!
# Torus Hyperplane Stabilizer Exclusion, Vojta Height Algebra, and Logarithmic Ratio Bounds

Unconditional pure-Mathlib proofs of:
- Lemma 6.1 and Theorem 4(b) (Dedekind--Artin character independence proving degeneracy of
  every point on a positive-dimensional torus translate inside `H_k^o`)
- Proposition 3.1 (Steps 3 and 5), Proposition 6.2 (place-set enlargement shift), and
  Theorem 6.3 (effective logarithmic ratio bound for multi-index polynomial-exponential equations)
-/

@[expose] public section

namespace SkolemSemiabelian

universe u

open scoped BigOperators

/-- Lemma 6.1 and Theorem 4(b): Dedekind--Artin character independence forces every point
on a positive-dimensional faithful torus translate in a hyperplane to have a proper nonempty
vanishing subsum. -/
theorem torus_hyperplane_stabilizer_exclusion_and_translate_degeneracy_impl :
    ∀ {K : Type u} [Field K] {H : Type u} [CommGroup H] (k : ℕ) (hk : 3 ≤ k),
      ∀ (χ : Fin k → H →* Kˣ) (a : Fin k → K),
        χ ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hk⟩ = 1 →
        (∃ i : Fin k, χ i ≠ 1) →
        (∀ i : Fin k, a i ≠ 0) →
        (∀ h : H, ∑ i : Fin k, a i * (χ i h : K) = 0) →
        ∃ I : Finset (Fin k), I.Nonempty ∧ I ≠ Finset.univ ∧
          (∀ h : H, ∑ i ∈ I, a i * (χ i h : K) = 0) ∧
          (∀ h : H, ¬ IsNonDegenerateSum (fun i : Fin k => a i * (χ i h : K))) := by
  intro K _ H _ k hk χ a hχ0 hnt ha hsum
  classical
  -- Map each character `χ i : H →* Kˣ` to a `MonoidHom` `ψ i : H →* K`
  let toK : Kˣ →* K := Units.coeHom K
  let ψ : Fin k → H →* K := fun i => toK.comp (χ i)
  -- Block `I` of indices sharing the same character as `0` (i.e., `χ i = 1`)
  let I : Finset (Fin k) := Finset.univ.filter (fun i => χ i = 1)
  have h0mem : ⟨0, by omega⟩ ∈ I := by
    simp [I, hχ0]
  have hIne : I.Nonempty := ⟨⟨0, by omega⟩, h0mem⟩
  obtain ⟨i1, hi1⟩ := hnt
  have hi1_not : i1 ∉ I := by
    simp [I, hi1]
  have hIneq : I ≠ Finset.univ := by
    intro hU
    exact hi1_not (hU ▸ Finset.mem_univ i1)
  -- Group the sum by distinct `MonoidHom`s in `S := Finset.image ψ Finset.univ`
  let S : Finset (H →* K) := Finset.univ.image ψ
  let coeff : (H →* K) → K := fun f => ∑ i ∈ Finset.univ.filter (fun i => ψ i = f), a i
  have hlin : ∑ f ∈ S, coeff f • (f : H → K) = 0 := by
    funext h
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have hfiber :
        ∑ f ∈ S, (∑ i ∈ Finset.univ.filter (fun i => ψ i = f), a i) * f h =
        ∑ f ∈ S, ∑ i ∈ Finset.univ.filter (fun i => ψ i = f), a i * ψ i h := by
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [(Finset.mem_filter.mp hi).2]
    rw [hfiber]
    have hfib2 : ∑ f ∈ S, ∑ i ∈ Finset.univ.filter (fun i => ψ i = f), a i * ψ i h =
        ∑ i : Fin k, a i * ψ i h :=
      Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := S) (g := ψ)
        (fun i _ => Finset.mem_image_of_mem ψ (Finset.mem_univ i))
        (fun i => a i * ψ i h)
    rw [hfib2]
    exact hsum h
  have hInd := linearIndependent_monoidHom H K
  have hcoeff_zero : ∀ f ∈ S, coeff f = 0 := by
    intro f hf
    exact linearIndependent_iff'.mp hInd S coeff hlin f hf
  -- In particular, for `f0 := ψ ⟨0, _⟩ = 1`, `coeff f0 = 0`
  have hf0_mem : ψ ⟨0, by omega⟩ ∈ S :=
    Finset.mem_image_of_mem ψ (Finset.mem_univ _)
  have hψ_eq_iff : ∀ i : Fin k, ψ i = ψ ⟨0, by omega⟩ ↔ χ i = 1 := by
    intro i
    constructor
    · intro h
      ext hElem
      have := congrArg (fun (f : H →* K) => f hElem) h
      simpa [ψ, toK, hχ0] using this
    · intro h
      simp [ψ, h, hχ0]
  have hI_eq : I = Finset.univ.filter (fun i => ψ i = ψ ⟨0, by omega⟩) := by
    ext i
    simp [I, hψ_eq_iff]
  have hsumI_a : ∑ i ∈ I, a i = 0 := by
    rw [hI_eq]
    exact hcoeff_zero (ψ ⟨0, by omega⟩) hf0_mem
  have hsumI : ∀ h : H, ∑ i ∈ I, a i * (χ i h : K) = 0 := by
    intro h
    calc ∑ i ∈ I, a i * (χ i h : K)
        = ∑ i ∈ I, a i * 1 := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hχi : χ i = 1 := (Finset.mem_filter.mp hi).2
          simp [hχi]
      _ = ∑ i ∈ I, a i := by simp
      _ = 0 := hsumI_a
  refine ⟨I, hIne, hIneq, hsumI, ?_⟩
  intro h hnd
  exact hnd.2 I hIne hIneq (hsumI h)

/-- Proposition 3.1 (Steps 3 and 5), Proposition 6.2 (place-set enlargement), and
Theorem 6.3 (effective logarithmic ratio bound). -/
theorem vojta_height_algebra_and_log_ratio_bound_impl :
    (∀ (m : ℕ) (hL hKD dK N1 C1 C : ℝ),
      1 ≤ m → 0 ≤ C1 →
      hL ≤ (m : ℝ) * hKD + C1 →
      hKD ≤ dK + N1 + (1 / (2 * (m : ℝ))) * hL + C →
      N1 = 0 →
      hL ≤ 2 * (m : ℝ) * (dK + C) + 2 * C1) ∧
    (∀ (h A_W B_W N_S N_S' Δ_S : ℝ),
      0 ≤ A_W → h ≤ A_W * N_S + B_W → N_S ≤ N_S' + Δ_S →
      h ≤ A_W * N_S' + (B_W + A_W * Δ_S)) ∧
    (∀ (k r : ℕ), 2 ≤ k →
      ∀ (S_sol : Set (Fin r → ℤ))
        (hQ N_S0 : (Fin r → ℤ) → ℝ)
        (hP : Fin k → (Fin r → ℤ) → ℝ)
        (hRatio : Fin k → Fin k → (Fin r → ℤ) → ℝ)
        (A_k B_k : ℚ) (d : Fin k → ℕ) (H_c : Fin k → ℝ),
        0 ≤ A_k → 0 ≤ B_k → (∀ i : Fin k, 0 ≤ H_c i) →
        (∀ n ∈ S_sol, hQ n ≤ (A_k : ℝ) * N_S0 n + (B_k : ℝ)) →
        (∀ n ∈ S_sol, N_S0 n ≤ ∑ i : Fin k, hP i n) →
        (∀ n ∈ S_sol, ∀ i : Fin k,
          hP i n ≤ (d i : ℝ) * Real.log ((intMaxAbs n : ℝ) + 2) + H_c i) →
        (∀ n ∈ S_sol, ∀ i j : Fin k, hRatio i j n ≤ hQ n + hP i n + hP j n) →
        ∃ C1 C2 C1' C2' : ℚ, 0 < C1 ∧ 0 < C2 ∧ 0 < C1' ∧ 0 < C2' ∧
          ∀ n ∈ S_sol,
            hQ n ≤ (C1 : ℝ) * Real.log ((intMaxAbs n : ℝ) + 2) + (C2 : ℝ) ∧
            ∀ i j : Fin k,
              hRatio i j n ≤ (C1' : ℝ) * Real.log ((intMaxAbs n : ℝ) + 2) + (C2' : ℝ)) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: Proposition 3.1 Steps 3 & 5 height combination
    intro m hL hKD dK N1 C1 C hm _ h1 h2 hN
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    rw [hN, add_zero] at h2
    have h3 : (m : ℝ) * hKD ≤ (m : ℝ) * (dK + 1 / (2 * (m : ℝ)) * hL + C) :=
      mul_le_mul_of_nonneg_left h2 hm_pos.le
    have h4 : (m : ℝ) * (1 / (2 * (m : ℝ)) * hL) = hL / 2 := by
      field_simp [hm_pos.ne']
    linarith
  · -- Part 2: Proposition 6.2 place-set shift
    intro h A_W B_W N_S N_S' Δ_S hA h1 h2
    have := mul_le_mul_of_nonneg_left h2 hA
    linarith
  · -- Part 3: Theorem 6.3 effective logarithmic ratio bound
    intro k r _ S_sol hQ N_S0 hP hRatio A_k B_k d H_c hAk hBk hHc hhQ hNS0 hhP hhR
    -- Choose rational upper majorants for `H_c i`
    let Hq : Fin k → ℚ := fun i => (Nat.ceil (H_c i) : ℚ)
    have hHq_ge : ∀ i : Fin k, H_c i ≤ (Hq i : ℝ) := fun i => by
      simpa [Hq] using Nat.le_ceil (H_c i)
    have hHq_nonneg : ∀ i : Fin k, (0 : ℚ) ≤ Hq i := fun i => by
      simp [Hq]
    let Dsum : ℚ := ∑ i : Fin k, (d i : ℚ)
    let Hsum : ℚ := ∑ i : Fin k, Hq i
    have hDsum_nn : 0 ≤ Dsum := Finset.sum_nonneg fun i _ => by positivity
    have hHsum_nn : 0 ≤ Hsum := Finset.sum_nonneg fun i _ => hHq_nonneg i
    let C1 : ℚ := 1 + A_k * Dsum
    let C2 : ℚ := 1 + B_k + A_k * Hsum
    let C1' : ℚ := C1 + 2 * Dsum
    let C2' : ℚ := C2 + 2 * Hsum
    have hC1_pos : 0 < C1 := by
      have : 0 ≤ A_k * Dsum := mul_nonneg hAk hDsum_nn
      linarith
    have hC2_pos : 0 < C2 := by
      have : 0 ≤ A_k * Hsum := mul_nonneg hAk hHsum_nn
      linarith
    have hC1'_pos : 0 < C1' := by linarith
    have hC2'_pos : 0 < C2' := by linarith
    refine ⟨C1, C2, C1', C2', hC1_pos, hC2_pos, hC1'_pos, hC2'_pos, ?_⟩
    intro n hn
    have hlog_nn : 0 ≤ Real.log ((intMaxAbs n : ℝ) + 2) := by
      apply Real.log_nonneg
      have : (0 : ℝ) ≤ (intMaxAbs n : ℝ) := Nat.cast_nonneg _
      linarith
    have hsumP : ∑ i : Fin k, hP i n ≤
        (Dsum : ℝ) * Real.log ((intMaxAbs n : ℝ) + 2) + (Hsum : ℝ) := by
      calc ∑ i : Fin k, hP i n
          ≤ ∑ i : Fin k, ((d i : ℝ) * Real.log ((intMaxAbs n : ℝ) + 2) + H_c i) :=
            Finset.sum_le_sum fun i _ => hhP n hn i
        _ ≤ ∑ i : Fin k, ((d i : ℝ) * Real.log ((intMaxAbs n : ℝ) + 2) + (Hq i : ℝ)) :=
            Finset.sum_le_sum fun i _ => add_le_add le_rfl (hHq_ge i)
        _ = (∑ i : Fin k, (d i : ℝ)) * Real.log ((intMaxAbs n : ℝ) + 2) +
              ∑ i : Fin k, (Hq i : ℝ) := by
            rw [Finset.sum_add_distrib, Finset.sum_mul]
        _ = (Dsum : ℝ) * Real.log ((intMaxAbs n : ℝ) + 2) + (Hsum : ℝ) := by
            simp [Dsum, Hsum]
    have hAkR : (0 : ℝ) ≤ (A_k : ℝ) := by exact_mod_cast hAk
    have hQ_bound : hQ n ≤ (C1 : ℝ) * Real.log ((intMaxAbs n : ℝ) + 2) + (C2 : ℝ) := by
      have h1 := hhQ n hn
      have h2 := hNS0 n hn
      have h3 : (A_k : ℝ) * N_S0 n ≤
          (A_k : ℝ) * ((Dsum : ℝ) * Real.log ((intMaxAbs n : ℝ) + 2) + (Hsum : ℝ)) :=
        mul_le_mul_of_nonneg_left (h2.trans hsumP) hAkR
      have hC1R : (C1 : ℝ) = 1 + (A_k : ℝ) * (Dsum : ℝ) := by push_cast [C1]; rfl
      have hC2R : (C2 : ℝ) = 1 + (B_k : ℝ) + (A_k : ℝ) * (Hsum : ℝ) := by push_cast [C2]; rfl
      rw [hC1R, hC2R]
      nlinarith
    refine ⟨hQ_bound, ?_⟩
    intro i j
    have hdi : (d i : ℝ) ≤ (Dsum : ℝ) := by
      have : (d i : ℚ) ≤ Dsum :=
        Finset.single_le_sum (f := fun t : Fin k => (d t : ℚ))
          (fun t _ => by positivity) (Finset.mem_univ i)
      exact_mod_cast this
    have hdj : (d j : ℝ) ≤ (Dsum : ℝ) := by
      have : (d j : ℚ) ≤ Dsum :=
        Finset.single_le_sum (f := fun t : Fin k => (d t : ℚ))
          (fun t _ => by positivity) (Finset.mem_univ j)
      exact_mod_cast this
    have hHi : H_c i ≤ (Hsum : ℝ) := by
      refine (hHq_ge i).trans ?_
      have : Hq i ≤ Hsum :=
        Finset.single_le_sum (f := Hq) (fun t _ => hHq_nonneg t) (Finset.mem_univ i)
      exact_mod_cast this
    have hHj : H_c j ≤ (Hsum : ℝ) := by
      refine (hHq_ge j).trans ?_
      have : Hq j ≤ Hsum :=
        Finset.single_le_sum (f := Hq) (fun t _ => hHq_nonneg t) (Finset.mem_univ j)
      exact_mod_cast this
    have hPi : hP i n ≤ (Dsum : ℝ) * Real.log ((intMaxAbs n : ℝ) + 2) + (Hsum : ℝ) := by
      have := hhP n hn i
      have := mul_le_mul_of_nonneg_right hdi hlog_nn
      linarith
    have hPj : hP j n ≤ (Dsum : ℝ) * Real.log ((intMaxAbs n : ℝ) + 2) + (Hsum : ℝ) := by
      have := hhP n hn j
      have := mul_le_mul_of_nonneg_right hdj hlog_nn
      linarith
    have hC1'R : (C1' : ℝ) = (C1 : ℝ) + 2 * (Dsum : ℝ) := by push_cast [C1']; rfl
    have hC2'R : (C2' : ℝ) = (C2 : ℝ) + 2 * (Hsum : ℝ) := by push_cast [C2']; rfl
    rw [hC1'R, hC2'R]
    have := hhR n hn i j
    linarith

end SkolemSemiabelian
