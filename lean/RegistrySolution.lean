/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import SkolemSemiabelian.Skolem.SkolemMahlerLech
import SkolemSemiabelian.Skolem.RingReduction

/-!
# Solution Module for Unconditional `p`-Adic Skolem--Mahler--Lech and Sharp Ring Splitting

Proves `SkolemMahlerLechTarget.skolem_mahler_lech_and_sharp_ring_splitting` verbatim
against `RegistryChallenge.lean` using only Lean's three standard axioms, with complete proofs.
-/

@[expose] public section

namespace SkolemMahlerLechTarget

universe u

open scoped BigOperators

/-- Unified zero-custom-definition theorem: unconditional `p`-adic Skolem--Mahler--Lech over
`ℚ` and `ℤ`, sharpness in `ℤ × 𝔽_p[X]` (Theorem 2(b)), and mixed-characteristic ring splitting
with arithmetic-progression closure (Theorem 2(c)). -/
theorem skolem_mahler_lech_and_sharp_ring_splitting :
    (∀ (d : ℕ) (c : Fin d → ℚ) (u : ℕ → ℚ),
      (∀ n : ℕ, u (n + d) = ∑ i : Fin d, c i * u (n + i.val)) →
      ∃ L : List (ℕ × ℕ),
        {n : ℕ | u n = 0} = ⋃ p ∈ L, {n : ℕ | ∃ k : ℕ, n = p.1 + p.2 * k}) ∧
    (∀ (d : ℕ) (c : Fin d → ℤ) (u : ℕ → ℤ),
      (∀ n : ℕ, u (n + d) = ∑ i : Fin d, c i * u (n + i.val)) →
      ∃ L : List (ℕ × ℕ),
        {n : ℕ | u n = 0} = ⋃ p ∈ L, {n : ℕ | ∃ k : ℕ, n = p.1 + p.2 * k}) ∧
    (∀ (p : ℕ) [Fact p.Prime],
      let γ : ℕ → ℤ × Polynomial (ZMod p) :=
        fun n => (0, (1 + Polynomial.X) ^ n - 1 - Polynomial.X ^ n)
      (∃ c : Fin 3 → ℤ × Polynomial (ZMod p),
        ∀ n : ℕ, γ (n + 3) = ∑ i : Fin 3, c i * γ (n + i.val)) ∧
      {n : ℕ | γ n = 0} = {n : ℕ | ∃ j : ℕ, n = p ^ j} ∧
      (¬ ∃ a h : ℕ, 0 < h ∧ {n : ℕ | ∃ k : ℕ, n = a + h * k} ⊆ {n : ℕ | γ n = 0}) ∧
      (¬ ∃ L : List (ℕ × ℕ),
        {n : ℕ | γ n = 0} = ⋃ q ∈ L, {n : ℕ | ∃ k : ℕ, n = q.1 + q.2 * k})) ∧
    (∀ {R : Type u} [CommRing R] (e : ℕ),
      1 ≤ e →
      (∀ r : R, (∃ m : ℤ, m ≠ 0 ∧ (m : R) * r = 0) → (e : R) * r = 0) →
      ∃ T : Ideal R,
        (∀ r : R, r ∈ T ↔ ∃ m : ℤ, m ≠ 0 ∧ (m : R) * r = 0) ∧
        let Ie : Ideal R := Ideal.span {(e : R)}
        T ⊓ Ie = ⊥ ∧
        Function.Injective (RingHom.prod (Ideal.Quotient.mk T) (Ideal.Quotient.mk Ie)) ∧
        ∀ γ : ℕ → R,
          {n : ℕ | γ n = 0} =
            {n : ℕ | Ideal.Quotient.mk T (γ n) = 0} ∩
            {n : ℕ | Ideal.Quotient.mk Ie (γ n) = 0}) ∧
    (∀ {R : Type u} [CommRing R] (d : ℕ) (c : Fin d → R) (u : ℕ → R) (a h : ℕ),
      (∀ n : ℕ, u (n + d) = ∑ i : Fin d, c i * u (n + i.val)) →
      ∃ c' : Fin d → R,
        ∀ k : ℕ, u (a + h * (k + d)) = ∑ i : Fin d, c' i * u (a + h * (k + i.val))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact SkolemSemiabelian.skolem_mahler_lech_rat
  · exact SkolemSemiabelian.skolem_mahler_lech_int
  · intro p hp
    exact SkolemSemiabelian.thm_2b_sharpness_Z_prod_Fp_poly p
  · intro R _ e he hAnn
    refine ⟨SkolemSemiabelian.intTorsionIdeal R, fun _ => Iff.rfl, ?_⟩
    exact SkolemSemiabelian.mixed_characteristic_ring_split_injection.{u}.1 e he hAnn
  · intro R _ d c u a h hu
    exact SkolemSemiabelian.mixed_characteristic_ring_split_injection.{u}.2.1 d c u a h hu

end SkolemMahlerLechTarget
