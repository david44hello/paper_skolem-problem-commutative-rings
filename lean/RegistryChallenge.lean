/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Unconditional `p`-Adic Skolem--Mahler--Lech Theorem and Sharp Mixed-Characteristic Ring Splitting

Zero-custom-definition pure-Mathlib `v4.35.0` standalone target for *The Skolem Problem Is
Decidable in Every Finitely Generated Commutative Ring*:

1. **Unconditional Skolem--Mahler--Lech Theorem over `ℚ`:**
   For every order `d : ℕ` and every linear recurrence `u : ℕ → ℚ` satisfying
   `∀ n, u (n + d) = ∑ i : Fin d, c i * u (n + i.val)`, the zero set `{n : ℕ | u n = 0}` is
   semilinear (a finite union of singletons and arithmetic progressions `{a + h * k | k : ℕ}`).
2. **Unconditional Skolem--Mahler--Lech Theorem over `ℤ`:**
   The same semilinearity theorem for every linear recurrence `u : ℕ → ℤ`.
3. **Sharpness of `ℤ`-Torsion-Freeness (Theorem 2(b)):**
   For every prime `p`, in the characteristic-zero finitely generated commutative ring
   `ℤ × Polynomial (ZMod p)`, the explicit sequence `γ n = (0, (1 + X)^n - 1 - X^n)` satisfies
   an order-`3` linear recurrence, has exact zero set `{p^j | j : ℕ}`, contains no infinite
   arithmetic progression, and is NOT semilinear.
4. **Mixed-Characteristic Ring Splitting and Progression Closure (Theorem 2(c)):**
   For every commutative ring `R` and `e ≥ 1` annihilating the `ℤ`-torsion elements of `R`,
   the `ℤ`-torsion ideal `T` and principal ideal `Ie = Ideal.span {(e : R)}` satisfy
   `T ⊓ Ie = ⊥`, `R ↪ (R ⧸ T) × (R ⧸ Ie)` is an injective ring homomorphism preserving zero
   sets by exact intersection, and linear recurrences over any commutative ring are closed
   under arithmetic-progression subsampling `k ↦ u (a + h * k)`.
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
  sorry

end SkolemMahlerLechTarget
