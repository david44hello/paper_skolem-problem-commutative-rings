/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import SkolemSemiabelian.Defs.Core

import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Localization.Basic

/-!
# Ring Reductions, Sharpness Counterexample, and Mixed-Characteristic Split

Unconditional pure-Mathlib proofs of the algebraic and analytic engines underlying
the Skolem Problem reductions across all finitely generated commutative rings:
1. `algebraic_specialization_totient_and_nilpotent_primary_embedding`:
   totient root-of-unity degree bound `m ≤ 2 D^2`, primary decomposition injection,
   primary-quotient nilpotency of zero divisors, nilpotent-preserving primary Noether
   localization injection, and `ℤ`-torsion-free rationalization injection.
2. `tensor_rationality_criterion`:
   `w ∈ ℚ ↔ w ⊗ 1 - 1 ⊗ w = 0` in `A ⊗_ℚ A`.
3. `thm_2b_sharpness_Z_prod_Fp_poly`:
   order-3 linear recurrence `γ_n = (0, (1 + X)^n - 1 - X^n)` in `ℤ × 𝔽_p[X]`,
   exact zero set `{p^j : j ∈ ℕ}`, absence of infinite arithmetic progressions,
   and failure of semilinearity.
4. `mixed_characteristic_ring_split_injection`:
   `T ⊓ (e) = ⊥` and injective split `R →+* (R ⧸ T) × (R ⧸ (e))`, progression closure
   of linear recurrences via companion matrices and Cayley--Hamilton, product-ring
   encoding of simultaneous recurrences, and effective logarithmic index cutoff.
-/

@[expose] public section

namespace SkolemSemiabelian

universe u

open scoped BigOperators Matrix TensorProduct

/-! ### Private Helpers for Totient Bound -/

private lemma odd_prime_pow_le_totient_sq {p a : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p)
    (ha : 1 ≤ a) : p ^ a ≤ (Nat.totient (p ^ a)) ^ 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
  rw [Nat.totient_prime_pow hp (Nat.succ_pos k)]
  have hpk : 1 ≤ p ^ k := Nat.one_le_pow k p (by omega)
  have hp_sq : p ≤ (p - 1) ^ 2 := by
    have hp1 : p = (p - 1) + 1 := by omega
    have h1 : (p - 1) ^ 2 = (p - 1) * (p - 1) := sq (p - 1)
    nlinarith
  calc p ^ (k + 1) = p ^ k * p := by rw [pow_succ]
    _ ≤ p ^ k * (p - 1) ^ 2 := Nat.mul_le_mul_left _ hp_sq
    _ ≤ (p ^ k * p ^ k) * (p - 1) ^ 2 := by
      exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ hpk)
    _ = (p ^ k * (p - 1)) ^ 2 := by ring

private lemma odd_le_totient_sq : ∀ m : ℕ, 1 ≤ m → Odd m → m ≤ (Nat.totient m) ^ 2 := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm hodd
    by_cases hm1 : m = 1
    · subst hm1; simp
    · have hm2 : 2 ≤ m := by omega
      let p := m.minFac
      have hp : Nat.Prime p := Nat.minFac_prime (by omega)
      have hpdvd : p ∣ m := Nat.minFac_dvd m
      have hp_ne2 : p ≠ 2 := by
        intro h2
        rw [h2] at hpdvd
        rcases hodd with ⟨k, hk⟩
        omega
      have hp3 : 3 ≤ p := by
        have := hp.two_le
        omega
      set a := m.factorization p
      have ha : 1 ≤ a := by
        have hne : a ≠ 0 := by
          intro h0
          have hmem : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpdvd, by omega⟩
          exact (Finsupp.mem_support_iff.mp hmem) h0
        omega
      set q := p ^ a
      set b := m / q
      have hqb : q * b = m := Nat.ordProj_mul_ordCompl_eq_self m p
      have hq_ge3 : 3 ≤ q := by
        calc 3 ≤ p := hp3
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ a := Nat.pow_le_pow_right (by omega) ha
      have hb_pos : 1 ≤ b := Nat.pos_of_ne_zero (fun hb0 => by rw [hb0, mul_zero] at hqb; omega)
      have hb_lt : b < m := by nlinarith
      have hb_odd : Odd b := by
        rcases Nat.even_or_odd b with ⟨r, hr⟩ | hbo
        · exfalso
          rcases hodd with ⟨k, hk⟩
          have h2m : m = 2 * (q * r) := by rw [← hqb, hr]; ring
          omega
        · exact hbo
      have hcop_p : Nat.Coprime p b := Nat.coprime_ordCompl hp (by omega)
      have hcop : Nat.Coprime q b := hcop_p.pow_left a
      have hq_le : q ≤ (Nat.totient q) ^ 2 := odd_prime_pow_le_totient_sq hp hp3 ha
      have hb_le : b ≤ (Nat.totient b) ^ 2 := ih b hb_lt hb_pos hb_odd
      rw [← hqb, Nat.totient_mul hcop, mul_pow]
      exact Nat.mul_le_mul hq_le hb_le

private lemma two_pow_le_two_mul_totient_sq (a : ℕ) :
    2 ^ a ≤ 2 * (Nat.totient (2 ^ a)) ^ 2 := by
  cases a with
  | zero => simp
  | succ k =>
    rw [Nat.totient_prime_pow Nat.prime_two (Nat.succ_pos k)]
    simp only [Nat.reduceSub, mul_one]
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
    calc 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, mul_comm]
      _ ≤ 2 * (2 ^ k * 2 ^ k) := Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left _ h1)
      _ = 2 * (2 ^ k) ^ 2 := by rw [sq]

private lemma nat_le_two_mul_totient_sq (m : ℕ) (hm : 1 ≤ m) :
    m ≤ 2 * (Nat.totient m) ^ 2 := by
  set q := 2 ^ m.factorization 2
  set b := m / q
  have hqb : q * b = m := Nat.ordProj_mul_ordCompl_eq_self m 2
  have hb_pos : 1 ≤ b := Nat.pos_of_ne_zero (fun hb0 => by rw [hb0, mul_zero] at hqb; omega)
  have hcop2 : Nat.Coprime 2 b := Nat.coprime_ordCompl Nat.prime_two (by omega)
  have hcop : Nat.Coprime q b := hcop2.pow_left _
  have hb_odd : Odd b := by
    rcases Nat.even_or_odd b with ⟨r, hr⟩ | hbo
    · exfalso
      have h2dvd : 2 ∣ b := ⟨r, by omega⟩
      have h1 : 2 ∣ Nat.gcd 2 b := Nat.dvd_gcd (dvd_refl 2) h2dvd
      rw [hcop2.gcd_eq_one] at h1
      omega
    · exact hbo
  have hq_le : q ≤ 2 * (Nat.totient q) ^ 2 := two_pow_le_two_mul_totient_sq (m.factorization 2)
  have hb_le : b ≤ (Nat.totient b) ^ 2 := odd_le_totient_sq b hb_pos hb_odd
  rw [← hqb, Nat.totient_mul hcop, mul_pow]
  calc q * b ≤ (2 * (Nat.totient q) ^ 2) * (Nat.totient b) ^ 2 := Nat.mul_le_mul hq_le hb_le
    _ = 2 * ((Nat.totient q) ^ 2 * (Nat.totient b) ^ 2) := by ring

/-! ### Declaration 8: Totient Bound and Nilpotent-Preserving Primary Embedding -/

/-- Lemma 7.1 and Section 7.2 (Totient root-of-unity degree bound, primary decomposition
injection, nilpotent-preserving primary Noether localization injection, and `ℤ`-torsion-free
rationalization injection). -/
theorem algebraic_specialization_totient_and_nilpotent_primary_embedding :
    (∀ m D : ℕ, 1 ≤ m → 1 ≤ D → Nat.totient m ≤ D → m ≤ 2 * D ^ 2) ∧
    (∀ {A : Type u} [CommRing A] (s : ℕ) (q : Fin s → Ideal A),
      (⨅ j : Fin s, q j) = ⊥ →
      Function.Injective (RingHom.pi fun j : Fin s => Ideal.Quotient.mk (q j))) ∧
    (∀ {A : Type u} [CommRing A] (q : Ideal A),
      q.IsPrimary →
      ∀ x y : A ⧸ q, x * y = 0 → x = 0 ∨ IsNilpotent y) ∧
    (∀ {S0 B : Type u} [CommRing S0] [CommRing B] [IsReduced S0]
        (ι : S0 →+* B),
      Function.Injective ι →
      (∀ x y : B, x * y = 0 → x = 0 ∨ IsNilpotent y) →
      (∀ s : S0, s ≠ 0 → ι s ∈ nonZeroDivisors B) ∧
      Function.Injective
        (algebraMap B (Localization (Submonoid.map ι (nonZeroDivisors S0))))) ∧
    (∀ {R : Type u} [CommRing R],
      intTorsionIdeal R = ⊥ →
      Function.Injective
        (algebraMap R (Localization (Submonoid.map (Int.castRingHom R) (nonZeroDivisors ℤ))))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro m D hm _hD hφ
    have h1 := nat_le_two_mul_totient_sq m hm
    have h2 : (Nat.totient m) ^ 2 ≤ D ^ 2 := Nat.pow_le_pow_left hφ 2
    nlinarith
  · intro A _ s q hinf
    rw [injective_iff_map_eq_zero]
    intro a ha
    have hmem : a ∈ (⨅ j : Fin s, q j) := by
      rw [Submodule.mem_iInf]
      intro j
      have hj : Ideal.Quotient.mk (q j) a = 0 := congr_fun ha j
      exact Ideal.Quotient.eq_zero_iff_mem.mp hj
    rw [hinf] at hmem
    exact Ideal.mem_bot.mp hmem
  · intro A _ q hq x y hxy
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hxy
    rcases (Ideal.isPrimary_iff.mp hq).2 hxy with ha | hb
    · left
      exact Ideal.Quotient.eq_zero_iff_mem.mpr ha
    · right
      rcases hb with ⟨n, hn⟩
      refine ⟨n, ?_⟩
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      exact hn
  · intro S0 B _ _ _ ι hι hnil
    have hmem : ∀ s : S0, s ≠ 0 → ι s ∈ nonZeroDivisors B := by
      intro s hs
      rw [mem_nonZeroDivisors_iff_left]
      intro x hx
      rw [mul_comm] at hx
      rcases hnil x (ι s) hx with rfl | ⟨n, hn⟩
      · rfl
      · exfalso
        have hsn : ι (s ^ n) = ι 0 := by rw [map_pow, map_zero]; exact hn
        have hs0 : s ^ n = 0 := hι hsn
        exact hs (IsReduced.eq_zero s ⟨n, hs0⟩)
    refine ⟨hmem, ?_⟩
    by_cases hnt : Nontrivial S0
    · apply IsLocalization.injective (M := Submonoid.map ι (nonZeroDivisors S0))
        (Localization (Submonoid.map ι (nonZeroDivisors S0)))
      intro t ht
      rcases Submonoid.mem_map.mp ht with ⟨s, hs, rfl⟩
      have hsne : s ≠ 0 := by
        intro h0
        subst h0
        have h10 : (1 : S0) * 0 = 0 := mul_zero 1
        have h1eq : (1 : S0) = 0 := (mem_nonZeroDivisors_iff_right.mp hs) 1 h10
        exact one_ne_zero h1eq
      exact hmem s hsne
    · have : Subsingleton S0 := not_nontrivial_iff_subsingleton.mp hnt
      have h10 : (1 : B) = 0 := by
        calc (1 : B) = ι 1 := (map_one ι).symm
          _ = ι 0 := congrArg ι (Subsingleton.elim 1 0)
          _ = 0 := map_zero ι
      have : Subsingleton B := subsingleton_of_zero_eq_one h10.symm
      exact Function.injective_of_subsingleton _
  · intro R _ hT
    apply IsLocalization.injective (M := Submonoid.map (Int.castRingHom R) (nonZeroDivisors ℤ))
      (Localization (Submonoid.map (Int.castRingHom R) (nonZeroDivisors ℤ)))
    intro t ht
    rcases Submonoid.mem_map.mp ht with ⟨m, hm, rfl⟩
    have hmne : m ≠ 0 := by
      intro h0
      subst h0
      have h1 : (1 : ℤ) = 0 := (mem_nonZeroDivisors_iff_right.mp hm) 1 (mul_zero 1)
      exact one_ne_zero h1
    rw [mem_nonZeroDivisors_iff_left]
    intro x hx
    have hxT : x ∈ intTorsionIdeal R := ⟨m, hmne, by simpa using hx⟩
    rw [hT] at hxT
    exact Ideal.mem_bot.mp hxT

/-! ### Declaration 9: Effective Tensor Rationality Criterion -/

/-- Corollary 7.2 (Effective tensor rationality criterion): for any `ℚ`-algebra `A` and
element `w ∈ A`, `w` lies in the image of `ℚ → A` if and only if `w ⊗ 1 - 1 ⊗ w = 0` in
`A ⊗_ℚ A`. -/
theorem tensor_rationality_criterion :
    ∀ {A : Type u} [CommRing A] [Algebra ℚ A] (w : A),
      (∃ q : ℚ, algebraMap ℚ A q = w) ↔
        (w ⊗ₜ[ℚ] (1 : A) - (1 : A) ⊗ₜ[ℚ] w = 0) := by
  intro A _ _ w
  constructor
  · rintro ⟨q, rfl⟩
    rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, sub_self]
  · intro hzero
    by_contra hnot
    have hnt : Nontrivial A := by
      by_contra hsub
      have : Subsingleton A := not_nontrivial_iff_subsingleton.mp hsub
      exact hnot ⟨0, Subsingleton.elim _ _⟩
    let S : Submodule ℚ A := Submodule.span ℚ {(1 : A)}
    have hw_not_mem : w ∉ S := by
      intro hwS
      rcases Submodule.mem_span_singleton.mp hwS with ⟨q, hq⟩
      exact hnot ⟨q, by rw [Algebra.algebraMap_eq_smul_one, hq]⟩
    let Q := A ⧸ S
    let qbar : Q := Submodule.Quotient.mk w
    have hqbar_ne : qbar ≠ 0 := by
      intro h0
      exact hw_not_mem ((Submodule.Quotient.mk_eq_zero S).mp h0)
    let ι : ℚ →ₗ[ℚ] Q := LinearMap.toSpanSingleton ℚ Q qbar
    have hker : LinearMap.ker ι = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro c hc
      rw [LinearMap.mem_ker] at hc
      change c • qbar = 0 at hc
      rcases smul_eq_zero.mp hc with rfl | h0
      · rfl
      · exact absurd h0 hqbar_ne
    obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective ι hker
    let ψ : A →ₗ[ℚ] ℚ := g.comp (Submodule.mkQ S)
    have hψ1 : ψ 1 = 0 := by
      change g (Submodule.Quotient.mk (1 : A)) = 0
      have h1S : (1 : A) ∈ S := Submodule.subset_span (Set.mem_singleton (1 : A))
      rw [(Submodule.Quotient.mk_eq_zero S).mpr h1S, map_zero]
    have hψw : ψ w = 1 := by
      change g (Submodule.Quotient.mk w) = 1
      have h1 : ι 1 = Submodule.Quotient.mk w := by simp [ι, qbar]
      rw [← h1]
      exact LinearMap.congr_fun hg 1
    let Φ : A ⊗[ℚ] A →ₗ[ℚ] A :=
      (TensorProduct.lid ℚ A).toLinearMap.comp (TensorProduct.map ψ LinearMap.id)
    have hΦ0 : Φ (w ⊗ₜ[ℚ] (1 : A) - (1 : A) ⊗ₜ[ℚ] w) = 0 := by
      rw [hzero, map_zero]
    have hΦ1 : Φ (w ⊗ₜ[ℚ] (1 : A) - (1 : A) ⊗ₜ[ℚ] w) = 1 := by
      simp [Φ, hψw, hψ1]
    rw [hΦ1] at hΦ0
    exact one_ne_zero hΦ0

/-! ### Private Helpers for Theorem 2(b) Sharpness Counterexample -/

private lemma sharpness_zero_iff {p : ℕ} [Fact p.Prime] (n : ℕ) :
    sharpnessSeq p n = 0 ↔ ∃ j : ℕ, n = p ^ j := by
  have hp : Nat.Prime p := Fact.out
  have : CharP (Polynomial (ZMod p)) p := Polynomial.charP
  have : ExpChar (Polynomial (ZMod p)) p := ExpChar.prime hp
  constructor
  · intro hn
    have hpoly : (1 + Polynomial.X : Polynomial (ZMod p)) ^ n - 1 - Polynomial.X ^ n = 0 :=
      congrArg Prod.snd hn
    have heq : (1 + Polynomial.X : Polynomial (ZMod p)) ^ n = 1 + Polynomial.X ^ n := by
      have := sub_eq_zero.mp hpoly
      rw [sub_eq_iff_eq_add] at this
      simpa [add_comm] using this
    by_cases hn0 : n = 0
    · subst hn0
      simp only [pow_zero] at heq
      have h10 : (1 : Polynomial (ZMod p)) = 0 := by
        have h := congrArg (fun f => f - 1) heq
        simpa using h.symm
      have hnt : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr hp.ne_one
      exact absurd (congrArg (fun f => f.coeff 0) h10) (by simp)
    · set j := n.factorization p
      set m := n / p ^ j
      have hjm : p ^ j * m = n := Nat.ordProj_mul_ordCompl_eq_self n p
      have hcop : Nat.Coprime p m := Nat.coprime_ordCompl hp hn0
      have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero (fun hm0 => by rw [hm0, mul_zero] at hjm; exact hn0 hjm.symm)
      by_cases hm1 : m = 1
      · refine ⟨j, ?_⟩
        rw [← hjm, hm1, mul_one]
      · exfalso
        have hm2 : 2 ≤ m := by omega
        have hpj_pos : 1 ≤ p ^ j := Nat.one_le_pow j p hp.pos
        have hpow : (1 + Polynomial.X : Polynomial (ZMod p)) ^ n =
            (1 + Polynomial.X ^ (p ^ j)) ^ m := by
          rw [← hjm, pow_mul, add_pow_char_pow, one_pow]
        rw [hpow] at heq
        have hcoeff_lhs : ((1 + Polynomial.X ^ (p ^ j) : Polynomial (ZMod p)) ^ m).coeff (p ^ j) =
            (m : ZMod p) := by
          rw [add_comm, add_pow]
          simp only [one_pow, mul_one, Polynomial.finsetSum_coeff, Polynomial.coeff_mul_natCast]
          have hterm : ∀ k ∈ Finset.range (m + 1),
              ((Polynomial.X ^ (p ^ j) : Polynomial (ZMod p)) ^ k).coeff (p ^ j) *
                ((m.choose k : ℕ) : ZMod p) =
              if k = 1 then (m : ZMod p) else 0 := by
            intro k _hk
            rw [← pow_mul, Polynomial.coeff_X_pow]
            split_ifs with h1 h2 h3
            · subst h2; simp [Nat.choose_one_right]
            · exfalso
              have : p ^ j * k = p ^ j * 1 := by rw [mul_one]; exact h1.symm
              exact h2 (Nat.eq_of_mul_eq_mul_left hpj_pos this)
            · exfalso; subst h3; rw [mul_one] at h1; exact h1 rfl
            · simp
          rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
          have h1mem : 1 ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
          simp [h1mem]
        have hcoeff_rhs : ((1 + Polynomial.X ^ n : Polynomial (ZMod p))).coeff (p ^ j) = 0 := by
          rw [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X_pow]
          have hnen : p ^ j ≠ n := by
            rw [← hjm]
            intro h
            have : p ^ j * 1 = p ^ j * m := by rw [mul_one]; exact h
            have := Nat.eq_of_mul_eq_mul_left hpj_pos this
            omega
          simp [hp.ne_zero, hnen]
        have hm0 : (m : ZMod p) = 0 := by
          rw [← hcoeff_lhs, heq, hcoeff_rhs]
        have hpdvd : p ∣ m := (ZMod.natCast_eq_zero_iff m p).mp hm0
        have hg : p ∣ Nat.gcd p m := Nat.dvd_gcd (dvd_refl p) hpdvd
        rw [hcop.gcd_eq_one] at hg
        exact hp.not_dvd_one hg
  · rintro ⟨j, rfl⟩
    change (0, (1 + Polynomial.X : Polynomial (ZMod p)) ^ (p ^ j) - 1 - Polynomial.X ^ (p ^ j)) =
      (0, 0)
    congr 1
    rw [add_pow_char_pow, one_pow]
    ring

/-! ### Declaration 10: Theorem 2(b) Sharpness Counterexample -/

/-- Theorem 2(b) (Unconditional sharpness of `ℤ`-torsion-freeness for semilinearity):
for every prime `p`, in the characteristic-zero finitely generated ring `ℤ × 𝔽_p[X]`,
the sequence `γ_n = (0, (1 + X)^n - 1 - X^n)` satisfies an order-3 linear recurrence,
has exact zero set `{p^j : j ∈ ℕ}`, contains no infinite arithmetic progression, and is
not semilinear. -/
theorem thm_2b_sharpness_Z_prod_Fp_poly :
    ∀ (p : ℕ) [Fact p.Prime],
      (∃ c : Fin 3 → ℤ × Polynomial (ZMod p), IsLinearRecurrence 3 c (sharpnessSeq p)) ∧
      zeroSet (sharpnessSeq p) = {n : ℕ | ∃ j : ℕ, n = p ^ j} ∧
      ¬ ContainsInfArithProg (zeroSet (sharpnessSeq p)) ∧
      ¬ IsSemilinear (zeroSet (sharpnessSeq p)) := by
  intro p _hp
  have hp : Nat.Prime p := Fact.out
  have hZ : zeroSet (sharpnessSeq p) = {n : ℕ | ∃ j : ℕ, n = p ^ j} := by
    ext n
    exact sharpness_zero_iff n
  have hnoAP : ¬ ContainsInfArithProg (zeroSet (sharpnessSeq p)) := by
    rintro ⟨a, h, hh, hsub⟩
    rw [hZ] at hsub
    have hk1 : a + h * (h + 1) ∈ {n : ℕ | ∃ j : ℕ, n = p ^ j} :=
      hsub ⟨h + 1, rfl⟩
    have hk2 : a + h * (h + 2) ∈ {n : ℕ | ∃ j : ℕ, n = p ^ j} :=
      hsub ⟨h + 2, rfl⟩
    rcases hk1 with ⟨j1, hj1⟩
    rcases hk2 with ⟨j2, hj2⟩
    have hdiff : p ^ j2 = p ^ j1 + h := by nlinarith
    have hlt : p ^ j1 < p ^ j2 := by omega
    have hj_lt : j1 < j2 := (Nat.pow_lt_pow_iff_right hp.one_lt).mp hlt
    have hpow_ge : p * p ^ j1 ≤ p ^ j2 := by
      calc p * p ^ j1 = p ^ (j1 + 1) := by rw [pow_succ, mul_comm]
        _ ≤ p ^ j2 := Nat.pow_le_pow_right hp.pos hj_lt
    have h2_ge : 2 * p ^ j1 ≤ p ^ j2 := by
      exact le_trans (Nat.mul_le_mul_right _ hp.two_le) hpow_ge
    have hpj1_gt : h < p ^ j1 := by nlinarith
    omega
  refine ⟨?_, hZ, hnoAP, ?_⟩
  · let X : Polynomial (ZMod p) := Polynomial.X
    let c : Fin 3 → ℤ × Polynomial (ZMod p) :=
      ![(0, X + X ^ 2), (0, -(1 + 3 * X + X ^ 2)), (0, 2 + 2 * X)]
    refine ⟨c, ?_⟩
    intro n
    simp only [Fin.sum_univ_three, sharpnessSeq, c, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.val_zero, Fin.val_one,
      Fin.val_two, add_zero]
    apply Prod.ext
    · simp
    · simp only [Prod.snd_add, Prod.snd_mul]
      change (1 + X) ^ (n + 3) - 1 - X ^ (n + 3) =
        (X + X ^ 2) * ((1 + X) ^ n - 1 - X ^ n) +
        -(1 + 3 * X + X ^ 2) * ((1 + X) ^ (n + 1) - 1 - X ^ (n + 1)) +
        (2 + 2 * X) * ((1 + X) ^ (n + 2) - 1 - X ^ (n + 2))
      ring
  · rintro ⟨L, hL⟩
    have hstep0 : ∀ q ∈ L, q.2 = 0 := by
      intro q hq
      by_contra hne
      apply hnoAP
      refine ⟨q.1, q.2, Nat.pos_of_ne_zero hne, ?_⟩
      rw [hL]
      exact Set.subset_biUnion_of_mem (u := fun q : ℕ × ℕ => arithProg q.1 q.2) hq
    have hfin : (zeroSet (sharpnessSeq p)).Finite := by
      rw [hL]
      apply Set.Finite.biUnion (List.finite_toSet L)
      intro q hq
      have hq0 : q.2 = 0 := hstep0 q hq
      have hsub : arithProg q.1 q.2 ⊆ {q.1} := by
        rintro n ⟨k, rfl⟩
        simp [hq0]
      exact (Set.finite_singleton q.1).subset hsub
    have hinf : (zeroSet (sharpnessSeq p)).Infinite := by
      rw [hZ]
      have hmono : StrictMono (fun j : ℕ => p ^ j) :=
        fun _ _ hab => Nat.pow_lt_pow_right hp.one_lt hab
      have hinj : Function.Injective (fun j : ℕ => p ^ j) := hmono.injective
      have hrange : Set.range (fun j : ℕ => p ^ j) = {n : ℕ | ∃ j : ℕ, n = p ^ j} := by
        ext n; simp [eq_comm]
      rw [← hrange]
      exact Set.infinite_range_of_injective hinj
    exact hinf hfin

/-! ### Private Helpers for Companion Matrix & Progression Closure -/

private def companionMat {R : Type u} [CommRing R] {m : ℕ} (c : Fin (m + 1) → R) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  Matrix.of fun i j =>
    if i.val + 1 < m + 1 then (if j.val = i.val + 1 then 1 else 0) else c j

private def stateVec {R : Type u} {m : ℕ} (u : ℕ → R) (n : ℕ) : Fin (m + 1) → R :=
  fun i => u (n + i.val)

private lemma companionMat_mulVec {R : Type u} [CommRing R] {m : ℕ}
    (c : Fin (m + 1) → R) (u : ℕ → R) (hu : IsLinearRecurrence (m + 1) c u) (n : ℕ) :
    companionMat c *ᵥ stateVec u n = stateVec u (n + 1) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, companionMat, Matrix.of_apply, stateVec]
  by_cases hi : i.val + 1 < m + 1
  · simp only [hi, ↓reduceIte]
    let j0 : Fin (m + 1) := ⟨i.val + 1, hi⟩
    have hsum : ∀ j : Fin (m + 1),
        (if j.val = i.val + 1 then (1 : R) else 0) * u (n + j.val) =
        if j = j0 then u (n + (i.val + 1)) else 0 := by
      intro j
      by_cases hj : j = j0
      · subst hj; simp [j0]
      · have hjv : j.val ≠ i.val + 1 := fun h => hj (Fin.ext h)
        simp [hj, hjv]
    rw [Finset.sum_congr rfl (fun j _ => hsum j), Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    congr 1; omega
  · simp only [hi, ↓reduceIte]
    have him : i.val = m := by omega
    rw [him]
    have hstep := hu n
    have hidx : n + 1 + m = n + (m + 1) := by omega
    rw [hidx, hstep]

private lemma companionMat_pow_mulVec {R : Type u} [CommRing R] {m : ℕ}
    (c : Fin (m + 1) → R) (u : ℕ → R) (hu : IsLinearRecurrence (m + 1) c u) :
    ∀ t n : ℕ, (companionMat c ^ t) *ᵥ stateVec u n = stateVec u (n + t) := by
  intro t
  induction t with
  | zero =>
    intro n
    simp
  | succ t ih =>
    intro n
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih n, companionMat_mulVec c u hu (n + t), Nat.add_assoc]

private lemma recurrence_progression_closure {R : Type u} [CommRing R]
    (d : ℕ) (c : Fin d → R) (u : ℕ → R) (a h : ℕ) (hu : IsLinearRecurrence d c u) :
    ∃ c' : Fin d → R, IsLinearRecurrence d c' (fun k => u (a + h * k)) := by
  by_cases hnt : Nontrivial R
  swap
  · have : Subsingleton R := not_nontrivial_iff_subsingleton.mp hnt
    exact ⟨c, fun _ => Subsingleton.elim _ _⟩
  cases d with
  | zero =>
    refine ⟨c, ?_⟩
    intro k
    have h0 := hu (a + h * k)
    simpa using h0
  | succ m =>
    let M : Matrix (Fin (m + 1)) (Fin (m + 1)) R := companionMat c
    let N : Matrix (Fin (m + 1)) (Fin (m + 1)) R := M ^ h
    let p : Polynomial R := N.charpoly
    have hp_monic : p.Monic := Matrix.charpoly_monic N
    have hp_deg : p.natDegree = m + 1 := by
      rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    have hch : Polynomial.aeval N p = 0 := Matrix.aeval_self_charpoly N
    have hsum : Polynomial.aeval N p = ∑ i ∈ Finset.range (m + 2), p.coeff i • N ^ i := by
      rw [Polynomial.aeval_eq_sum_range' (n := m + 2) (by rw [hp_deg]; omega)]
    rw [hsum, Finset.sum_range_succ] at hch
    have hlead : p.coeff (m + 1) = 1 := by
      rw [← hp_deg]; exact hp_monic.leadingCoeff
    rw [hlead, one_smul] at hch
    have hNd : N ^ (m + 1) = ∑ i : Fin (m + 1), (-p.coeff i.val) • N ^ i.val := by
      have hneg : N ^ (m + 1) = -∑ i ∈ Finset.range (m + 1), p.coeff i • N ^ i :=
        eq_neg_of_add_eq_zero_right hch
      rw [hneg, ← Finset.sum_neg_distrib, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [neg_smul]
    refine ⟨fun i => -p.coeff i.val, ?_⟩
    intro k
    dsimp only
    have hmv := congrArg (fun A => (A *ᵥ stateVec u (a + h * k)) ⟨0, Nat.succ_pos m⟩) hNd
    have hNpow : ∀ t : ℕ, ((N ^ t) *ᵥ stateVec u (a + h * k)) ⟨0, Nat.succ_pos m⟩ =
        u (a + h * (k + t)) := by
      intro t
      have hMt : N ^ t = M ^ (h * t) := by rw [← pow_mul]
      rw [hMt, companionMat_pow_mulVec c u hu (h * t) (a + h * k)]
      simp only [stateVec, add_zero]
      congr 1; ring
    rw [hNpow (m + 1)] at hmv
    rw [Matrix.sum_mulVec, Finset.sum_apply] at hmv
    rw [hmv]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, hNpow i.val]

/-! ### Declaration 11: Mixed-Characteristic Ring Split Injection & Log Cutoff -/

/-- Theorem 2(c) pure-algebra engine and Section 7.1 logarithmic cutoff. -/
theorem mixed_characteristic_ring_split_injection :
    (∀ {R : Type u} [CommRing R] (e : ℕ),
      1 ≤ e → (∀ r ∈ intTorsionIdeal R, (e : R) * r = 0) →
      let T := intTorsionIdeal R
      let Ie := Ideal.span {(e : R)}
      T ⊓ Ie = ⊥ ∧
      Function.Injective
        (RingHom.prod (Ideal.Quotient.mk T) (Ideal.Quotient.mk Ie)) ∧
      ∀ γ : ℕ → R,
        zeroSet γ =
          zeroSet (fun n => Ideal.Quotient.mk T (γ n)) ∩
          zeroSet (fun n => Ideal.Quotient.mk Ie (γ n))) ∧
    (∀ {R : Type u} [CommRing R] (d : ℕ) (c : Fin d → R) (u : ℕ → R) (a h : ℕ),
      IsLinearRecurrence d c u →
      ∃ c' : Fin d → R, IsLinearRecurrence d c' (fun k => u (a + h * k))) ∧
    (∀ {S : Type u} [CommRing S] (q d : ℕ) (c : Fin q → Fin d → S) (u : Fin q → ℕ → S),
      (∀ j : Fin q, IsLinearRecurrence d (c j) (u j)) →
      ∃ cProd : Fin d → (Fin q → S),
        IsLinearRecurrence d cProd (fun n j => u j n) ∧
        zeroSet (fun n j => u j n) = ⋂ j : Fin q, zeroSet (u j)) ∧
    (∀ (c C1 C2 : ℝ), 0 < c → 0 < C1 → 0 < C2 →
      ∃ K0 : ℕ, ∀ k : ℕ, c * (k : ℝ) ≤ C1 * Real.log ((k : ℝ) + 2) + C2 → k ≤ K0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R _ e he hAnn
    dsimp only
    set T := intTorsionIdeal R
    set Ie := Ideal.span {(e : R)}
    have hinf : T ⊓ Ie = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro r hr
      rcases hr with ⟨hrT, hrI⟩
      change r ∈ Ideal.span {(e : R)} at hrI
      rw [Ideal.mem_span_singleton] at hrI
      rcases hrI with ⟨s, rfl⟩
      rcases hrT with ⟨m, hm, hmr⟩
      have hsT : s ∈ T := by
        refine ⟨m * (e : ℤ), mul_ne_zero hm (by positivity), ?_⟩
        push_cast
        calc (m : R) * (e : R) * s = (m : R) * ((e : R) * s) := by ring
          _ = 0 := hmr
      exact hAnn s hsT
    have hinj : Function.Injective
        (RingHom.prod (Ideal.Quotient.mk T) (Ideal.Quotient.mk Ie)) := by
      rw [injective_iff_map_eq_zero]
      intro r hr
      have h1 : Ideal.Quotient.mk T r = 0 := congrArg Prod.fst hr
      have h2 : Ideal.Quotient.mk Ie r = 0 := congrArg Prod.snd hr
      have hrT : r ∈ T := Ideal.Quotient.eq_zero_iff_mem.mp h1
      have hrI : r ∈ Ie := Ideal.Quotient.eq_zero_iff_mem.mp h2
      have hbot : r ∈ T ⊓ Ie := ⟨hrT, hrI⟩
      rw [hinf] at hbot
      exact Ideal.mem_bot.mp hbot
    refine ⟨hinf, hinj, ?_⟩
    intro γ
    ext n
    simp only [zeroSet, Set.mem_ofPred_eq, Set.mem_inter_iff]
    constructor
    · intro h0
      rw [h0, map_zero, map_zero]
      exact ⟨rfl, rfl⟩
    · rintro ⟨h1, h2⟩
      apply hinj
      rw [map_zero]
      exact Prod.ext h1 h2
  · intro R _ d c u a h hu
    exact recurrence_progression_closure d c u a h hu
  · intro S _ q d c u hu
    refine ⟨fun i j => c j i, ?_, ?_⟩
    · intro n
      funext j
      simp only [Finset.sum_apply, Pi.mul_apply]
      exact hu j n
    · ext n
      simp only [zeroSet, Set.mem_ofPred_eq, Set.mem_iInter]
      exact ⟨fun h j => congr_fun h j, fun h => funext h⟩
  · intro c C1 C2 hc hC1 hC2
    set A : ℝ := C1 / c
    set B : ℝ := C2 / c
    have hA : 0 < A := div_pos hC1 hc
    have hB : 0 < B := div_pos hC2 hc
    let K0 : ℕ := Nat.ceil (2 * B + 2 * A * Real.log (2 * A + 2))
    refine ⟨K0, ?_⟩
    intro k hk
    have hk_div : (k : ℝ) ≤ A * Real.log ((k : ℝ) + 2) + B := by
      have hmul : c * (k : ℝ) ≤ c * (A * Real.log ((k : ℝ) + 2) + B) := by
        have h1 : c * A = C1 := mul_div_cancel₀ C1 (ne_of_gt hc)
        have h2 : c * B = C2 := mul_div_cancel₀ C2 (ne_of_gt hc)
        have hdist : c * (A * Real.log ((k : ℝ) + 2) + B) = C1 * Real.log ((k : ℝ) + 2) + C2 := by
          rw [mul_add, ← mul_assoc, h1, h2]
        linarith
      exact le_of_mul_le_mul_left hmul hc
    have hpos1 : 0 < (k : ℝ) + 2 := by positivity
    have hpos2 : 0 < 2 * A + 2 := by positivity
    have hlog_sub : Real.log ((k : ℝ) + 2) - Real.log (2 * A + 2) ≤
        ((k : ℝ) + 2) / (2 * A + 2) - 1 := by
      rw [← Real.log_div (ne_of_gt hpos1) (ne_of_gt hpos2)]
      exact Real.log_le_sub_one_of_pos (div_pos hpos1 hpos2)
    have hfrac : ((k : ℝ) + 2) / (2 * A + 2) - 1 ≤ (k : ℝ) / (2 * A) := by
      rw [div_sub_one (ne_of_gt hpos2), div_le_div_iff₀ hpos2 (by positivity : 0 < 2 * A)]
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      nlinarith
    have hlog_le : Real.log ((k : ℝ) + 2) ≤ (k : ℝ) / (2 * A) + Real.log (2 * A + 2) := by
      linarith
    have hAlog : A * Real.log ((k : ℝ) + 2) ≤ (k : ℝ) / 2 + A * Real.log (2 * A + 2) := by
      have hmul := mul_le_mul_of_nonneg_left hlog_le (le_of_lt hA)
      have hcancel : A * ((k : ℝ) / (2 * A)) = (k : ℝ) / 2 := by
        field_simp [ne_of_gt hA]
      linarith
    have hk_bound : (k : ℝ) ≤ 2 * B + 2 * A * Real.log (2 * A + 2) := by linarith
    have hk_ceil : (k : ℝ) ≤ (K0 : ℝ) := le_trans hk_bound (Nat.le_ceil _)
    exact_mod_cast hk_ceil

end SkolemSemiabelian
