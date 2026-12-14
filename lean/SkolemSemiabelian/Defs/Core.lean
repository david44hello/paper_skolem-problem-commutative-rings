/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.Ideal.IsPrimary
public import Mathlib.RingTheory.Localization.Basic

/-!
# Core Pure-Mathlib Definitions for Skolem Decidability and Semiabelian Mordell--Lang

Shared definitions for the unconditional pure-Mathlib mathematical engines and
typed external-input records:
- Integer cosets, rank bounds, full-rank sublattices, and congruence classes in `ℤ^r`
- Semilinear sets, `p`-normal sets, linear recurrences, and zero sets over commutative rings
- Univariate and multivariate restricted `p`-adic power series over `ℤ_[p]`
- Non-degenerate torus-hyperplane sums and logarithmic ratio height conventions
- Explicit counterexample sequences for sharpness in `ℤ × 𝔽_p[X]` and the scalar height boundary
- Simultaneous orbit-intersection families (affine rays and certified integral affine recursions)
-/

@[expose] public section

namespace SkolemSemiabelian

open scoped BigOperators TensorProduct

/-! ### 1. Cosets, Rank, and Congruence Classes in `ℤ^r` -/

/-- A coset `base + sub` of a subgroup of `ℤ^r`. -/
structure IntCoset (r : ℕ) where
  base : Fin r → ℤ
  sub : AddSubgroup (Fin r → ℤ)

/-- Underlying subset of `ℤ^r` for a coset `base + sub`. -/
def IntCoset.toSet {r : ℕ} (C : IntCoset r) : Set (Fin r → ℤ) :=
  {z | z - C.base ∈ C.sub}

/-- A subset of `ℤ^r` is a finite union of cosets of subgroups of `ℤ^r`. -/
def IsFiniteCosetUnion {r : ℕ} (S : Set (Fin r → ℤ)) : Prop :=
  ∃ L : List (IntCoset r), S = ⋃ C ∈ L, C.toSet

/-- A subgroup `Λ ≤ ℤ^r` has rank strictly less than `r0` if it is contained in the image
of a `ℤ`-linear map from `ℤ^d` with `d < r0`. -/
def HasRankLt {r : ℕ} (Λ : AddSubgroup (Fin r → ℤ)) (r0 : ℕ) : Prop :=
  ∃ (d : ℕ) (B : (Fin d → ℤ) →+ (Fin r → ℤ)), d < r0 ∧ ∀ x ∈ Λ, ∃ v, B v = x

/-- A subgroup `Λ ≤ ℤ^r` has full rank if it contains `d • ℤ^r` for some `d ≥ 1`. -/
def IsFullRank {r : ℕ} (Λ : AddSubgroup (Fin r → ℤ)) : Prop :=
  ∃ d : ℕ, 0 < d ∧ ∀ w : Fin r → ℤ, (fun i => (d : ℤ) * w i) ∈ Λ

/-- The congruence class `c + N ℤ^r` in `ℤ^r`. -/
def residueClass {r : ℕ} (N : ℕ) (c : Fin r → ℤ) : Set (Fin r → ℤ) :=
  {z | ∃ w : Fin r → ℤ, z = fun i => c i + (N : ℤ) * w i}

/-- Affine reparametrization `w ↦ c + N w` on `ℤ^r`. -/
def affineShiftZ {r : ℕ} (N : ℕ) (c : Fin r → ℤ) (w : Fin r → ℤ) : Fin r → ℤ :=
  fun i => c i + (N : ℤ) * w i

/-- Evaluation of an affine group map `P(z) = b + ∑ z_i • g_i` in an abelian group `G`. -/
def evalAffineGroup {G : Type*} [AddCommGroup G] {r : ℕ}
    (b : G) (g : Fin r → G) (z : Fin r → ℤ) : G :=
  b + ∑ i : Fin r, z i • g i

/-- Integer linear combination homomorphism `z ↦ ∑ z_i • g_i` into an abelian group `G`. -/
def intLinearComb {G : Type*} [AddCommGroup G] {r : ℕ} (g : Fin r → G) : (Fin r → ℤ) →+ G where
  toFun := fun z => ∑ i : Fin r, z i • g i
  map_zero' := by simp
  map_add' := fun a b => by simp [add_smul, Finset.sum_add_distrib]

/-- Extended integer linear combination homomorphism `w ↦ ∑ w_i • g_i + w_r • x`. -/
def intLinearCombExt {G : Type*} [AddCommGroup G] {r : ℕ} (g : Fin r → G) (x : G) :
    (Fin (r + 1) → ℤ) →+ G where
  toFun := fun w => (∑ i : Fin r, w i.castSucc • g i) + w (Fin.last r) • x
  map_zero' := by simp
  map_add' := fun a b => by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
    abel

/-- Real-scaled integer linear combination homomorphism `z ↦ ∑ (z_i : ℝ) • g_i` into `ℝ^d`. -/
noncomputable def intLinearCombReal {r d : ℕ} (g : Fin r → EuclideanSpace ℝ (Fin d)) :
    (Fin r → ℤ) →+ EuclideanSpace ℝ (Fin d) where
  toFun := fun z => ∑ i : Fin r, (z i : ℝ) • g i
  map_zero' := by simp
  map_add' := fun x y => by
    simp only [Pi.add_apply, Int.cast_add, add_smul, Finset.sum_add_distrib]

/-- Return set `{z ∈ ℤ^r : b + ∑ z_i • g_i ∈ X}` for a subset `X ⊆ G`. -/
def returnSet {G : Type*} [AddCommGroup G] {r : ℕ}
    (b : G) (g : Fin r → G) (X : Set G) : Set (Fin r → ℤ) :=
  {z | evalAffineGroup b g z ∈ X}

/-! ### 2. Linear Recurrences, Semilinear Sets, and `p`-Normal Sets -/

/-- Arithmetic progression `{a + h k : k ∈ ℕ}` (for `h = 0`, the singleton `{a}`). -/
def arithProg (a h : ℕ) : Set ℕ :=
  {n | ∃ k : ℕ, n = a + h * k}

/-- A subset of `ℕ` is semilinear if it is a finite union of singletons and
arithmetic progressions. -/
def IsSemilinear (S : Set ℕ) : Prop :=
  ∃ L : List (ℕ × ℕ), S = ⋃ p ∈ L, arithProg p.1 p.2

/-- A subset of `ℕ` contains an infinite arithmetic progression. -/
def ContainsInfArithProg (S : Set ℕ) : Prop :=
  ∃ a h : ℕ, 0 < h ∧ arithProg a h ⊆ S

/-- Affine shift `{a + h k : k ∈ S}` of a subset `S ⊆ ℕ`. -/
def affineShift (a h : ℕ) (S : Set ℕ) : Set ℕ :=
  (fun k => a + h * k) '' S

/-- An elementary `p`-normal building block (singletons, arithmetic progressions, and
affine shifts of `p`-power exponential-linear sets). -/
def IsPNormalTerm (p : ℕ) (S : Set ℕ) : Prop :=
  (∃ a h : ℕ, S = arithProg a h) ∨
  (∃ (a h m : ℕ) (c0 : ℚ) (c : Fin m → ℚ),
    S = affineShift a h
      {n : ℕ | ∃ k : Fin m → ℕ, (n : ℚ) = c0 + ∑ i : Fin m, c i * (p : ℚ) ^ (k i)})

/-- A `p`-normal subset of `ℕ` (finite union of elementary `p`-normal terms). -/
def IsPNormal (p : ℕ) (S : Set ℕ) : Prop :=
  ∃ L : List (Set ℕ), (∀ T ∈ L, IsPNormalTerm p T) ∧ S = ⋃ T ∈ L, T

/-- A finite union of `p`-normal sets across a finite list of primes `ps`. -/
def IsFiniteUnionPNormal (ps : List ℕ) (S : Set ℕ) : Prop :=
  ∃ L : List (ℕ × Set ℕ),
    (∀ entry ∈ L, entry.1 ∈ ps ∧ IsPNormal entry.1 entry.2) ∧
    S = ⋃ entry ∈ L, entry.2

/-- Order-`d` linear recurrence sequence over a commutative ring `R`. -/
def IsLinearRecurrence {R : Type*} [CommRing R] (d : ℕ) (c : Fin d → R) (u : ℕ → R) : Prop :=
  ∀ n : ℕ, u (n + d) = ∑ i : Fin d, c i * u (n + i.val)

/-- Zero set `{n ∈ ℕ : u n = 0}` of a sequence `u : ℕ → R`. -/
def zeroSet {R : Type*} [Zero R] (u : ℕ → R) : Set ℕ :=
  {n | u n = 0}

/-- The sharpness sequence `γ_n = (0, (1 + X)^n - 1 - X^n)` in `ℤ × 𝔽_p[X]`. -/
noncomputable def sharpnessSeq (p : ℕ) (n : ℕ) : ℤ × Polynomial (ZMod p) :=
  (0, (1 + Polynomial.X) ^ n - 1 - Polynomial.X ^ n)

/-- The `ℤ`-torsion ideal of a commutative ring `R`. -/
def intTorsionIdeal (R : Type*) [CommRing R] : Ideal R where
  carrier := {r : R | ∃ m : ℤ, m ≠ 0 ∧ (m : R) * r = 0}
  add_mem' := by
    rintro x y ⟨m₁, hm₁, hx⟩ ⟨m₂, hm₂, hy⟩
    refine ⟨m₁ * m₂, mul_ne_zero hm₁ hm₂, ?_⟩
    push_cast
    calc (m₁ : R) * (m₂ : R) * (x + y)
        = (m₂ : R) * ((m₁ : R) * x) + (m₁ : R) * ((m₂ : R) * y) := by ring
      _ = 0 := by rw [hx, hy]; ring
  zero_mem' := ⟨1, one_ne_zero, by simp⟩
  smul_mem' := by
    rintro c x ⟨m, hm, hx⟩
    refine ⟨m, hm, ?_⟩
    show (m : R) * (c * x) = 0
    calc (m : R) * (c * x) = c * ((m : R) * x) := by ring
      _ = 0 := by rw [hx, mul_zero]

/-! ### 3. Univariate and Multivariate Restricted `p`-Adic Power Series -/

/-- Evaluation of a univariate restricted `p`-adic power series `∑ a_n z^n` over `ℤ_[p]`. -/
noncomputable def evalRestricted1 {p : ℕ} [Fact p.Prime] (a : ℕ → ℤ_[p]) (z : ℤ_[p]) : ℤ_[p] :=
  ∑' n : ℕ, a n * z ^ n

/-- Evaluation of an `r`-variable restricted `p`-adic power series `∑ a_α w^α` over `ℤ_[p]`. -/
noncomputable def evalRestricted {p : ℕ} [Fact p.Prime] {r : ℕ}
    (a : (Fin r → ℕ) → ℤ_[p]) (w : Fin r → ℤ_[p]) : ℤ_[p] :=
  ∑' α : Fin r → ℕ, a α * ∏ i : Fin r, (w i) ^ (α i)

/-! ### 4. Torus Hyperplanes, Non-Degenerate Sums, and the Scalar Boundary Counterexample -/

/-- Non-degeneracy of a `k`-tuple of terms: every term is nonzero and no proper nonempty
subset sums to zero. -/
def IsNonDegenerateSum {K : Type*} [AddCommMonoid K] {k : ℕ} (q : Fin k → K) : Prop :=
  (∀ i : Fin k, q i ≠ 0) ∧
  ∀ I : Finset (Fin k), I.Nonempty → I ≠ Finset.univ → ∑ i ∈ I, q i ≠ 0

/-- Maximum absolute value `‖n‖_∞` of an integer vector `n : Fin r → ℤ` (0 when `r = 0`). -/
def intMaxAbs {r : ℕ} (n : Fin r → ℤ) : ℕ :=
  Finset.univ.sup (fun i : Fin r => (n i).natAbs)

/-- The norm-one algebraic unit `u = (3 + √5) / 2` in `ℚ(√5) ⊂ ℝ`. -/
noncomputable def normOneUnit : ℝ :=
  (3 + Real.sqrt 5) / 2

/-- Integer Lucas-type sequence `m_0 = 2, m_1 = 3, m_{n+2} = 3 m_{n+1} - m_n` satisfying
`m_n = u^n + u^{-n}`. -/
def lucasCounterInt : ℕ → ℤ
  | 0 => 2
  | 1 => 3
  | n + 2 => 3 * lucasCounterInt (n + 1) - lucasCounterInt n

/-- Nonnegative integer value `m_n = u^n + u^{-n} ∈ ℕ`. -/
def lucasCounterNat (n : ℕ) : ℕ :=
  (lucasCounterInt n).toNat

/-! ### 5. Simultaneous Orbit Intersections and First-Order Integral Affine Recursions -/

/-- An affine ray `{(base i + step i * k) : k ∈ ℕ}` in `ℕ^s`. -/
structure AffineRay (s : ℕ) where
  base : Fin s → ℕ
  step : Fin s → ℕ

/-- Underlying set of an affine ray in `ℕ^s`. -/
def AffineRay.toSet {s : ℕ} (R : AffineRay s) : Set (Fin s → ℕ) :=
  {t | ∃ k : ℕ, t = fun i => R.base i + R.step i * k}

/-- A certified first-order integral affine recursion `m_{k+1} = A m_k + B` (`A ≥ 2`, `B ∈ ℤ`,
`m_0 ∈ ℕ`) taking nonnegative integer values for all `k ∈ ℕ`. -/
structure IntegralAffineRec where
  A : ℕ
  hA : 2 ≤ A
  B : ℤ
  m0 : ℕ
  eval : ℕ → ℤ
  h0 : eval 0 = m0
  hstep : ∀ k : ℕ, eval (k + 1) = (A : ℤ) * eval k + B
  hnonneg : ∀ k : ℕ, 0 ≤ eval k

/-- Natural-number value of a certified `IntegralAffineRec`. -/
def IntegralAffineRec.evalNat (rec : IntegralAffineRec) (k : ℕ) : ℕ :=
  (rec.eval k).toNat

/-- Time parametrization for a nonconstant branch in a one-parameter simultaneous
orbit-intersection family. -/
inductive BranchTimeSpec
  | affine (a h : ℕ)
  | expRec (rec : IntegralAffineRec)

/-- Evaluates a `BranchTimeSpec` at parameter `k : ℕ`. -/
def BranchTimeSpec.eval : BranchTimeSpec → ℕ → ℕ
  | .affine a h, k => a + h * k
  | .expRec rec, k => rec.evalNat k

/-- Predicate identifying whether a `BranchTimeSpec` is genuinely exponential (`A ≥ 2` with
unbounded / strictly growing values). -/
def BranchTimeSpec.isGenuineExp : BranchTimeSpec → Prop
  | .affine _ _ => False
  | .expRec rec => (rec.A : ℤ) * (rec.m0 : ℤ) + rec.B ≠ (rec.m0 : ℤ)

/-- One-parameter orbit-intersection family for `s` branches, allowing independent
arithmetic progressions for constant branches. -/
structure OrbitFamily (s : ℕ) where
  isConst : Fin s → Bool
  nonconstSpec : Fin s → BranchTimeSpec
  constProg : Fin s → ℕ × ℕ

/-- Membership in an `OrbitFamily`: there exists a shared parameter `k : ℕ` for all
nonconstant branches, while each constant branch independently lies in its progression. -/
def OrbitFamily.toSet {s : ℕ} (F : OrbitFamily s) : Set (Fin s → ℕ) :=
  {t | ∃ k : ℕ, ∀ i : Fin s,
    if F.isConst i then t i ∈ arithProg (F.constProg i).1 (F.constProg i).2
    else t i = (F.nonconstSpec i).eval k}

/-- Complete simultaneous orbit-intersection set `{(n_1, ..., n_s) : f_1^{n_1}(x_1) = ... = f_s^{n_s}(x_s)}`. -/
def SimultaneousOrbitInter {α : Type*} {s : ℕ} (f : Fin s → α → α) (x : Fin s → α) :
    Set (Fin s → ℕ) :=
  {n | ∀ i j : Fin s, (f i)^[n i] (x i) = (f j)^[n j] (x j)}

end SkolemSemiabelian
