/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import SkolemSemiabelian.Defs.Core

/-!
# Typed External-Input Structures for Skolem Decidability and Semiabelian Mordell--Lang

Explicit, non-circular interfaces packaging the external literature black boxes cited by the
paper, keeping every original mathematical mechanism of the paper unconditionally proved in
pure Mathlib:
1. `VojtaSemiabelianInputs`: external algebraic-geometry and Diophantine primitives over a
   number field (Vojta equivariant compactification, exact semiabelian quotients,
   constructive log resolution, Kawamata--Abramovich bigness, the effective truncated Vojta
   inequality, Northcott enumeration, and relation-lattice membership).
2. `TranscendenceLiftInputs`: spreading out a finitely generated characteristic-zero
   semiabelian problem to an algebraic base with single-disk `p`-adic analytic interpolation
   and dense algebraic parameter selection.
3. `FieldSkolemInput`: effective field-level semilinearity input for linear
   recurrences over characteristic-zero fields.
4. `PositiveCharSkolemInput`: effective positive-characteristic Skolem zero-set oracle
   (Derksen / Dong--Shafrir) for a ring of positive characteristic `e > 1`.
5. `SimultaneousOrbitInput`: pairwise branch decomposition data assembling the
   unconditional affine-recursion and non-coverability engines into simultaneous
   orbit-intersection families.
-/

@[expose] public section

namespace SkolemSemiabelian

universe u

/-! ### 1. Number-Field Semiabelian System (Driving Theorems 1A and 4) -/

/-- An explicit system of semiabelian varieties over a number field (closed under exact
quotients by positive-dimensional connected stabilizers) carrying the external geometric
primitives used in the dimension-induction proofs of Theorems 1A and 4:
- decomposition of any closed subvariety into finitely many geometrically integral components;
- exact quotient drop `Φ : G idx →+ G idx'` with `ker Φ` positive-dimensional and
  `Φ⁻¹(W') = W`, `dim W' < dim W` whenever `dim Stab(W)° ≥ 1`;
- Vojta + Northcott height-bound drop `Z_W ⊂neq W` (`dim Z_W < dim W`) plus finite
  enumerated set `E_W` whenever `dim Stab(W)° = 0`. -/
structure VojtaSemiabelianInputs where
  /-- Index type for semiabelian varieties in the quotient-closed family. -/
  Idx : Type u
  /-- Ambient group of rational/geometric points on each semiabelian variety. -/
  G : Idx → Type u
  [grp : ∀ idx, AddCommGroup (G idx)]
  /-- Distinguished `S`-integral (or subgroup-generated) point subset on each variety. -/
  IntPts : ∀ idx, Set (G idx)
  /-- Closed subvarieties of `G idx`. -/
  Subvar : Idx → Type u
  carrier : ∀ {idx}, Subvar idx → Set (G idx)
  dim : ∀ {idx}, Subvar idx → ℕ
  isIntegral : ∀ {idx}, Subvar idx → Prop
  hasPosStab : ∀ {idx}, Subvar idx → Prop
  /-- Positive-dimensional connected algebraic subgroups of `G idx`. -/
  PosSubgroup : Idx → Type u
  subgrpCarrier : ∀ {idx}, PosSubgroup idx → AddSubgroup (G idx)
  /-- Decomposition into finitely many geometrically integral components of dimension `≤ dim X`. -/
  components : ∀ {idx}, Subvar idx → List (Subvar idx)
  components_cover : ∀ {idx} (X : Subvar idx),
    carrier X = ⋃ W ∈ components X, carrier W
  components_integral : ∀ {idx} (X : Subvar idx),
    ∀ W ∈ components X, isIntegral W ∧ dim W ≤ dim X
  /-- Zero-dimensional geometrically integral subvarieties are singletons. -/
  dim_zero_singleton : ∀ {idx} (W : Subvar idx),
    isIntegral W → dim W = 0 → ∃ x0 : G idx, carrier W = {x0}
  /-- Exact semiabelian quotient drop (Lemma 2.2) when `dim Stab(W)° ≥ 1`:
  produces `idx'`, a surjective homomorphism `Φ : G idx →+ G idx'` with positive-dimensional
  connected kernel `H = ker Φ`, and `W'` of strictly smaller dimension with `Φ⁻¹(W') = W`. -/
  quotientDrop : ∀ {idx} (W : Subvar idx),
    isIntegral W → 1 ≤ dim W → hasPosStab W →
    ∃ (idx' : Idx) (Φ : G idx →+ G idx') (H : PosSubgroup idx) (W' : Subvar idx'),
      Function.Surjective Φ ∧
      (∀ g, g ∈ subgrpCarrier H ↔ Φ g = 0) ∧
      (∀ g ∈ IntPts idx, Φ g ∈ IntPts idx') ∧
      (∀ H' : PosSubgroup idx', ∃ Hpull : PosSubgroup idx,
        ∀ g, g ∈ subgrpCarrier Hpull ↔ Φ g ∈ subgrpCarrier H') ∧
      dim W' < dim W ∧
      (∀ g, g ∈ carrier W ↔ Φ g ∈ carrier W')
  /-- Vojta + Northcott drop (Proposition 3.1) when `dim Stab(W)° = 0`:
  produces a proper closed `Z_W` with `dim Z_W < dim W` and a finite subset `E_W` capturing
  all `IntPts` points of `W \ Z_W`. -/
  vojtaDrop : ∀ {idx} (W : Subvar idx),
    isIntegral W → 1 ≤ dim W → ¬ hasPosStab W →
    ∃ (Z_W : Subvar idx) (E_W : Finset (G idx)),
      dim Z_W < dim W ∧
      carrier Z_W ⊆ carrier W ∧
      ∀ x ∈ carrier W, x ∈ IntPts idx → x ∉ carrier Z_W → x ∈ E_W
  /-- Relation-lattice membership on singletons (Lemma 4.1, whose core Minkowski--Hadamard
  box and Bézout/gcd membership reduction are proved unconditionally in `MinkowskiHadamard`). -/
  singletonCoset : ∀ {idx} {r : ℕ} (b : G idx) (g : Fin r → G idx) (x0 : G idx),
    IsFiniteCosetUnion (returnSet b g {x0})

attribute [instance] VojtaSemiabelianInputs.grp

/-- Predicate that a closed subvariety `X` contains no translate `a + H` of a
positive-dimensional connected algebraic subgroup in `sys`. -/
def VojtaSemiabelianInputs.HasNoPosTranslate (sys : VojtaSemiabelianInputs.{u})
    {idx : sys.Idx} (X : sys.Subvar idx) : Prop :=
  ∀ (a : sys.G idx) (H : sys.PosSubgroup idx),
    ¬ (∀ h ∈ sys.subgrpCarrier H, a + h ∈ sys.carrier X)

/-- A translate `a + H` of a positive-dimensional connected subgroup inside `sys`. -/
structure PosTranslate (sys : VojtaSemiabelianInputs.{u}) (idx : sys.Idx) where
  base : sys.G idx
  subgrp : sys.PosSubgroup idx

/-- Underlying subset of `sys.G idx` for a positive-dimensional translate `a + H`. -/
def PosTranslate.toSet {sys : VojtaSemiabelianInputs.{u}} {idx : sys.Idx}
    (T : PosTranslate sys idx) : Set (sys.G idx) :=
  {g | ∃ h ∈ sys.subgrpCarrier T.subgrp, g = T.base + h}

/-! ### 2. Transcendence-Degree Lift Inputs (Driving Theorem 1) -/

/-- Spreading-out and single-disk `p`-adic specialization data for a return set
`R ⊆ ℤ^r` over a finitely generated field of characteristic zero (Section 5).
Combined with our unconditional single-disk Strassmann vanishing and certificate-soundness
theorems, this drives the strong induction on rank `r` for Theorem 1. -/
structure TranscendenceLiftInputs where
  /-- Return set at rank `r` over the ambient finitely generated field `F`. -/
  Target : ℕ → Type u
  returnOf : ∀ {r : ℕ}, Target r → Set (Fin r → ℤ)
  /-- Affine pullback of a target along `v ↦ c + N (u + B v)` from rank `d` to rank `r`. -/
  pullback : ∀ {r d : ℕ}, Target r → (Fin r → ℤ) → ((Fin d → ℤ) →+ (Fin r → ℤ)) → Target d
  pullback_spec : ∀ {r d : ℕ} (T : Target r) (base : Fin r → ℤ)
      (B : (Fin d → ℤ) →+ (Fin r → ℤ)) (v : Fin d → ℤ),
    v ∈ returnOf (pullback T base B) ↔ (fun i => base i + B v i) ∈ returnOf T
  /-- Base case `r = 0`: return set in `ℤ^0` is a finite union of cosets. -/
  rank_zero : ∀ (T : Target 0), IsFiniteCosetUnion (returnOf T)
  /-- Single-disk specialization existence (Proposition 5.1): for every `r ≥ 1` and target `T`,
  there exist modulus `N ≥ 1` and a number-field specialization `R_s ⊇ returnOf T`
  (itself a finite union of cosets by Theorem 1A) such that on every residue class
  `c + N ℤ^r`, either `c + N ℤ^r ⊆ returnOf T` (Certificate 1) or the specialized
  residue fiber `W_{s,c}` is a finite union of cosets each of rank strictly less than `r`
  (Certificate 2). -/
  exists_cert_modulus : ∀ {r : ℕ}, 1 ≤ r → ∀ (T : Target r),
    ∃ (N : ℕ) (R_s : Set (Fin r → ℤ)),
      1 ≤ N ∧
      returnOf T ⊆ R_s ∧
      ∀ c : Fin r → ℤ,
        (∀ i, 0 ≤ c i ∧ c i < N) →
        residueClass N c ⊆ returnOf T ∨
        ∃ L : List (IntCoset r),
          {w : Fin r → ℤ | affineShiftZ N c w ∈ R_s} = (⋃ C ∈ L, C.toSet) ∧
          ∀ C ∈ L, HasRankLt C.sub r

/-! ### 3. Torsion-Free Skolem Field Engine Input (Driving Theorem 2(a)) -/

/-- External field-level Jordan/specialization reduction data for Theorem 2(a):
given a linear recurrence over a `ℚ`-algebra `A` after primary Noether embedding into
finite-dimensional algebras over rational function fields `F_j`, splitting into residue
classes and applying the logarithmic ratio bound produces a finite union of singletons
and arithmetic progressions. -/
structure FieldSkolemInput (F : Type u) [Field F] where
  /-- Exact semilinearity of the zero set of every linear recurrence over `F`. -/
  recurrence_semilinear :
    ∀ {d : ℕ} (c : Fin d → F) (u : ℕ → F),
      IsLinearRecurrence d c u → IsSemilinear (zeroSet u)

/-! ### 4. Positive-Characteristic Skolem Oracle (Derksen / Dong--Shafrir, Driving Theorem 2(c)) -/

/-- External positive-characteristic Skolem oracle (Derksen 2007 / Dong--Shafrir 2026)
for a commutative ring `R_e` of positive characteristic `e > 1` whose prime divisors lie in `ps`. -/
structure PositiveCharSkolemInput (R_e : Type u) [CommRing R_e] (e : ℕ) where
  he : 1 < e
  char_ann : (e : R_e) = 0
  primes : List ℕ
  primes_dvd : ∀ p ∈ primes, Nat.Prime p ∧ p ∣ e
  /-- Every linear recurrence sequence over `R_e` has a zero set equal to a finite union of
  `p`-normal sets for primes `p ∈ primes`, with decidable emptiness. -/
  zeroSet_pNormal :
    ∀ {d : ℕ} (c : Fin d → R_e) (u : ℕ → R_e),
      IsLinearRecurrence d c u → IsFiniteUnionPNormal primes (zeroSet u)

/-! ### 5. Simultaneous Orbit-Intersection Reduction Input (Driving Theorem 3(a)--(b)) -/

/-- Pairwise normalized orbit-intersection output between a reference nonconstant branch
and each partner branch, summarizing the reduction of Section 8.1--8.4 (whose core
semiabelian torsion split, rational-function integrality, degree-forcing, and affine-recursion
dichotomies are proved unconditionally in `SimultaneousAndBoundary`). -/
structure SimultaneousOrbitInput {α : Type u} {s : ℕ} (f : Fin s → α → α) (x : Fin s → α) where
  isolated : Finset (Fin s → ℕ)
  families : List (OrbitFamily s)
  cover : SimultaneousOrbitInter f x = (↑isolated : Set (Fin s → ℕ)) ∪ ⋃ F ∈ families, F.toSet
  nonconst_injective : ∀ (F : OrbitFamily s), F ∈ families →
    ∀ i : Fin s, F.isConst i = false → Function.Injective (fun k => (F.nonconstSpec i).eval k)
  /-- Each family carrying a genuinely exponential partner spec pairs a genuinely exponential
  branch (`A * m0 + B ≠ m0`) with a positive-step affine reference branch. -/
  exp_branch_paired : ∀ (F : OrbitFamily s), F ∈ families →
    (∃ i : Fin s, F.isConst i = false ∧ (F.nonconstSpec i).isGenuineExp) →
    ∃ (iRef iExp : Fin s) (aRef hRef : ℕ) (rec : IntegralAffineRec),
      F.isConst iRef = false ∧ F.isConst iExp = false ∧
      F.nonconstSpec iRef = .affine aRef hRef ∧ 1 ≤ hRef ∧
      F.nonconstSpec iExp = .expRec rec ∧
      (rec.A : ℤ) * (rec.m0 : ℤ) + rec.B ≠ (rec.m0 : ℤ) ∧
      ∀ k : ℕ, ∃ t ∈ F.toSet, t iRef = aRef + hRef * k ∧ t iExp = rec.evalNat k

end SkolemSemiabelian
