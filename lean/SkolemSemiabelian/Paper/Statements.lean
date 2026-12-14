/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import SkolemSemiabelian.Defs.Core
public import SkolemSemiabelian.Defs.Inputs
public import SkolemSemiabelian.Lattice.MinkowskiHadamard
public import SkolemSemiabelian.Lift.PadicMahlerLift
public import SkolemSemiabelian.Torus.HyperplaneBounds
public import SkolemSemiabelian.Skolem.RingReduction
public import SkolemSemiabelian.Orbits.SimultaneousAndBoundary
public import SkolemSemiabelian.Paper.HeadlineCore

/-!
# Public Statements Assembly for Skolem Decidability and Semiabelian Mordell--Lang

Re-exports and assembles all 21 supporting declarations of `SkolemSemiabelian`
(separate from the standalone compared theorem in `RegistryChallenge.lean`):
- 13 unconditional pure-Mathlib mathematical engines (including unconditional
  Theorem 2(b) and the Theorem 3(c) norm-one unit counterexample plus final
  inequality step from the two logarithmic estimates);
- 2 unconditional non-vacuity consistency witnesses (`nv_*`);
- 6 non-circular headline theorem deductions (`thm_1A`, `thm_1`, `thm_2a`, `thm_2c`,
  `thm_3ab`, `thm_4`).
-/

@[expose] public section

namespace SkolemSemiabelian

universe u

open scoped BigOperators Matrix TensorProduct

/-! ### Part 1: Unconditional Pure-Mathlib Mathematical Engines (Re-exports of Decls 1--7) -/
/- Note: Decls 8--13 are directly exported under their public names by
   `SkolemSemiabelian.Skolem.RingReduction` and
   `SkolemSemiabelian.Orbits.SimultaneousAndBoundary`. -/

/-- Appendix A, Steps 1--2 (Neron--Tate telescoping, certified positive height floor, and
two-prime formal-group torsion injection). -/
theorem neron_tate_telescoping_and_two_prime_torsion :
    (∀ {A : Type u} [AddCommGroup A] (h : A → ℝ) (C_dup : ℝ),
      0 ≤ C_dup → (∀ P : A, |h ((2 : ℕ) • P) - 4 * h P| ≤ C_dup) →
      ∀ P : A, ∃ hHat : ℝ,
        Filter.Tendsto (fun n : ℕ => ((4 : ℝ)⁻¹) ^ n * h ((2 ^ n : ℕ) • P))
          Filter.atTop (nhds hHat) ∧
        |hHat - h P| ≤ C_dup / 3 ∧
        ∀ n : ℕ, |hHat - ((4 : ℝ)⁻¹) ^ n * h ((2 ^ n : ℕ) • P)| ≤ (C_dup / 3) / (4 : ℝ) ^ n) ∧
    (∀ (hHat h2n C_NT : ℝ) (n : ℕ) (q : ℚ),
      |hHat - ((4 : ℝ)⁻¹) ^ n * h2n| ≤ C_NT / (4 : ℝ) ^ n →
      0 < (q : ℝ) →
      (q : ℝ) ≤ ((4 : ℝ)⁻¹) ^ n * h2n - C_NT / (4 : ℝ) ^ n →
      (q : ℝ) ≤ hHat ∧ 0 < hHat) ∧
    (∀ {G H1 H2 : Type u} [AddCommGroup G] [AddCommGroup H1] [AddCommGroup H2]
        [Fintype H1] [Fintype H2]
        (φ1 : G →+ H1) (φ2 : G →+ H2) (p1 p2 : ℕ),
      Nat.Prime p1 → Nat.Prime p2 → p1 ≠ p2 →
      (∀ g : G, (∃ m : ℕ, 0 < m ∧ m • g = 0) → φ1 g = 0 → ∃ k : ℕ, (p1 ^ k) • g = 0) →
      (∀ g : G, (∃ m : ℕ, 0 < m ∧ m • g = 0) → φ2 g = 0 → ∃ k : ℕ, (p2 ^ k) • g = 0) →
      (∀ g1 g2 : G,
        (∃ m : ℕ, 0 < m ∧ m • g1 = 0) → (∃ m : ℕ, 0 < m ∧ m • g2 = 0) →
        φ1 g1 = φ1 g2 → φ2 g1 = φ2 g2 → g1 = g2) ∧
      (∀ S : Finset G, (∀ g ∈ S, ∃ m : ℕ, 0 < m ∧ m • g = 0) →
        S.card ≤ Fintype.card H1 * Fintype.card H2)) :=
  neron_tate_telescoping_and_two_prime_torsion_impl

/-- Appendix A, Steps 3--4 and Lemma 4.1(b) (Minkowski--Hadamard relation-lattice generating
box, Bézout membership reduction, and archimedean Cauchy--Schwarz unit-lattice floor). -/
theorem minkowski_hadamard_relation_lattice_box :
    (∀ (d : ℕ) (M : Matrix (Fin d) (Fin d) ℝ),
      |M.det| ≤ ∏ i : Fin d, ‖(WithLp.equiv 2 (Fin d → ℝ)).symm (M i)‖) ∧
    (∀ (d : ℕ) (B : Matrix (Fin d) (Fin d) ℝ) (c0 : ℝ),
      1 ≤ d → B.det ≠ 0 → 0 < c0 →
      (∀ v : Fin d → ℤ, v ≠ 0 →
        c0 ≤ ‖(WithLp.equiv 2 (Fin d → ℝ)).symm (B.mulVec (fun i => (v i : ℝ)))‖ ^ 2) →
      (c0 / (d : ℝ)) ^ ((d : ℝ) / 2) ≤ |B.det|) ∧
    (∀ (r d : ℕ) (c0 H_A : ℝ) (g : Fin r → EuclideanSpace ℝ (Fin d)),
      1 ≤ r → d ≤ r → 0 < c0 → c0 ≤ 1 → 1 ≤ H_A →
      (∀ i : Fin r, ‖g i‖ ^ 2 ≤ H_A) →
      (∀ z : Fin r → ℤ, (∑ i : Fin r, (z i : ℝ) • g i) ≠ 0 →
        c0 ≤ ‖∑ i : Fin r, (z i : ℝ) • g i‖ ^ 2) →
      (∃ I : Fin d ↪ Fin r, LinearIndependent ℝ (fun s : Fin d => g (I s))) →
      let ρ := intLinearCombReal g
      let B_free : ℕ := Nat.ceil ((r : ℝ) * (((r : ℝ) * H_A / c0) ^ ((r : ℝ) / 2)))
      ρ.ker = AddSubgroup.closure
        {w : Fin r → ℤ | w ∈ ρ.ker ∧ ∀ i : Fin r, (w i).natAbs ≤ B_free}) ∧
    (∀ {G : Type u} [AddCommGroup G] (r : ℕ) (g : Fin r → G) (x : G),
      let ρ := intLinearComb g
      let ρExt := intLinearCombExt g x
      ((∃ v0 : Fin r → ℤ, ρ v0 = x) ↔ (∃ w ∈ ρExt.ker, w (Fin.last r) = -1)) ∧
      (∀ v0 : Fin r → ℤ, ρ v0 = x → {v : Fin r → ℤ | ρ v = x} = {v | v - v0 ∈ ρ.ker})) ∧
    (∀ (r_inf : ℕ) (D : ℝ) (n_v L_v : Fin r_inf → ℝ),
      1 ≤ r_inf → 0 < D →
      2 * D ≤ ∑ v : Fin r_inf, |n_v v * L_v v| →
      4 * D ^ 2 / (r_inf : ℝ) ≤ ∑ v : Fin r_inf, (n_v v * L_v v) ^ 2) :=
  minkowski_hadamard_relation_lattice_box_impl

/-- Section 5.2, Proposition 5.1 (Legendre--Mahler `p`-adic valuation lower bound). -/
theorem padic_legendre_mahler_valuation_bound :
    ∀ (p : ℕ) [Fact p.Prime], 2 < p → ∀ (r : ℕ) (j : Fin r → ℕ),
      (∀ i : Fin r, (p - 1) * padicValNat p (j i).factorial ≤ j i) ∧
      ((∑ i : Fin r, j i : ℕ) : ℚ) * (1 - 1 / ((p : ℚ) - 1)) ≤
        ((∑ i : Fin r, j i : ℕ) : ℚ) - ∑ i : Fin r, (padicValNat p (j i).factorial : ℚ) ∧
      ((∑ i : Fin r, j i : ℕ) : ℚ) / 2 ≤
        ((∑ i : Fin r, j i : ℕ) : ℚ) * (1 - 1 / ((p : ℚ) - 1)) :=
  padic_legendre_mahler_valuation_bound_impl

/-- Section 5.2, Proposition 5.1 (Univariate and multivariate Strassmann vanishing on
full-rank cosets in `ℤ^r`). -/
theorem multivariate_strassmann_full_rank_coset_vanishing :
    (∀ (p : ℕ) [Fact p.Prime] (a : ℕ → ℤ_[p]),
      Filter.Tendsto a Filter.atTop (nhds 0) →
      (∃ k : ℕ, a k ≠ 0) →
      {z : ℤ_[p] | evalRestricted1 a z = 0}.Finite) ∧
    (∀ (p : ℕ) [Fact p.Prime] (r : ℕ) (a : (Fin r → ℕ) → ℤ_[p])
        (w0 : Fin r → ℤ) (Λ : AddSubgroup (Fin r → ℤ)),
      Filter.Tendsto (fun α : Fin r → ℕ => ‖a α‖) Filter.cofinite (nhds 0) →
      IsFullRank Λ →
      (∀ w : Fin r → ℤ, w - w0 ∈ Λ → evalRestricted a (fun i => (w i : ℤ_[p])) = 0) →
      (∀ α : Fin r → ℕ, a α = 0) ∧ (∀ w : Fin r → ℤ_[p], evalRestricted a w = 0)) :=
  multivariate_strassmann_full_rank_coset_vanishing_impl

/-- Sections 5.1--5.2 (Soundness and mutual exhaustion of parallel whole-class and
rank-reduction certificates). -/
theorem parallel_certificate_soundness_and_rank_drop :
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
      ∀ C ∈ L, ¬ IsFullRank C.sub) :=
  parallel_certificate_soundness_and_rank_drop_impl

/-- Lemma 6.1 and Theorem 4(b) (Stabilizer exclusion on torus hyperplanes and degeneracy
of positive-dimensional torus translates via Dedekind--Artin character independence). -/
theorem torus_hyperplane_stabilizer_exclusion_and_translate_degeneracy :
    ∀ {K : Type u} [Field K] {H : Type u} [CommGroup H] (k : ℕ) (hk : 3 ≤ k),
      ∀ (χ : Fin k → H →* Kˣ) (a : Fin k → K),
        χ ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hk⟩ = 1 →
        (∃ i : Fin k, χ i ≠ 1) →
        (∀ i : Fin k, a i ≠ 0) →
        (∀ h : H, ∑ i : Fin k, a i * (χ i h : K) = 0) →
        ∃ I : Finset (Fin k), I.Nonempty ∧ I ≠ Finset.univ ∧
          (∀ h : H, ∑ i ∈ I, a i * (χ i h : K) = 0) ∧
          (∀ h : H, ¬ IsNonDegenerateSum (fun i : Fin k => a i * (χ i h : K))) :=
  torus_hyperplane_stabilizer_exclusion_and_translate_degeneracy_impl

/-- Proposition 3.1 (Steps 3 and 5), Proposition 6.2 (place-set enlargement), and
Theorem 6.3 (effective logarithmic ratio bound for multi-index polynomial-exponential
equations). -/
theorem vojta_height_algebra_and_log_ratio_bound :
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
              hRatio i j n ≤ (C1' : ℝ) * Real.log ((intMaxAbs n : ℝ) + 2) + (C2' : ℝ)) :=
  vojta_height_algebra_and_log_ratio_bound_impl

/-! ### Part 2: Non-Vacuity Consistency Witnesses -/

/-- Concrete non-vacuity witness demonstrating that `VojtaSemiabelianInputs` and
`TranscendenceLiftInputs` are genuinely inhabited without circularity. -/
theorem nv_vojta_semiabelian_inputs :
    Nonempty VojtaSemiabelianInputs.{0} ∧ Nonempty TranscendenceLiftInputs.{0} :=
  nv_vojta_semiabelian_inputs_impl

/-- Concrete non-vacuity witness demonstrating that `PositiveCharSkolemInput (ZMod 2) 2`
is genuinely inhabited via ultimate periodicity of linear recurrences over finite rings. -/
theorem nv_positive_char_skolem_input :
    Nonempty (PositiveCharSkolemInput (ZMod 2) 2) :=
  nv_positive_char_skolem_input_impl

/-! ### Part 3: Six Headline Main-Theorem Deductions -/

/-- Theorem 1A (Number-field effective semiabelian Mordell--Lang). -/
theorem thm_1A_number_field_semiabelian_mordell_lang
    (sys : VojtaSemiabelianInputs.{u}) (idx : sys.Idx) (X : sys.Subvar idx)
    (r : ℕ) (b : sys.G idx) (g : Fin r → sys.G idx)
    (hInt : ∀ z : Fin r → ℤ, evalAffineGroup b g z ∈ sys.IntPts idx) :
    IsFiniteCosetUnion (returnSet b g (sys.carrier X)) :=
  thm_1A_number_field_semiabelian_mordell_lang_impl sys idx X r b g hInt

/-- Theorem 1 (Unrestricted effective semiabelian Mordell--Lang over arbitrary finitely
generated fields of characteristic zero). -/
theorem thm_1_unrestricted_semiabelian_mordell_lang
    (lift : TranscendenceLiftInputs.{u}) (r : ℕ) (T : lift.Target r) :
    IsFiniteCosetUnion (lift.returnOf T) :=
  thm_1_unrestricted_semiabelian_mordell_lang_impl lift r T

/-- Theorem 2(a) (Effective Skolem--Mahler--Lech over `ℤ`-torsion-free finitely generated
rings and nonreduced `ℚ`-algebras). -/
theorem thm_2a_skolem_mahler_lech_torsion_free
    {R : Type u} [CommRing R] (s : ℕ)
    (F : Fin s → Type u) [∀ j, Field (F j)]
    (E : Fin s → Type u) [∀ j, CommRing (E j)] [∀ j, Algebra (F j) (E j)]
    (m : Fin s → ℕ) (eBasis : ∀ j, Module.Basis (Fin (m j)) (F j) (E j))
    (hField : ∀ j, FieldSkolemInput (F j))
    (ι : R →+* ∀ j : Fin s, E j) (hι : Function.Injective ι)
    {d : ℕ} (c : Fin d → R) (u : ℕ → R) (hu : IsLinearRecurrence d c u) :
    IsSemilinear (zeroSet u) :=
  thm_2a_skolem_mahler_lech_torsion_free_impl s F E m eBasis hField ι hι c u hu

private lemma affineShift_isPNormalTerm {p : ℕ} (a h : ℕ) {T : Set ℕ}
    (hT : IsPNormalTerm p T) : IsPNormalTerm p (affineShift a h T) := by
  rcases hT with ⟨a', h', rfl⟩ | ⟨a', h', m, c0, c, rfl⟩
  · refine Or.inl ⟨a + h * a', h * h', ?_⟩
    ext n
    simp only [affineShift, arithProg, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
      exact ⟨k, by ring⟩
    · rintro ⟨k, rfl⟩
      exact ⟨a' + h' * k, ⟨k, rfl⟩, by ring⟩
  · refine Or.inr ⟨a + h * a', h * h', m, c0, c, ?_⟩
    ext n
    simp only [affineShift, Set.mem_image]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, by ring⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨a' + h' * x, ⟨x, hx, rfl⟩, by ring⟩

private lemma affineShift_isPNormal {p : ℕ} (a h : ℕ) {S : Set ℕ}
    (hS : IsPNormal p S) : IsPNormal p (affineShift a h S) := by
  obtain ⟨L, hL, rfl⟩ := hS
  refine ⟨L.map (affineShift a h), ?_, ?_⟩
  · intro T hT
    rw [List.mem_map] at hT
    obtain ⟨T0, hT0, rfl⟩ := hT
    exact affineShift_isPNormalTerm a h (hL T0 hT0)
  · ext n
    simp only [affineShift, Set.mem_image, Set.mem_iUnion]
    constructor
    · rintro ⟨x, ⟨T, hTL, hxT⟩, rfl⟩
      exact ⟨affineShift a h T, List.mem_map.mpr ⟨T, hTL, rfl⟩, x, hxT, rfl⟩
    · rintro ⟨T', hT'map, hnT'⟩
      obtain ⟨T, hTL, rfl⟩ := List.mem_map.mp hT'map
      obtain ⟨x, hxT, rfl⟩ := hnT'
      exact ⟨x, ⟨T, hTL, hxT⟩, rfl⟩

private lemma affineShift_isFiniteUnionPNormal {ps : List ℕ} (a h : ℕ) {S : Set ℕ}
    (hS : IsFiniteUnionPNormal ps S) : IsFiniteUnionPNormal ps (affineShift a h S) := by
  obtain ⟨L, hL, rfl⟩ := hS
  refine ⟨L.map (fun e => (e.1, affineShift a h e.2)), ?_, ?_⟩
  · intro entry hentry
    rw [List.mem_map] at hentry
    obtain ⟨e0, he0, rfl⟩ := hentry
    exact ⟨(hL e0 he0).1, affineShift_isPNormal a h (hL e0 he0).2⟩
  · ext n
    simp only [affineShift, Set.mem_image, Set.mem_iUnion]
    constructor
    · rintro ⟨x, ⟨e, heL, hx⟩, rfl⟩
      exact ⟨(e.1, affineShift a h e.2), List.mem_map.mpr ⟨e, heL, rfl⟩, x, hx, rfl⟩
    · rintro ⟨e', he'map, hne'⟩
      obtain ⟨e, heL, rfl⟩ := List.mem_map.mp he'map
      obtain ⟨x, hx, rfl⟩ := hne'
      exact ⟨x, ⟨e, heL, hx⟩, rfl⟩

private lemma isFiniteUnionPNormal_empty {ps : List ℕ} : IsFiniteUnionPNormal ps (∅ : Set ℕ) :=
  ⟨[], by simp, by simp⟩

private lemma isFiniteUnionPNormal_union {ps : List ℕ} {S T : Set ℕ}
    (hS : IsFiniteUnionPNormal ps S) (hT : IsFiniteUnionPNormal ps T) :
    IsFiniteUnionPNormal ps (S ∪ T) := by
  obtain ⟨L1, hL1, rfl⟩ := hS
  obtain ⟨L2, hL2, rfl⟩ := hT
  refine ⟨L1 ++ L2, ?_, ?_⟩
  · intro entry hentry
    rw [List.mem_append] at hentry
    rcases hentry with h | h
    · exact hL1 entry h
    · exact hL2 entry h
  · ext n
    simp [List.mem_append, or_and_right, exists_or]

/-- Theorem 2(c) (All-ring decidability and zero-set structure of the Skolem Problem across
arbitrary characteristic). -/
theorem thm_2c_all_ring_skolem_decidability
    {R : Type u} [CommRing R] (e : ℕ) (he : 1 ≤ e)
    (hAnn : ∀ r ∈ intTorsionIdeal R, (e : R) * r = 0)
    {d : ℕ} (c : Fin d → R) (u : ℕ → R) (hu : IsLinearRecurrence d c u)
    (hChar0 : IsSemilinear (zeroSet (fun n => Ideal.Quotient.mk (intTorsionIdeal R) (u n)))) :
    (e = 1 → IsSemilinear (zeroSet u)) ∧
    (∀ hDS : PositiveCharSkolemInput (R ⧸ Ideal.span {(e : R)}) e,
      IsFiniteUnionPNormal hDS.primes (zeroSet u)) := by
  have hsplit := (mixed_characteristic_ring_split_injection.1 e he hAnn).2.2 u
  let πe := Ideal.Quotient.mk (Ideal.span {(e : R)})
  constructor
  · intro he1
    subst he1
    have hall : zeroSet (fun n => πe (u n)) = Set.univ := by
      ext n
      simp only [zeroSet, Set.mem_ofPred_eq, Set.mem_univ, iff_true, πe]
      rw [Ideal.Quotient.eq_zero_iff_mem]
      have htop : Ideal.span {(1 : R)} = ⊤ := Ideal.span_singleton_one
      simp [htop]
    rw [hsplit, hall, Set.inter_univ]
    exact hChar0
  · intro hDS
    have hue_rec : IsLinearRecurrence d (fun i => πe (c i)) (fun n => πe (u n)) := by
      intro n
      have h := congrArg πe (hu n)
      simpa [map_sum, map_mul] using h
    obtain ⟨L, hL⟩ := hChar0
    rw [hsplit, hL]
    have hdist : (⋃ p ∈ L, arithProg p.1 p.2) ∩ zeroSet (fun n => πe (u n)) =
        ⋃ p ∈ L, (arithProg p.1 p.2 ∩ zeroSet (fun n => πe (u n))) := by
      ext n
      simp only [Set.mem_inter_iff, Set.mem_iUnion]
      constructor
      · rintro ⟨⟨p, hp, hnp⟩, h0⟩; exact ⟨p, hp, hnp, h0⟩
      · rintro ⟨p, hp, hnp, h0⟩; exact ⟨⟨p, hp, hnp⟩, h0⟩
    rw [hdist]
    clear hL hdist hsplit
    induction L with
    | nil => simpa using isFiniteUnionPNormal_empty
    | cons p tl ih =>
      have hcons : (⋃ q ∈ (p :: tl), (arithProg q.1 q.2 ∩ zeroSet (fun n => πe (u n)))) =
          (arithProg p.1 p.2 ∩ zeroSet (fun n => πe (u n))) ∪
          ⋃ q ∈ tl, (arithProg q.1 q.2 ∩ zeroSet (fun n => πe (u n))) := by
        ext n; simp
      rw [hcons]
      refine isFiniteUnionPNormal_union ?_ ih
      obtain ⟨c', hc'⟩ :=
        mixed_characteristic_ring_split_injection.2.1 d (fun i => πe (c i))
          (fun n => πe (u n)) p.1 p.2 hue_rec
      have hpnorm := hDS.zeroSet_pNormal c' (fun k => πe (u (p.1 + p.2 * k))) hc'
      have hshift_eq : arithProg p.1 p.2 ∩ zeroSet (fun n => πe (u n)) =
          affineShift p.1 p.2 (zeroSet (fun k => πe (u (p.1 + p.2 * k)))) := by
        ext n
        simp only [Set.mem_inter_iff, arithProg, zeroSet, affineShift, Set.mem_image,
          Set.mem_ofPred_eq]
        constructor
        · rintro ⟨⟨k, rfl⟩, h0⟩
          exact ⟨k, h0, rfl⟩
        · rintro ⟨k, h0, rfl⟩
          exact ⟨⟨k, rfl⟩, h0⟩
      rw [hshift_eq]
      exact affineShift_isFiniteUnionPNormal p.1 p.2 hpnorm

/-- Theorem 3(a)--(b) (Simultaneous orbit intersections and affine-ray decidability). -/
theorem thm_3ab_simultaneous_orbit_intersections
    {α : Type u} {s : ℕ} {f : Fin s → α → α} {x : Fin s → α}
    (inp : SimultaneousOrbitInput f x) :
    (SimultaneousOrbitInter f x =
      (↑inp.isolated : Set (Fin s → ℕ)) ∪ ⋃ F ∈ inp.families, F.toSet) ∧
    ((∀ F ∈ inp.families, ∀ i : Fin s, F.isConst i = false) →
      ((∃ L : List (AffineRay s), SimultaneousOrbitInter f x = ⋃ R ∈ L, R.toSet) ↔
        ∀ F ∈ inp.families, ∀ i : Fin s, ¬ (F.nonconstSpec i).isGenuineExp)) := by
  classical
  refine ⟨inp.cover, fun hnonconst => ⟨?_, ?_⟩⟩
  · -- (→): If covered by finitely many affine rays, no family can carry a genuine exponential branch
    rintro ⟨L, hL⟩ F hF i hgen
    obtain ⟨iRef, iExp, aRef, hRef, rec, _, _, _, hhRef, _, hrecGen, hpts⟩ :=
      inp.exp_branch_paired F hF ⟨i, hnonconst F hF i, hgen⟩
    have hptsS : ∀ k : ℕ, ∃ t ∈ SimultaneousOrbitInter f x,
        t iRef = aRef + hRef * k ∧ t iExp = rec.evalNat k := by
      intro k
      obtain ⟨t, htF, h1, h2⟩ := hpts k
      refine ⟨t, ?_, h1, h2⟩
      rw [inp.cover]
      exact Or.inr (Set.mem_biUnion hF htF)
    have hnoncov :=
      (polynomial_target_affine_recursion_dichotomy_and_ray_noncoverability.{0}.2.2.2.2
        s iRef iExp aRef hRef rec (SimultaneousOrbitInter f x) hhRef hrecGen).2.2 hptsS L
    exact hnoncov (by rw [hL])
  · -- (←): If no genuine exponential branch occurs, every nonconstant spec is affine
    intro hnoexp
    let isoRays : List (AffineRay s) := inp.isolated.toList.map fun t => ⟨t, fun _ => 0⟩
    have hiso_cov : (↑inp.isolated : Set (Fin s → ℕ)) = ⋃ R ∈ isoRays, R.toSet := by
      ext t
      simp only [Finset.mem_coe, Set.mem_iUnion, isoRays, List.mem_map, Finset.mem_toList,
        AffineRay.toSet, Set.mem_ofPred_eq]
      constructor
      · intro ht
        exact ⟨⟨t, fun _ => 0⟩, ⟨t, ht, rfl⟩, 0, by ext i; simp⟩
      · rintro ⟨_, ⟨t0, ht0, rfl⟩, k, rfl⟩
        simpa using ht0
    have hfam_ray : ∀ F : OrbitFamily s, F ∈ inp.families →
        ∃ R : AffineRay s, F.toSet = R.toSet := by
      intro F hF
      have hspec : ∀ i : Fin s, ∃ a h : ℕ, F.nonconstSpec i = .affine a h := by
        intro i
        cases hsp : F.nonconstSpec i with
        | affine a h => exact ⟨a, h, rfl⟩
        | expRec rec =>
          exfalso
          have hnotgen : ¬ (F.nonconstSpec i).isGenuineExp := hnoexp F hF i
          rw [hsp] at hnotgen
          dsimp only [BranchTimeSpec.isGenuineExp] at hnotgen
          push Not at hnotgen
          have h10 : (F.nonconstSpec i).eval 1 = (F.nonconstSpec i).eval 0 := by
            rw [hsp]
            dsimp only [BranchTimeSpec.eval, IntegralAffineRec.evalNat]
            have he1 : rec.eval 1 = rec.eval 0 := by
              rw [rec.hstep 0, rec.h0, hnotgen]
            rw [he1]
          have hinj := inp.nonconst_injective F hF i (hnonconst F hF i)
          exact Nat.one_ne_zero (hinj h10)
      choose a h hah using hspec
      refine ⟨⟨a, h⟩, ?_⟩
      ext t
      simp only [OrbitFamily.toSet, AffineRay.toSet, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨k, hk⟩
        refine ⟨k, ?_⟩
        ext i
        have hi := hk i
        simp only [hnonconst F hF i, Bool.false_eq_true, ↓reduceIte, hah i] at hi
        exact hi
      · rintro ⟨k, rfl⟩
        refine ⟨k, fun i => ?_⟩
        simp only [hnonconst F hF i, Bool.false_eq_true, ↓reduceIte, hah i]
        rfl
    choose famRay hfamRay using hfam_ray
    let famRays : List (AffineRay s) := inp.families.attach.map fun F => famRay F.1 F.2
    refine ⟨isoRays ++ famRays, ?_⟩
    rw [inp.cover, hiso_cov]
    ext t
    simp only [Set.mem_union, Set.mem_iUnion, List.mem_append, famRays, List.mem_map,
      List.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro (⟨R, hR, htR⟩ | ⟨F, hF, htF⟩)
      · exact ⟨R, Or.inl hR, htR⟩
      · exact ⟨famRay F hF, Or.inr ⟨F, hF, rfl⟩, (hfamRay F hF) ▸ htF⟩
    · rintro ⟨R, hR | ⟨F, hF, rfl⟩, htR⟩
      · exact Or.inl ⟨R, hR, htR⟩
      · exact Or.inr ⟨F, hF, (hfamRay F hF).symm ▸ htR⟩

/-- Theorem 4(a)--(b) (Effective `S`-integral points on semiabelian varieties and all-arity
non-degenerate `S`-unit equations). -/
theorem thm_4_s_integral_points_and_s_unit_equations :
    (∀ (sys : VojtaSemiabelianInputs.{u}) (idx : sys.Idx) (X : sys.Subvar idx),
      ∃ (F_X : Finset (sys.G idx)) (Ts : List (PosTranslate sys idx)),
        (↑F_X : Set (sys.G idx)) ⊆ sys.carrier X ∩ sys.IntPts idx ∧
        (∀ T ∈ Ts, T.toSet ⊆ sys.carrier X) ∧
        (sys.HasNoPosTranslate X → Ts = []) ∧
        sys.carrier X ∩ sys.IntPts idx =
          (↑F_X : Set (sys.G idx)) ∪ ⋃ T ∈ Ts, (T.toSet ∩ sys.IntPts idx)) ∧
    (∀ {K : Type u} [Field K] (k : ℕ), 3 ≤ k →
      ∀ (U_S : Set (Fin (k - 1) → Kˣ))
        (F_X : Finset (Fin (k - 1) → Kˣ))
        (Ts : List ((Fin (k - 1) → Kˣ) × Subgroup (Fin (k - 1) → Kˣ))),
        let X_k : Set (Fin (k - 1) → Kˣ) :=
          {u | (1 : K) + ∑ i : Fin (k - 1), (u i : K) = 0}
        (∀ T ∈ Ts, (∃ h ∈ T.2, h ≠ 1) ∧
          ∀ h ∈ T.2, (1 : K) + ∑ i : Fin (k - 1), ((T.1 * h) i : K) = 0) →
        X_k ∩ U_S = (↑F_X : Set (Fin (k - 1) → Kˣ)) ∪
          ⋃ T ∈ Ts, ({u | ∃ h ∈ T.2, u = T.1 * h} ∩ U_S) →
        ∀ u ∈ X_k ∩ U_S,
          IsNonDegenerateSum (Fin.cons (1 : K) (fun i : Fin (k - 1) => (u i : K))) →
          u ∈ F_X) :=
  thm_4_s_integral_points_and_s_unit_equations_impl

end SkolemSemiabelian
