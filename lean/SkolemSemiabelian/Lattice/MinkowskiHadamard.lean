/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import SkolemSemiabelian.Defs.Core
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Group.GeometryOfNumbers
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.Cauchy
public import Mathlib.Tactic

/-!
# Neron--Tate Telescoping, Two-Prime Torsion Injection, and Minkowski--Hadamard Relation-Lattice Box

Unconditional pure-Mathlib proofs of Appendix A and Lemma 4.1:
- Neron--Tate duplication telescoping and certified positive rational height floor
- Two-prime formal-group torsion injection and cardinality bound
- Hadamard's determinant inequality via Gram--Schmidt orthonormalization
- Minkowski's compact cube covolume lower bound `(c0 / d)^(d/2) ≤ |det B|`
- Full Minkowski--Hadamard generating box `‖w‖_∞ ≤ ⌈r (r H_A / c0)^(r/2)⌉` for `K_free`
- Bézout/gcd membership reduction (Lemma 4.1(b))
- Archimedean Cauchy--Schwarz unit-lattice floor `4 D^2 / r_∞`
-/

@[expose] public section

namespace SkolemSemiabelian

universe u

open scoped BigOperators Matrix RealInnerProductSpace

/-! ### Part 1: Neron--Tate Telescoping, Height Floor, and Two-Prime Torsion Injection -/

/-- Appendix A, Steps 1--2: Neron--Tate telescoping, certified positive height floor,
and two-prime formal-group torsion injection. -/
theorem neron_tate_telescoping_and_two_prime_torsion_impl :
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
        S.card ≤ Fintype.card H1 * Fintype.card H2)) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: Neron--Tate telescoping
    intro A _ h C_dup hC hdup P
    let a : ℕ → ℝ := fun n => ((4 : ℝ)⁻¹) ^ n * h ((2 ^ n : ℕ) • P)
    have hstep : ∀ n : ℕ, |a (n + 1) - a n| ≤ (C_dup / 4) * ((4 : ℝ)⁻¹) ^ n := by
      intro n
      have hpow : (2 ^ (n + 1) : ℕ) • P = (2 : ℕ) • ((2 ^ n : ℕ) • P) := by
        rw [pow_succ', mul_smul]
      have hd := hdup ((2 ^ n : ℕ) • P)
      have heq : a (n + 1) - a n =
          ((4 : ℝ)⁻¹) ^ (n + 1) * (h ((2 : ℕ) • ((2 ^ n : ℕ) • P)) - 4 * h ((2 ^ n : ℕ) • P)) := by
        dsimp only [a]
        rw [hpow, pow_succ]
        ring
      rw [heq, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((4 : ℝ)⁻¹) ^ (n + 1))]
      calc ((4 : ℝ)⁻¹) ^ (n + 1) * |h ((2 : ℕ) • ((2 ^ n : ℕ) • P)) - 4 * h ((2 ^ n : ℕ) • P)|
          ≤ ((4 : ℝ)⁻¹) ^ (n + 1) * C_dup :=
            mul_le_mul_of_nonneg_left hd (by positivity)
        _ = (C_dup / 4) * ((4 : ℝ)⁻¹) ^ n := by rw [pow_succ]; ring
    have hdist_step : ∀ n : ℕ, dist (a n) (a (n + 1)) ≤ (C_dup / 4) * ((4 : ℝ)⁻¹) ^ n := by
      intro n
      rw [Real.dist_eq, abs_sub_comm]
      exact hstep n
    have hcauchy : CauchySeq a :=
      cauchySeq_of_le_geometric (4 : ℝ)⁻¹ (C_dup / 4) (by norm_num) hdist_step
    obtain ⟨hHat, htend⟩ := cauchySeq_tendsto_of_complete hcauchy
    have htail : ∀ n m : ℕ, n ≤ m → |a m - a n| ≤ (C_dup / 3) / (4 : ℝ) ^ n := by
      intro n m hnm
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
      clear hnm
      have htele : a (n + k) - a n = ∑ j ∈ Finset.range k, (a (n + j + 1) - a (n + j)) := by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_range_succ, ← ih]
          have : n + (k + 1) = n + k + 1 := by omega
          rw [this]; ring
      rw [htele]
      have hsum_le : |∑ j ∈ Finset.range k, (a (n + j + 1) - a (n + j))| ≤
          ∑ j ∈ Finset.range k, (C_dup / 4) * ((4 : ℝ)⁻¹) ^ (n + j) :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => hstep (n + j))
      refine hsum_le.trans ?_
      have hfactor : ∑ j ∈ Finset.range k, (C_dup / 4) * ((4 : ℝ)⁻¹) ^ (n + j) =
          (C_dup / 4) * ((4 : ℝ)⁻¹) ^ n * ∑ j ∈ Finset.range k, ((4 : ℝ)⁻¹) ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [pow_add]; ring
      rw [hfactor]
      have hgeom : ∑ j ∈ Finset.range k, ((4 : ℝ)⁻¹) ^ j ≤ (4 : ℝ) / 3 := by
        rw [geom_sum_eq (by norm_num : (4 : ℝ)⁻¹ ≠ 1)]
        have hnn : (0 : ℝ) ≤ ((4 : ℝ)⁻¹) ^ k := by positivity
        have heq : (((4 : ℝ)⁻¹) ^ k - 1) / ((4 : ℝ)⁻¹ - 1) = (4 / 3) * (1 - ((4 : ℝ)⁻¹) ^ k) := by
          ring
        linarith
      calc (C_dup / 4) * ((4 : ℝ)⁻¹) ^ n * ∑ j ∈ Finset.range k, ((4 : ℝ)⁻¹) ^ j
          ≤ (C_dup / 4) * ((4 : ℝ)⁻¹) ^ n * ((4 : ℝ) / 3) :=
            mul_le_mul_of_nonneg_left hgeom (by positivity)
        _ = (C_dup / 3) / (4 : ℝ) ^ n := by rw [inv_pow]; ring
    have hlim_bound : ∀ n : ℕ, |hHat - a n| ≤ (C_dup / 3) / (4 : ℝ) ^ n := by
      intro n
      have htend_abs : Filter.Tendsto (fun m : ℕ => |a m - a n|) Filter.atTop (nhds |hHat - a n|) :=
        (htend.sub_const (a n)).abs
      exact le_of_tendsto htend_abs (Filter.eventually_atTop.mpr ⟨n, fun m hm => htail n m hm⟩)
    refine ⟨hHat, htend, ?_, hlim_bound⟩
    simpa [a] using hlim_bound 0
  · -- Part 2: Certified positive rational height floor
    intro hHat h2n C_NT n q habs hq_pos hq_le
    have h1 := (abs_sub_le_iff.mp habs).2
    constructor <;> linarith
  · -- Part 3: Two-prime formal-group torsion injection
    intro G H1 H2 _ _ _ _ _ φ1 φ2 p1 p2 hp1 hp2 hne hk1 hk2
    have hinj : ∀ g1 g2 : G,
        (∃ m : ℕ, 0 < m ∧ m • g1 = 0) → (∃ m : ℕ, 0 < m ∧ m • g2 = 0) →
        φ1 g1 = φ1 g2 → φ2 g1 = φ2 g2 → g1 = g2 := by
      intro g1 g2 ⟨m1, hm1, hg1⟩ ⟨m2, hm2, hg2⟩ h1 h2
      let d : G := g1 - g2
      have hdtors : ∃ m : ℕ, 0 < m ∧ m • d = 0 := by
        refine ⟨m1 * m2, Nat.mul_pos hm1 hm2, ?_⟩
        dsimp only [d]
        rw [smul_sub, mul_comm m1 m2, mul_smul, hg1, smul_zero, mul_comm m2 m1, mul_smul, hg2,
          smul_zero, sub_zero]
      have hd1 : φ1 d = 0 := by simp [d, h1]
      have hd2 : φ2 d = 0 := by simp [d, h2]
      obtain ⟨k1, hk1'⟩ := hk1 d hdtors hd1
      obtain ⟨k2, hk2'⟩ := hk2 d hdtors hd2
      have hcop : Nat.Coprime (p1 ^ k1) (p2 ^ k2) :=
        ((Nat.coprime_primes hp1 hp2).mpr hne).pow k1 k2
      have hbez := Nat.gcd_eq_gcd_ab (p1 ^ k1) (p2 ^ k2)
      rw [hcop.gcd_eq_one] at hbez
      have hd0 : d = 0 := by
        calc d = (1 : ℤ) • d := (one_zsmul d).symm
          _ = (((p1 ^ k1 : ℕ) : ℤ) * Nat.gcdA (p1 ^ k1) (p2 ^ k2) +
                ((p2 ^ k2 : ℕ) : ℤ) * Nat.gcdB (p1 ^ k1) (p2 ^ k2)) • d := by
              rw [← hbez]; simp
          _ = Nat.gcdA (p1 ^ k1) (p2 ^ k2) • ((p1 ^ k1 : ℕ) • d) +
                Nat.gcdB (p1 ^ k1) (p2 ^ k2) • ((p2 ^ k2 : ℕ) • d) := by
              rw [add_zsmul, mul_comm ((p1 ^ k1 : ℕ) : ℤ), mul_comm ((p2 ^ k2 : ℕ) : ℤ),
                mul_zsmul, mul_zsmul, natCast_zsmul, natCast_zsmul]
          _ = 0 := by rw [hk1', hk2', smul_zero, smul_zero, add_zero]
      exact sub_eq_zero.mp hd0
    refine ⟨hinj, ?_⟩
    intro S hS
    have hcard : S.card ≤ (Finset.univ : Finset (H1 × H2)).card := by
      refine Finset.card_le_card_of_injOn (fun g => (φ1 g, φ2 g))
        (fun _ _ => Finset.mem_univ _) ?_
      intro g1 hg1 g2 hg2 hpair
      simp only [Prod.mk.injEq] at hpair
      exact hinj g1 g2 (hS g1 hg1) (hS g2 hg2) hpair.1 hpair.2
    simpa [Fintype.card_prod] using hcard

/-! ### Part 2: Hadamard's Determinant Inequality and Minkowski's Cube Covolume Lower Bound -/

private lemma prod_le_prod_real {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hf_t : ∀ i ∈ t, 0 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hg_a : 0 ≤ g a := (hf a (Finset.mem_insert_self a t)).trans (hfg a (Finset.mem_insert_self a t))
    exact mul_le_mul (hfg a (Finset.mem_insert_self a t))
      (ih hf_t fun i hi => hfg i (Finset.mem_insert_of_mem hi))
      (Finset.prod_nonneg hf_t) hg_a

/-- Hadamard's determinant inequality `|det M| ≤ ∏_i ‖M_i‖` on `ℝ^{d × d}` via Gram--Schmidt. -/
private lemma hadamard_det_le (d : ℕ) (M : Matrix (Fin d) (Fin d) ℝ) :
    |M.det| ≤ ∏ i : Fin d, ‖(WithLp.equiv 2 (Fin d → ℝ)).symm (M i)‖ := by
  let f : Fin d → EuclideanSpace ℝ (Fin d) := fun i => (WithLp.equiv 2 (Fin d → ℝ)).symm (M i)
  by_cases hdet : M.det = 0
  · rw [hdet, abs_zero]
    exact Finset.prod_nonneg fun i _ => norm_nonneg (f i)
  · have hlin : LinearIndependent ℝ f := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hvec : M.vecMul c = 0 := by
        ext j
        have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin d) => v j) hc
        simpa [f, Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h0
      have hdetT : Mᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
      have hmul : Mᵀ.mulVec c = 0 := by rwa [Matrix.mulVec_transpose]
      have hinv := congrArg (Mᵀ⁻¹.mulVec) hmul
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdetT),
        Matrix.one_mulVec, Matrix.mulVec_zero] at hinv
      intro i
      exact congrFun hinv i
    have hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = Fintype.card (Fin d) := by
      simp
    let e : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) :=
      InnerProductSpace.gramSchmidtOrthonormalBasis hcard f
    let bStd : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) :=
      EuclideanSpace.basisFun (Fin d) ℝ
    -- Change of basis between orthonormal bases `e` and `bStd` is orthogonal, so `|det| = 1`
    let Q : Matrix (Fin d) (Fin d) ℝ := e.toBasis.toMatrix bStd.toBasis
    have hQ_orth : Qᵀ * Q = 1 := by
      ext i j
      rw [Matrix.mul_apply, Matrix.one_apply]
      have hcol : ∀ k : Fin d, Q k i = ⟪e k, bStd i⟫ := fun k => by
        dsimp only [Q]
        rw [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis,
          OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]
      have hcol2 : ∀ k : Fin d, Q k j = ⟪e k, bStd j⟫ := fun k => by
        dsimp only [Q]
        rw [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis,
          OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]
      simp_rw [Matrix.transpose_apply, hcol, hcol2]
      have hparseval := e.sum_inner_mul_inner (bStd i) (bStd j)
      have horth := (orthonormal_iff_ite.mp bStd.orthonormal) i j
      have hsym : ∑ x : Fin d, ⟪e x, bStd i⟫ * ⟪e x, bStd j⟫ =
          ∑ x : Fin d, ⟪bStd i, e x⟫ * ⟪e x, bStd j⟫ := by
        refine Finset.sum_congr rfl fun x _ => by rw [real_inner_comm]
      rw [hsym, hparseval, horth]
    have hQdet : |Q.det| = 1 := by
      have hsq : Q.det ^ 2 = 1 := by
        calc Q.det ^ 2 = Qᵀ.det * Q.det := by rw [Matrix.det_transpose, sq]
          _ = (Qᵀ * Q).det := (Matrix.det_mul Qᵀ Q).symm
          _ = 1 := by rw [hQ_orth, Matrix.det_one]
      have habs := sq_eq_one_iff.mp hsq
      rcases habs with h | h <;> simp [h]
    -- `bStd.toBasis.toMatrix f = Mᵀ`
    have hStdMat : bStd.toBasis.toMatrix f = Mᵀ := by
      ext i j
      rw [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply]
      simp [bStd, f]
    -- `e.toBasis.toMatrix f = Q * Mᵀ`
    have hComp : e.toBasis.toMatrix f = Q * Mᵀ := by
      rw [← hStdMat]
      exact (Module.Basis.toMatrix_mul_toMatrix e.toBasis bStd.toBasis f).symm
    have hdet_eq : |e.toBasis.det f| = |M.det| := by
      rw [Module.Basis.det_apply, hComp, Matrix.det_mul, Matrix.det_transpose, abs_mul, hQdet, one_mul]
    rw [← hdet_eq, InnerProductSpace.gramSchmidtOrthonormalBasis_det hcard f, Finset.abs_prod]
    exact prod_le_prod_real Finset.univ (fun i : Fin d => |⟪e i, f i⟫|) (fun i : Fin d => ‖f i‖)
      (fun i _ => abs_nonneg _)
      (fun i _ => by
        have hcs := abs_real_inner_le_norm (e i) (f i)
        have he1 : ‖e i‖ = 1 := e.orthonormal.1 i
        simpa [he1] using hcs)

/-- Minkowski's compact cube theorem yields `(c0 / d)^(d/2) ≤ |det B|` for any nonsingular
lattice basis `B : Matrix (Fin d) (Fin d) ℝ` (`d ≥ 1`) with shortest nonzero squared norm `≥ c0`. -/
private lemma minkowski_cube_covolume_lower (d : ℕ) (B : Matrix (Fin d) (Fin d) ℝ) (c0 : ℝ)
    (hd : 1 ≤ d) (hdet : B.det ≠ 0) (hc0 : 0 < c0)
    (hshort : ∀ v : Fin d → ℤ, v ≠ 0 →
      c0 ≤ ‖(WithLp.equiv 2 (Fin d → ℝ)).symm (B.mulVec (fun i => (v i : ℝ)))‖ ^ 2) :
    (c0 / (d : ℝ)) ^ ((d : ℝ) / 2) ≤ |B.det| := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hdet_pos : 0 < |B.det| := abs_pos.mpr hdet
  -- Column basis `b : Basis (Fin d) ℝ (Fin d → ℝ)` with `b j = B.col j`
  let eLin : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) :=
    Matrix.toLin' B |>.equivOfDetNeZero (by rwa [LinearMap.det_toLin'])
  let b : Module.Basis (Fin d) ℝ (Fin d → ℝ) :=
    (Pi.basisFun ℝ (Fin d)).map eLin
  have hb_apply : ∀ j : Fin d, b j = fun i => B i j := by
    intro j
    ext i
    simp [b, eLin, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
  have hb_span : ∀ v : Fin d → ℤ,
      ∑ j : Fin d, (v j : ℝ) • b j = B.mulVec (fun j => (v j : ℝ)) := by
    intro v
    ext i
    simp [hb_apply, Matrix.mulVec, dotProduct, mul_comm]
  let L : AddSubgroup (Fin d → ℝ) := (Submodule.span ℤ (Set.range b)).toAddSubgroup
  have hfund : MeasureTheory.IsAddFundamentalDomain L (ZSpan.fundamentalDomain b)
      MeasureTheory.volume :=
    ZSpan.isAddFundamentalDomain' b MeasureTheory.volume
  have hvolF : MeasureTheory.volume (ZSpan.fundamentalDomain b) = ENNReal.ofReal |B.det| := by
    rw [ZSpan.volume_fundamentalDomain b]
    congr 1
    have hmat : Matrix.of b = Bᵀ := by
      ext j i
      simp [hb_apply]
    rw [hmat, Matrix.det_transpose]
  -- Closed cube `[-t, t]^d` with `t = |det B|^(1 / d)`
  let t : ℝ := |B.det| ^ ((1 : ℝ) / (d : ℝ))
  have ht_pos : 0 < t := Real.rpow_pos_of_pos hdet_pos _
  let s : Set (Fin d → ℝ) := Set.univ.pi (fun _ : Fin d => Set.Icc (-t) t)
  have hs_symm : ∀ x ∈ s, -x ∈ s := by
    intro x hx i _
    have hxi := hx i (Set.mem_univ i)
    simp only [Pi.neg_apply, Set.mem_Icc] at hxi ⊢
    constructor <;> linarith
  have hs_conv : Convex ℝ s := convex_pi fun _ _ => convex_Icc (-t) t
  have hs_cpt : IsCompact s := isCompact_univ_pi fun _ => isCompact_Icc
  have hvol_s : MeasureTheory.volume s = ENNReal.ofReal |B.det| * 2 ^ d := by
    rw [MeasureTheory.volume_pi_pi]
    simp only [Real.volume_Icc, sub_neg_eq_add, ← two_mul, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    rw [← ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ 2 * t)]
    rw [mul_pow, ← Real.rpow_natCast t d, ← Real.rpow_mul hdet_pos.le]
    have hexp : (1 : ℝ) / (d : ℝ) * (d : ℝ) = 1 := by field_simp [hd_pos.ne']
    rw [hexp, Real.rpow_one, mul_comm, ENNReal.ofReal_mul hdet_pos.le]
    simp
  have hNontriv : Nontrivial (Fin d → ℝ) := by
    have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
    infer_instance
  have hCountL : Countable L := by
    let φ : (Fin d → ℤ) → L := fun v =>
      ⟨∑ j : Fin d, v j • b j, Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)⟩
    have hsurj : Function.Surjective φ := by
      rintro ⟨x, hx⟩
      have hx' : x ∈ Submodule.span ℤ (Set.range b) := hx
      rw [Submodule.mem_span_range_iff_exists_fun] at hx'
      obtain ⟨v, hv⟩ := hx'
      exact ⟨v, Subtype.ext hv⟩
    exact hsurj.countable
  have hfinrank : Module.finrank ℝ (Fin d → ℝ) = d := by simp
  have hvol_le : MeasureTheory.volume (ZSpan.fundamentalDomain b) *
      2 ^ Module.finrank ℝ (Fin d → ℝ) ≤ MeasureTheory.volume s := by
    rw [hvolF, hvol_s, hfinrank]
  obtain ⟨⟨x, hxL⟩, hxne, hxs⟩ :=
    MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_le_measure
      hfund hs_symm hs_conv hs_cpt hvol_le
  -- Express `x ∈ L` as `∑ (v j : ℝ) • b j = B.mulVec v`
  have hx_mem : x ∈ Submodule.span ℤ (Set.range b) := hxL
  rw [Submodule.mem_span_range_iff_exists_fun] at hx_mem
  obtain ⟨v, hv⟩ := hx_mem
  have hv_eq : B.mulVec (fun j => (v j : ℝ)) = x := by
    rw [← hb_span v, ← hv]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact Int.cast_smul_eq_zsmul ℝ (v j) (b j)
  have hv_ne : v ≠ 0 := by
    intro h0
    apply hxne
    apply Subtype.ext
    simp only [ZeroMemClass.coe_zero]
    rw [← hv_eq, h0]
    ext i
    simp [Matrix.mulVec, dotProduct]
  have hnorm_ge : c0 ≤ ‖(WithLp.equiv 2 (Fin d → ℝ)).symm x‖ ^ 2 := by
    rw [← hv_eq]
    exact hshort v hv_ne
  have hnorm_le : ‖(WithLp.equiv 2 (Fin d → ℝ)).symm x‖ ^ 2 ≤ (d : ℝ) * t ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin d, ‖x i‖ ^ 2
        ≤ ∑ _i : Fin d, t ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hxi := hxs i (Set.mem_univ i)
          rw [Real.norm_eq_abs, sq_abs]
          have habs : |x i| ≤ t := abs_le.mpr hxi
          nlinarith [abs_nonneg (x i), sq_abs (x i)]
      _ = (d : ℝ) * t ^ 2 := by simp
  have hc0_le : c0 / (d : ℝ) ≤ t ^ 2 := by
    rw [div_le_iff₀ hd_pos]
    linarith
  have ht2 : t ^ 2 = |B.det| ^ ((2 : ℝ) / (d : ℝ)) := by
    rw [← Real.rpow_two, ← Real.rpow_mul hdet_pos.le]
    congr 1; ring
  rw [ht2] at hc0_le
  have hfinal := Real.rpow_le_rpow (by positivity) hc0_le (by positivity : (0 : ℝ) ≤ (d : ℝ) / 2)
  rw [← Real.rpow_mul hdet_pos.le] at hfinal
  have hexp2 : (2 : ℝ) / (d : ℝ) * ((d : ℝ) / 2) = 1 := by field_simp [hd_pos.ne']
  rwa [hexp2, Real.rpow_one] at hfinal

/-! ### Part 3: Full Minkowski--Hadamard Relation-Lattice Box, Bézout Reduction, and Unit Floor -/

private lemma minkowski_hadamard_box_main (r d : ℕ) (c0 H_A : ℝ)
    (g : Fin r → EuclideanSpace ℝ (Fin d))
    (hr : 1 ≤ r) (hdr : d ≤ r) (hc0 : 0 < c0) (hc01 : c0 ≤ 1) (hHA : 1 ≤ H_A)
    (hgnorm : ∀ i : Fin r, ‖g i‖ ^ 2 ≤ H_A)
    (hshort : ∀ z : Fin r → ℤ, (∑ i : Fin r, (z i : ℝ) • g i) ≠ 0 →
      c0 ≤ ‖∑ i : Fin r, (z i : ℝ) • g i‖ ^ 2)
    (hIex : ∃ I : Fin d ↪ Fin r, LinearIndependent ℝ (fun s : Fin d => g (I s))) :
    let ρ := intLinearCombReal g
    let B_free : ℕ := Nat.ceil ((r : ℝ) * (((r : ℝ) * H_A / c0) ^ ((r : ℝ) / 2)))
    ρ.ker = AddSubgroup.closure
      {w : Fin r → ℤ | w ∈ ρ.ker ∧ ∀ i : Fin r, (w i).natAbs ≤ B_free} := by
    obtain ⟨I, hIlin⟩ := hIex
    classical
    let ρ := intLinearCombReal g
    let B_free : ℕ := Nat.ceil ((r : ℝ) * (((r : ℝ) * H_A / c0) ^ ((r : ℝ) / 2)))
    have hB_ge_real : (r : ℝ) * (((r : ℝ) * H_A / c0) ^ ((r : ℝ) / 2)) ≤ (B_free : ℝ) :=
      Nat.le_ceil _
    have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
    have hratio_ge1 : 1 ≤ (r : ℝ) * H_A / c0 := by
      rw [le_div_iff₀ hc0]
      have h1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      nlinarith
    have hB_ge1 : 1 ≤ B_free := by
      have h1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      have hpow : (1 : ℝ) ≤ ((r : ℝ) * H_A / c0) ^ ((r : ℝ) / 2) :=
        Real.one_le_rpow hratio_ge1 (by positivity)
      have hprod : (1 : ℝ) ≤ (r : ℝ) * (((r : ℝ) * H_A / c0) ^ ((r : ℝ) / 2)) := by nlinarith
      exact_mod_cast (hprod.trans hB_ge_real)
    apply le_antisymm _ ((AddSubgroup.closure_le _).mpr fun w hw => hw.1)
    by_cases hd0 : d = 0
    · -- Case `d = 0`: `ρ.ker = ⊤`, generated by standard basis vectors `‖e_i‖_∞ = 1 ≤ B_free`
      subst hd0
      intro u _
      have hu : u = ∑ i : Fin r, u i • (Pi.single i (1 : ℤ) : Fin r → ℤ) := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      rw [hu]
      refine AddSubgroup.sum_mem _ fun i _ => AddSubgroup.zsmul_mem _ ?_ (u i)
      refine AddSubgroup.subset_closure ⟨?_, ?_⟩
      · change ρ (Pi.single i 1) = 0
        exact Subsingleton.elim _ _
      · intro k
        by_cases hki : k = i
        · subst hki
          rw [Pi.single_eq_same]
          simpa only [Int.natAbs_one] using hB_ge1
        · simp [Pi.single_eq_of_ne hki]
    · -- Case `d ≥ 1`
      have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
      have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
      have hratio_d_le : ((d : ℝ) * H_A / c0) ^ ((d : ℝ) / 2) ≤
          ((r : ℝ) * H_A / c0) ^ ((r : ℝ) / 2) := by
        have h1 : (1 : ℝ) ≤ (d : ℝ) * H_A / c0 := by
          rw [le_div_iff₀ hc0]
          have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
          nlinarith
        have hbase : (d : ℝ) * H_A / c0 ≤ (r : ℝ) * H_A / c0 := by
          have hdrR : (d : ℝ) ≤ (r : ℝ) := by exact_mod_cast hdr
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hdrR (by linarith)) hc0.le
        have hexp : (d : ℝ) / 2 ≤ (r : ℝ) / 2 := by
          have hdrR : (d : ℝ) ≤ (r : ℝ) := by exact_mod_cast hdr
          linarith
        calc ((d : ℝ) * H_A / c0) ^ ((d : ℝ) / 2)
            ≤ ((d : ℝ) * H_A / c0) ^ ((r : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le h1 hexp
          _ ≤ ((r : ℝ) * H_A / c0) ^ ((r : ℝ) / 2) :=
              Real.rpow_le_rpow (by positivity) hbase (by positivity)
      -- Define the `ℤ`-submodule `Γ := Submodule.span ℤ (Set.range g)` in `ℝ^d`
      let Γ : Submodule ℤ (EuclideanSpace ℝ (Fin d)) := Submodule.span ℤ (Set.range g)
      have hmemΓ : ∀ x : EuclideanSpace ℝ (Fin d), x ∈ Γ ↔ ∃ z : Fin r → ℤ, ρ z = x := by
        intro x
        rw [Submodule.mem_span_range_iff_exists_fun]
        constructor <;> rintro ⟨z, hz⟩ <;> refine ⟨z, ?_⟩
        · change ∑ i : Fin r, (z i : ℝ) • g i = x
          simpa only [Int.cast_smul_eq_zsmul] using hz
        · change ∑ i : Fin r, (z i : ℝ) • g i = x at hz
          simpa only [Int.cast_smul_eq_zsmul] using hz
      -- `Γ` is discrete because every nonzero element has norm `≥ √c0`
      have hΓ_disc : DiscreteTopology Γ := by
        rw [discreteTopology_iff_isOpen_singleton_zero]
        have hball : ({(0 : Γ)} : Set Γ) = Metric.ball (0 : Γ) (Real.sqrt c0) := by
          ext ⟨x, hx⟩
          simp only [Set.mem_singleton_iff, Metric.mem_ball, dist_zero_right]
          constructor
          · intro h
            rw [h, norm_zero]
            exact Real.sqrt_pos.mpr hc0
          · intro hlt
            by_contra hne
            have hxne : x ≠ 0 := fun h => hne (Subtype.ext h)
            obtain ⟨z, rfl⟩ := (hmemΓ x).mp hx
            have hge : c0 ≤ ‖ρ z‖ ^ 2 := hshort z hxne
            have hlt' : ‖ρ z‖ < Real.sqrt c0 := hlt
            have hsq : ‖ρ z‖ ^ 2 < c0 := by
              have h1 := sq_lt_sq' (by linarith [norm_nonneg (ρ z), Real.sqrt_pos.mpr hc0]) hlt'
              rwa [Real.sq_sqrt hc0.le] at h1
            linarith
        rw [hball]
        exact Metric.isOpen_ball
      -- `Γ` spans `ℝ^d` over `ℝ` because `g ∘ I` is linearly independent of size `d`
      have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
      let b0_vec : Fin d → EuclideanSpace ℝ (Fin d) := fun s => g (I s)
      have hcard_eq : Fintype.card (Fin d) = Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by simp
      let b0_basis : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) :=
        basisOfLinearIndependentOfCardEqFinrank hIlin hcard_eq
      have hΓ_lat : IsZLattice ℝ Γ :=
        { span_top := by
            rw [eq_top_iff]
            have htop : Submodule.span ℝ (Set.range b0_vec) = ⊤ := by
              have h1 := b0_basis.span_eq
              have hrng : Set.range (⇑b0_basis) = Set.range b0_vec := by
                ext x; simp [b0_basis, b0_vec]
              rwa [hrng] at h1
            rw [← htop, Submodule.span_le]
            rintro _ ⟨s, rfl⟩
            exact Submodule.subset_span (Submodule.subset_span ⟨I s, rfl⟩) }
      -- Extract a `ℤ`-basis `eΓ : Fin d → Γ` of `Γ` via `ZLattice.rank`
      have hrankΓ : Module.finrank ℤ Γ = d := by
        rw [ZLattice.rank ℝ Γ]; simp
      have : Module.Free ℤ Γ := inferInstance
      have : Module.Finite ℤ Γ := inferInstance
      let eIdx := Module.Free.ChooseBasisIndex ℤ Γ
      have hcard_eIdx : Fintype.card eIdx = d := by
        rw [← Module.finrank_eq_card_chooseBasisIndex, hrankΓ]
      let eqIdx : eIdx ≃ Fin d := Fintype.equivFinOfCardEq hcard_eIdx
      let eΓ : Module.Basis (Fin d) ℤ Γ := (Module.Free.chooseBasis ℤ Γ).reindex eqIdx
      -- Matrices of `b0` and `eΓ` in standard coordinates (columns = vectors)
      let B0 : Matrix (Fin d) (Fin d) ℝ := fun k s => (g (I s)) k
      let BΓ : Matrix (Fin d) (Fin d) ℝ := fun k t => ((eΓ t : EuclideanSpace ℝ (Fin d))) k
      -- Integer transition matrix `M_int` expressing `b0_vec s = ∑ t, M_int t s • eΓ t`
      let M_int : Matrix (Fin d) (Fin d) ℤ := fun t s =>
        eΓ.repr ⟨g (I s), Submodule.subset_span ⟨I s, rfl⟩⟩ t
      have hB0_eq : B0 = BΓ * M_int.map (Int.cast : ℤ → ℝ) := by
        ext k s
        have hdecomp : (⟨g (I s), Submodule.subset_span ⟨I s, rfl⟩⟩ : Γ) =
            ∑ t : Fin d, M_int t s • eΓ t := (eΓ.sum_repr _).symm
        let linOut := WithLp.linearEquiv 2 ℝ (Fin d → ℝ)
        have hval := congrArg (fun v : Γ => linOut (v : EuclideanSpace ℝ (Fin d)) k) hdecomp
        rw [AddSubmonoidClass.coe_finsetSum, map_sum, Finset.sum_apply] at hval
        rw [Matrix.mul_apply]
        change linOut (g (I s)) k = _
        rw [hval]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [SetLike.val_smul, ← Int.cast_smul_eq_zsmul ℝ]
        simp [linOut, BΓ, mul_comm]
      -- `B0` is nonsingular (columns `g (I s)` are linearly independent)
      have hB0_det : B0.det ≠ 0 := by
        intro h0
        obtain ⟨c, hcne, hcmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
        have hlin_c : ∑ s : Fin d, c s • g (I s) = 0 := by
          ext k
          have hk := congrFun hcmul k
          simpa [B0, Matrix.mulVec, dotProduct, mul_comm] using hk
        exact hcne (funext (Fintype.linearIndependent_iff.mp hIlin c hlin_c))
      have hdet_mul : B0.det = BΓ.det * ((M_int.det : ℤ) : ℝ) := by
        rw [hB0_eq, Matrix.det_mul]
        congr 1
        exact (RingHom.map_det (Int.castRingHom ℝ) M_int).symm
      have hMint_ne : M_int.det ≠ 0 := by
        intro h0
        apply hB0_det
        rw [hdet_mul, h0, Int.cast_zero, mul_zero]
      have hBΓ_det : BΓ.det ≠ 0 := by
        intro h0
        apply hB0_det
        rw [hdet_mul, h0, zero_mul]
      -- Minkowski lower bound on `|det BΓ|`
      have hcovolΓ : (c0 / (d : ℝ)) ^ ((d : ℝ) / 2) ≤ |BΓ.det| := by
        refine minkowski_cube_covolume_lower d BΓ c0 hd1 hBΓ_det hc0 fun v hv => ?_
        let elem : Γ := ∑ t : Fin d, v t • eΓ t
        have helem_ne : (elem : EuclideanSpace ℝ (Fin d)) ≠ 0 := by
          intro h0
          have h0Γ : elem = 0 := Subtype.ext h0
          have hv0 : ∀ t : Fin d, v t = 0 :=
            Fintype.linearIndependent_iff.mp eΓ.linearIndependent v h0Γ
          exact hv (funext hv0)
        have hvec_eq : (WithLp.equiv 2 (Fin d → ℝ)).symm (BΓ.mulVec (fun t => (v t : ℝ))) =
            (elem : EuclideanSpace ℝ (Fin d)) := by
          ext k
          simp [elem, BΓ, Matrix.mulVec, dotProduct, mul_comm, zsmul_eq_mul]
        rw [hvec_eq]
        obtain ⟨z, hz⟩ := (hmemΓ (elem : EuclideanSpace ℝ (Fin d))).mp elem.2
        rw [← hz] at helem_ne ⊢
        exact hshort z helem_ne
      -- Hadamard upper bound on `|det B0|` (and on any column-replaced matrix!)
      have hgnorm_sqrt : ∀ i : Fin r, ‖g i‖ ≤ Real.sqrt H_A := fun i => by
        have := Real.sqrt_le_sqrt (hgnorm i)
        rwa [Real.sqrt_sq (norm_nonneg _)] at this
      have hdet_col_bound : ∀ (v : EuclideanSpace ℝ (Fin d)) (s : Fin d),
          |(B0.updateCol s (fun k => v k)).det| ≤ ‖v‖ * H_A ^ (((d : ℝ) - 1) / 2) := by
        intro v s
        let M : Matrix (Fin d) (Fin d) ℝ := (B0.updateCol s (fun k => v k))ᵀ
        have hMdet : |M.det| = |(B0.updateCol s (fun k => v k)).det| := by
          rw [Matrix.det_transpose]
        rw [← hMdet]
        refine (hadamard_det_le d M).trans ?_
        have hrow_s : ‖(WithLp.equiv 2 (Fin d → ℝ)).symm (M s)‖ = ‖v‖ := by
          congr 1; ext k; simp [M, Matrix.updateCol_self]
        have hrow_ne : ∀ t : Fin d, t ≠ s →
            ‖(WithLp.equiv 2 (Fin d → ℝ)).symm (M t)‖ ≤ Real.sqrt H_A := by
          intro t hts
          have heq : (WithLp.equiv 2 (Fin d → ℝ)).symm (M t) = g (I t) := by
            ext k
            change (B0.updateCol s (fun k => v.ofLp k)) k t = (g (I t)).ofLp k
            rw [Matrix.updateCol_ne hts]
          rw [heq]
          exact hgnorm_sqrt (I t)
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s), hrow_s]
        have hprod_le : ∏ t ∈ Finset.univ.erase s, ‖(WithLp.equiv 2 (Fin d → ℝ)).symm (M t)‖ ≤
            ∏ _t ∈ Finset.univ.erase s, Real.sqrt H_A :=
          prod_le_prod_real (Finset.univ.erase s)
            (fun t : Fin d => ‖(WithLp.equiv 2 (Fin d → ℝ)).symm (M t)‖)
            (fun _ : Fin d => Real.sqrt H_A)
            (fun t _ => norm_nonneg _)
            (fun t ht => hrow_ne t (Finset.mem_erase.mp ht).1)
        refine mul_le_mul_of_nonneg_left (hprod_le.trans ?_) (norm_nonneg v)
        rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ s),
          Finset.card_univ, Fintype.card_fin]
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
        have hexp : (1 : ℝ) / 2 * ((d - 1 : ℕ) : ℝ) = ((d : ℝ) - 1) / 2 := by
          rw [Nat.cast_sub hd1, Nat.cast_one]; ring
        rw [hexp]
      -- Set `D := M_int.det.natAbs ≥ 1`
      let D : ℕ := M_int.det.natAbs
      have hD_pos : 1 ≤ D := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hMint_ne)
      have hD_real : (D : ℝ) = |((M_int.det : ℤ) : ℝ)| := by
        simp [D]
      have hB0_abs : |B0.det| = (D : ℝ) * |BΓ.det| := by
        rw [hdet_mul, abs_mul, hD_real, mul_comm]
      have hB0_hadamard : |B0.det| ≤ H_A ^ ((d : ℝ) / 2) := by
        rw [← Matrix.det_transpose]
        refine (hadamard_det_le d B0ᵀ).trans ?_
        have hprod : ∏ s : Fin d, ‖(WithLp.equiv 2 (Fin d → ℝ)).symm (B0ᵀ s)‖ ≤
            ∏ _s : Fin d, Real.sqrt H_A :=
          prod_le_prod_real Finset.univ
            (fun s : Fin d => ‖(WithLp.equiv 2 (Fin d → ℝ)).symm (B0ᵀ s)‖)
            (fun _ : Fin d => Real.sqrt H_A)
            (fun _ _ => norm_nonneg _)
            (fun s _ => by
              have heq : (WithLp.equiv 2 (Fin d → ℝ)).symm (B0ᵀ s) = g (I s) := by
                ext k; rfl
              rw [heq]; exact hgnorm_sqrt (I s))
        refine hprod.trans_eq ?_
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Real.sqrt_eq_rpow,
          ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
        congr 1; ring
      have hD_bound : (D : ℝ) ≤ ((d : ℝ) * H_A / c0) ^ ((d : ℝ) / 2) := by
        have hBΓ_pos : 0 < |BΓ.det| := abs_pos.mpr hBΓ_det
        have h1 : (D : ℝ) * |BΓ.det| ≤ H_A ^ ((d : ℝ) / 2) := by rwa [← hB0_abs]
        have h2 : (D : ℝ) ≤ H_A ^ ((d : ℝ) / 2) / |BΓ.det| := (le_div_iff₀ hBΓ_pos).mpr h1
        refine h2.trans ?_
        have h3 : H_A ^ ((d : ℝ) / 2) / |BΓ.det| ≤
            H_A ^ ((d : ℝ) / 2) / (c0 / (d : ℝ)) ^ ((d : ℝ) / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hcovolΓ
        refine h3.trans_eq ?_
        rw [← Real.div_rpow (by linarith) (by positivity)]
        congr 1; field_simp [hd_pos.ne', hc0.ne']
      -- Every element `y ∈ Γ` has `(D : ℤ) • y ∈ span_ℤ(g ∘ I)` via `M_int.adjugate`!
      have hD_into_L0 : ∀ y : Γ, ∃ a : Fin d → ℤ,
          (D : ℤ) • (y : EuclideanSpace ℝ (Fin d)) = ∑ s : Fin d, (a s : ℝ) • g (I s) := by
        intro y
        let c : Fin d → ℤ := fun t => eΓ.repr y t
        let sgn : ℤ := if 0 ≤ M_int.det then 1 else -1
        have hsgn : sgn * M_int.det = (D : ℤ) := by
          dsimp only [sgn, D]
          split_ifs with h
          · simp [Int.natAbs_of_nonneg h]
          · push Not at h
            have hneg : (M_int.det.natAbs : ℤ) = -M_int.det := Int.ofNat_natAbs_of_nonpos h.le
            linarith
        let a : Fin d → ℤ := fun s => sgn * (M_int.adjugate.mulVec c) s
        refine ⟨a, ?_⟩
        have hmul_adj : (M_int * M_int.adjugate).mulVec c = M_int.det • c := by
          rw [Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
        have hsum_a : ∑ s : Fin d, a s • (⟨g (I s), Submodule.subset_span ⟨I s, rfl⟩⟩ : Γ) =
            (D : ℤ) • y := by
          apply eΓ.repr.injective
          ext t
          simp only [map_sum, map_zsmul, Finsupp.coe_finsetSum, Finsupp.coe_smul,
            Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          have h1 : ∑ s : Fin d, a s * M_int t s = sgn * ((M_int * M_int.adjugate).mulVec c) t := by
            rw [← Matrix.mulVec_mulVec]
            simp only [Matrix.mulVec, dotProduct, a, Finset.mul_sum]
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun x _ => by ring
          change ∑ s : Fin d, a s * M_int t s = (D : ℤ) * c t
          rw [h1, hmul_adj, Pi.smul_apply, smul_eq_mul, ← mul_assoc, hsgn]
        have hval := congrArg (fun v : Γ => (v : EuclideanSpace ℝ (Fin d))) hsum_a
        rw [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at hval
        simpa only [SetLike.val_smul, ← Int.cast_smul_eq_zsmul ℝ] using hval.symm
      -- Cramer helper: if `∑ s, (a s : ℝ) • g (I s) = v`, then `|a s| * |det B0| = |det (B0.updateCol s v)|`
      have hcramer : ∀ (a : Fin d → ℤ) (v : EuclideanSpace ℝ (Fin d)),
          (∑ s : Fin d, (a s : ℝ) • g (I s)) = v →
          ∀ s : Fin d, |(a s : ℝ)| * |B0.det| ≤ ‖v‖ * H_A ^ (((d : ℝ) - 1) / 2) := by
        intro a v hav s
        have hmv : B0.mulVec (fun t => (a t : ℝ)) = fun k => v k := by
          ext k
          have hk := congrArg (fun x : EuclideanSpace ℝ (Fin d) => x k) hav
          simpa [B0, Matrix.mulVec, dotProduct, mul_comm] using hk
        have hcr_vec : B0.cramer (fun k => v k) = B0.det • (fun t => (a t : ℝ)) := by
          have hmul : B0.mulVec (B0.cramer (fun k => v k)) =
              B0.mulVec (B0.det • (fun t => (a t : ℝ))) := by
            rw [Matrix.mulVec_cramer, Matrix.mulVec_smul, hmv]
          have hinv := congrArg (B0⁻¹.mulVec) hmul
          rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
            Matrix.nonsing_inv_mul B0 (isUnit_iff_ne_zero.mpr hB0_det),
            Matrix.one_mulVec, Matrix.one_mulVec] at hinv
        have hcr := congrFun hcr_vec s
        rw [Matrix.cramer_apply] at hcr
        simp only [Pi.smul_apply, smul_eq_mul] at hcr
        have habs : |(a s : ℝ)| * |B0.det| = |(B0.updateCol s (fun k => v k)).det| := by
          rw [← abs_mul, mul_comm, ← hcr]
        rw [habs]
        exact hdet_col_bound v s
      -- For each `j ∉ Set.range I`, construct `w^(j) ∈ ρ.ker` with `‖w^(j)‖_∞ ≤ B_free`
      have hquot_H_covol : H_A ^ ((d : ℝ) / 2) / |BΓ.det| ≤
          ((d : ℝ) * H_A / c0) ^ ((d : ℝ) / 2) := by
        have h1 : H_A ^ ((d : ℝ) / 2) / |BΓ.det| ≤
            H_A ^ ((d : ℝ) / 2) / (c0 / (d : ℝ)) ^ ((d : ℝ) / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hcovolΓ
        refine h1.trans_eq ?_
        rw [← Real.div_rpow (by linarith) (by positivity)]
        congr 1; field_simp [hd_pos.ne', hc0.ne']
      have hwj_exists : ∀ j : Fin r, j ∉ Set.range I →
          ∃ w : Fin r → ℤ, w ∈ ρ.ker ∧
            w j = (D : ℤ) ∧
            (∀ k : Fin r, k ∉ Set.range I → k ≠ j → w k = 0) ∧
            (∀ i : Fin r, (w i).natAbs ≤ B_free) := by
        intro j hj
        obtain ⟨a, ha⟩ := hD_into_L0 ⟨g j, Submodule.subset_span ⟨j, rfl⟩⟩
        let w : Fin r → ℤ := fun i =>
          if i = j then (D : ℤ)
          else if hmem : i ∈ Set.range I then -(a (Classical.choose hmem)) else 0
        have hw_I : ∀ s : Fin d, w (I s) = -(a s) := by
          intro s
          have hne : I s ≠ j := fun h => hj ⟨s, h⟩
          have hmem : I s ∈ Set.range I := ⟨s, rfl⟩
          dsimp only [w]
          rw [ite_eq_right hne, dite_eq_left hmem]
          have hch : Classical.choose hmem = s := I.injective (Classical.choose_spec hmem)
          rw [hch]
        have hw_j : w j = (D : ℤ) := by simp [w]
        have hw_other : ∀ k : Fin r, k ∉ Set.range I → k ≠ j → w k = 0 := by
          intro k hk hkj
          dsimp only [w]
          rw [ite_eq_right hkj, dite_eq_right hk]
        have hw_ker : w ∈ ρ.ker := by
          change ∑ i : Fin r, (w i : ℝ) • g i = 0
          let S_I : Finset (Fin r) := Finset.univ.image I
          have hj_not : j ∉ S_I := by
            simp only [S_I, Finset.mem_image, Finset.mem_univ, true_and]
            exact hj
          have hsplit : ∑ i : Fin r, (w i : ℝ) • g i =
              (w j : ℝ) • g j + ∑ i ∈ S_I, (w i : ℝ) • g i := by
            have hsub : insert j S_I ⊆ Finset.univ := Finset.subset_univ _
            rw [← Finset.sum_subset hsub]
            · rw [Finset.sum_insert hj_not]
            · intro k _ hk
              simp only [Finset.mem_insert, S_I, Finset.mem_image, Finset.mem_univ, true_and,
                not_or] at hk
              have hwk : w k = 0 := hw_other k hk.2 hk.1
              simp [hwk]
          rw [hsplit, hw_j, Finset.sum_image (fun s1 _ s2 _ h => I.injective h)]
          simp only [hw_I, Int.cast_neg, neg_smul, Finset.sum_neg_distrib]
          have ha' : (D : ℝ) • g j = ∑ s : Fin d, (a s : ℝ) • g (I s) := by
            have h1 : (D : ℤ) • g j = ∑ s : Fin d, (a s : ℝ) • g (I s) := ha
            rw [← Int.cast_smul_eq_zsmul ℝ, Int.cast_natCast] at h1
            exact h1
          rw [Int.cast_natCast, ← ha', add_neg_cancel]
        have hw_bound : ∀ i : Fin r, (w i).natAbs ≤ B_free := by
          intro i
          by_cases hij : i = j
          · subst hij
            rw [hw_j]
            have hD_le : (D : ℝ) ≤ (B_free : ℝ) := by
              have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
              have h1 := hD_bound.trans hratio_d_le
              nlinarith [hB_ge_real]
            exact_mod_cast hD_le
          · by_cases hiI : i ∈ Set.range I
            · obtain ⟨s, rfl⟩ := hiI
              rw [hw_I s, Int.natAbs_neg]
              have hcr := hcramer a ((D : ℤ) • g j) ha.symm s
              have hnorm_v : ‖(D : ℤ) • g j‖ ≤ (D : ℝ) * Real.sqrt H_A := by
                rw [← Int.cast_smul_eq_zsmul ℝ, Int.cast_natCast, norm_smul, Real.norm_natCast]
                exact mul_le_mul_of_nonneg_left (hgnorm_sqrt j) (Nat.cast_nonneg D)
              have hpow_combine : Real.sqrt H_A * H_A ^ (((d : ℝ) - 1) / 2) = H_A ^ ((d : ℝ) / 2) := by
                rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by linarith)]
                congr 1; ring
              have hnum : |(a s : ℝ)| * ((D : ℝ) * |BΓ.det|) ≤ (D : ℝ) * H_A ^ ((d : ℝ) / 2) := by
                rw [← hB0_abs]
                calc |(a s : ℝ)| * |B0.det|
                    ≤ ‖(D : ℤ) • g j‖ * H_A ^ (((d : ℝ) - 1) / 2) := hcr
                  _ ≤ ((D : ℝ) * Real.sqrt H_A) * H_A ^ (((d : ℝ) - 1) / 2) :=
                      mul_le_mul_of_nonneg_right hnorm_v (by positivity)
                  _ = (D : ℝ) * (Real.sqrt H_A * H_A ^ (((d : ℝ) - 1) / 2)) := by ring
                  _ = (D : ℝ) * H_A ^ ((d : ℝ) / 2) := by rw [hpow_combine]
              have hD_posR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
              have hBΓ_pos : 0 < |BΓ.det| := abs_pos.mpr hBΓ_det
              have ha_le : |(a s : ℝ)| ≤ H_A ^ ((d : ℝ) / 2) / |BΓ.det| := by
                rw [le_div_iff₀ hBΓ_pos]
                nlinarith
              have ha_B : ((a s).natAbs : ℝ) ≤ (B_free : ℝ) := by
                have hcast : ((a s).natAbs : ℝ) = |(a s : ℝ)| := by simp
                rw [hcast]
                have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
                have h1 := ha_le.trans (hquot_H_covol.trans hratio_d_le)
                nlinarith [hB_ge_real]
              exact_mod_cast ha_B
            · rw [hw_other i hiI hij]
              simp
        exact ⟨w, hw_ker, hw_j, hw_other, hw_bound⟩
      -- Now reduce an arbitrary `u ∈ ρ.ker` modulo the chosen `w^(j)` (`j ∉ range I`)
      intro u hu
      let outside : Finset (Fin r) := Finset.univ.filter (fun j => j ∉ Set.range I)
      choose ws hws_ker hws_j hws_other hws_bound using hwj_exists
      let comb : Fin r → ℤ :=
        ∑ j ∈ outside.attach, (u j.1 / (D : ℤ)) • ws j.1 (Finset.mem_filter.mp j.2).2
      have hcomb_mem : comb ∈ AddSubgroup.closure
          {w : Fin r → ℤ | w ∈ ρ.ker ∧ ∀ i : Fin r, (w i).natAbs ≤ B_free} := by
        refine AddSubgroup.sum_mem _ fun j _ => AddSubgroup.zsmul_mem _ ?_ _
        exact AddSubgroup.subset_closure
          ⟨hws_ker j.1 (Finset.mem_filter.mp j.2).2, hws_bound j.1 (Finset.mem_filter.mp j.2).2⟩
      have hcomb_ker : comb ∈ ρ.ker :=
        (AddSubgroup.closure_le _).mpr (fun w hw => hw.1) hcomb_mem
      let u' : Fin r → ℤ := u - comb
      have hu'_ker : u' ∈ ρ.ker := ρ.ker.sub_mem hu hcomb_ker
      -- Show `0 ≤ u' j < D` for every `j ∉ range I`
      have hu'_out : ∀ j : Fin r, j ∉ Set.range I → 0 ≤ u' j ∧ u' j < (D : ℤ) := by
        intro j hj
        have hj_mem : j ∈ outside := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
        have hcomb_j : comb j = (u j / (D : ℤ)) * (D : ℤ) := by
          dsimp only [comb]
          rw [Finset.sum_apply]
          rw [Finset.sum_eq_single ⟨j, hj_mem⟩]
          · simp [hws_j j hj]
          · intro ⟨k, hk⟩ _ hne
            have hkj : k ≠ j := fun h => hne (Subtype.ext h)
            simp [hws_other k (Finset.mem_filter.mp hk).2 j hj hkj.symm]
          · intro h; exact absurd (Finset.mem_attach outside ⟨j, hj_mem⟩) h
        have hu'j : u' j = u j % (D : ℤ) := by
          change u j - comb j = u j % (D : ℤ)
          rw [hcomb_j]
          have := Int.emod_add_mul_ediv (u j) (D : ℤ)
          linarith
        rw [hu'j]
        have hDposZ : (0 : ℤ) < (D : ℤ) := by exact_mod_cast hD_pos
        exact ⟨Int.emod_nonneg (u j) hDposZ.ne', Int.emod_lt_of_pos (u j) hDposZ⟩
      -- Show `∀ i : Fin r, (u' i).natAbs ≤ B_free`
      have hu'_bound : ∀ i : Fin r, (u' i).natAbs ≤ B_free := by
        intro i
        by_cases hiI : i ∈ Set.range I
        · obtain ⟨s, rfl⟩ := hiI
          -- `∑ t, u' (I t) • g (I t) = - ∑ j ∈ outside, u' j • g j`
          let v : EuclideanSpace ℝ (Fin d) := -(∑ j ∈ outside, (u' j : ℝ) • g j)
          have hsum_eq : ∑ t : Fin d, (u' (I t) : ℝ) • g (I t) = v := by
            have h0 : ∑ k : Fin r, (u' k : ℝ) • g k = 0 := hu'_ker
            let S_I : Finset (Fin r) := Finset.univ.image I
            have hdisj : Disjoint S_I outside := by
              rw [Finset.disjoint_left]
              intro k hk1 hk2
              simp only [S_I, Finset.mem_image, Finset.mem_univ, true_and] at hk1
              exact (Finset.mem_filter.mp hk2).2 hk1
            have hunion : S_I ∪ outside = Finset.univ := by
              ext k
              simp only [Finset.mem_union, S_I, Finset.mem_image, Finset.mem_univ, true_and,
                outside, Finset.mem_filter, iff_true]
              exact em (k ∈ Set.range I)
            rw [← hunion, Finset.sum_union hdisj] at h0
            rw [Finset.sum_image (fun s1 _ s2 _ h => I.injective h)] at h0
            exact eq_neg_of_add_eq_zero_left h0
          have hcr := hcramer (fun t => u' (I t)) v hsum_eq s
          have hout_card : outside.card ≤ r := by
            calc outside.card ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_le_univ _
              _ = r := Fintype.card_fin r
          have hv_norm : ‖v‖ ≤ (r : ℝ) * (D : ℝ) * Real.sqrt H_A := by
            dsimp only [v]
            rw [norm_neg]
            calc ‖∑ j ∈ outside, (u' j : ℝ) • g j‖
                ≤ ∑ j ∈ outside, ‖(u' j : ℝ) • g j‖ := norm_sum_le _ _
              _ ≤ ∑ _j ∈ outside, (D : ℝ) * Real.sqrt H_A := by
                  refine Finset.sum_le_sum fun j hj => ?_
                  rw [norm_smul, Real.norm_eq_abs]
                  have hbounds := hu'_out j (Finset.mem_filter.mp hj).2
                  have habs_le : |(u' j : ℝ)| ≤ (D : ℝ) := by
                    rw [abs_of_nonneg (by exact_mod_cast hbounds.1)]
                    exact_mod_cast hbounds.2.le
                  exact mul_le_mul habs_le (hgnorm_sqrt j) (norm_nonneg _) (Nat.cast_nonneg D)
              _ = (outside.card : ℝ) * ((D : ℝ) * Real.sqrt H_A) := by simp
              _ ≤ (r : ℝ) * ((D : ℝ) * Real.sqrt H_A) := by
                  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                  exact_mod_cast hout_card
              _ = (r : ℝ) * (D : ℝ) * Real.sqrt H_A := by ring
          have hpow_combine : Real.sqrt H_A * H_A ^ (((d : ℝ) - 1) / 2) = H_A ^ ((d : ℝ) / 2) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by linarith)]
            congr 1; ring
          have hnum : |(u' (I s) : ℝ)| * ((D : ℝ) * |BΓ.det|) ≤
              (r : ℝ) * (D : ℝ) * H_A ^ ((d : ℝ) / 2) := by
            rw [← hB0_abs]
            calc |(u' (I s) : ℝ)| * |B0.det|
                ≤ ‖v‖ * H_A ^ (((d : ℝ) - 1) / 2) := hcr
              _ ≤ ((r : ℝ) * (D : ℝ) * Real.sqrt H_A) * H_A ^ (((d : ℝ) - 1) / 2) :=
                  mul_le_mul_of_nonneg_right hv_norm (by positivity)
              _ = (r : ℝ) * (D : ℝ) * (Real.sqrt H_A * H_A ^ (((d : ℝ) - 1) / 2)) := by ring
              _ = (r : ℝ) * (D : ℝ) * H_A ^ ((d : ℝ) / 2) := by rw [hpow_combine]
          have hD_posR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
          have hBΓ_pos : 0 < |BΓ.det| := abs_pos.mpr hBΓ_det
          have hu'_le : |(u' (I s) : ℝ)| ≤ (r : ℝ) * (H_A ^ ((d : ℝ) / 2) / |BΓ.det|) := by
            rw [mul_div_assoc', le_div_iff₀ hBΓ_pos]
            nlinarith
          have hu'_B : ((u' (I s)).natAbs : ℝ) ≤ (B_free : ℝ) := by
            have hcast : ((u' (I s)).natAbs : ℝ) = |(u' (I s) : ℝ)| := by simp
            rw [hcast]
            refine hu'_le.trans ?_
            refine (mul_le_mul_of_nonneg_left (hquot_H_covol.trans hratio_d_le) hr_pos.le).trans hB_ge_real
          exact_mod_cast hu'_B
        · have hbounds := hu'_out i hiI
          have hleD : (u' i).natAbs ≤ D := by
            have : ((u' i).natAbs : ℤ) = u' i := Int.natAbs_of_nonneg hbounds.1
            omega
          have hD_le : (D : ℝ) ≤ (B_free : ℝ) := by
            have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
            have h1 := hD_bound.trans hratio_d_le
            nlinarith [hB_ge_real]
          exact hleD.trans (by exact_mod_cast hD_le)
      have hu'_mem : u' ∈ AddSubgroup.closure
          {w : Fin r → ℤ | w ∈ ρ.ker ∧ ∀ i : Fin r, (w i).natAbs ≤ B_free} :=
        AddSubgroup.subset_closure ⟨hu'_ker, hu'_bound⟩
      have hu_eq : u = u' + comb := by simp [u']
      rw [hu_eq]
      exact AddSubgroup.add_mem _ hu'_mem hcomb_mem

/-- Appendix A, Steps 3--4 and Lemma 4.1(b). -/
theorem minkowski_hadamard_relation_lattice_box_impl :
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
      4 * D ^ 2 / (r_inf : ℝ) ≤ ∑ v : Fin r_inf, (n_v v * L_v v) ^ 2) := by
  refine ⟨hadamard_det_le, minkowski_cube_covolume_lower, minkowski_hadamard_box_main, ?_, ?_⟩
  · -- Part 4: Lemma 4.1(b) Bézout/gcd membership reduction
    intro G _ r g x
    let ρ := intLinearComb g
    let ρExt := intLinearCombExt g x
    constructor
    · constructor
      · rintro ⟨v0, hv0⟩
        refine ⟨Fin.snoc (α := fun _ => ℤ) v0 (-1), ?_, by simp⟩
        change (∑ i : Fin r, Fin.snoc (α := fun _ => ℤ) v0 (-1) i.castSucc • g i) +
            Fin.snoc (α := fun _ => ℤ) v0 (-1) (Fin.last r) • x = 0
        simp only [Fin.snoc_castSucc, Fin.snoc_last, neg_smul, one_zsmul]
        change ρ v0 + -x = 0
        rw [hv0, add_neg_cancel]
      · rintro ⟨w, hwker, hwlast⟩
        refine ⟨fun i => w i.castSucc, ?_⟩
        have h0 : (∑ i : Fin r, w i.castSucc • g i) + w (Fin.last r) • x = 0 := hwker
        rw [hwlast, neg_smul, one_zsmul] at h0
        change ρ (fun i => w i.castSucc) + -x = 0 at h0
        exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using h0)
    · intro v0 hv0
      ext v
      simp only [Set.mem_ofPred_eq, AddMonoidHom.mem_ker, map_sub, sub_eq_zero, hv0]
  · -- Part 5: Archimedean Cauchy--Schwarz unit-lattice floor
    intro r_inf D n_v L_v hr hD hsum
    have hr_pos : (0 : ℝ) < (r_inf : ℝ) := by positivity
    have hcs : (∑ v : Fin r_inf, |n_v v * L_v v|) ^ 2 ≤
        (r_inf : ℝ) * ∑ v : Fin r_inf, (n_v v * L_v v) ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin r_inf))
        (fun _ => (1 : ℝ)) (fun v => |n_v v * L_v v|)
      simpa [mul_pow, sq_abs] using h
    have hsq : (2 * D) ^ 2 ≤ (∑ v : Fin r_inf, |n_v v * L_v v|) ^ 2 :=
      pow_le_pow_left₀ (by linarith) hsum 2
    rw [div_le_iff₀ hr_pos]
    nlinarith

end SkolemSemiabelian
