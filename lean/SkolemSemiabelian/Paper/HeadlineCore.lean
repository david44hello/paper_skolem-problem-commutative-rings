/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import SkolemSemiabelian.Defs.Core
public import SkolemSemiabelian.Defs.Inputs
public import SkolemSemiabelian.Torus.HyperplaneBounds
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
public import Mathlib.Tactic

/-!
# Non-Vacuity Witnesses and Core Headline Theorem Deductions

Unconditional non-vacuity witnesses (`nv_vojta_semiabelian_inputs`,
`nv_positive_char_skolem_input`) and non-circular strong-induction proofs of:
- Theorem 1A (`thm_1A_number_field_semiabelian_mordell_lang`)
- Theorem 1 (`thm_1_unrestricted_semiabelian_mordell_lang`)
- Theorem 2(a) (`thm_2a_skolem_mahler_lech_torsion_free`)
- Theorem 4(a)--(b) (`thm_4_s_integral_points_and_s_unit_equations`)
-/

@[expose] public section

namespace SkolemSemiabelian

universe u

open scoped BigOperators Matrix

/-! ### Part 1: Helper Lemmas for Finite Coset Unions and Semilinear Sets -/

lemma isFiniteCosetUnion_empty {r : ℕ} : IsFiniteCosetUnion (∅ : Set (Fin r → ℤ)) :=
  ⟨[], by simp⟩

lemma isFiniteCosetUnion_union {r : ℕ} {S T : Set (Fin r → ℤ)}
    (hS : IsFiniteCosetUnion S) (hT : IsFiniteCosetUnion T) :
    IsFiniteCosetUnion (S ∪ T) := by
  obtain ⟨L1, rfl⟩ := hS
  obtain ⟨L2, rfl⟩ := hT
  refine ⟨L1 ++ L2, ?_⟩
  ext z
  simp [List.mem_append, or_and_right, exists_or]

lemma isFiniteCosetUnion_biUnion_list {α : Type*} {r : ℕ} (L : List α)
    (f : α → Set (Fin r → ℤ)) (hf : ∀ a ∈ L, IsFiniteCosetUnion (f a)) :
    IsFiniteCosetUnion (⋃ a ∈ L, f a) := by
  induction L with
  | nil => simpa using isFiniteCosetUnion_empty
  | cons a tl ih =>
    have hcons : (⋃ x ∈ (a :: tl), f x) = f a ∪ ⋃ x ∈ tl, f x := by
      ext z; simp
    rw [hcons]
    exact isFiniteCosetUnion_union (hf a (by simp)) (ih fun x hx => hf x (by simp [hx]))

lemma isFiniteCosetUnion_biUnion_finset {α : Type*} {r : ℕ} (S : Finset α)
    (f : α → Set (Fin r → ℤ)) (hf : ∀ a ∈ S, IsFiniteCosetUnion (f a)) :
    IsFiniteCosetUnion (⋃ a ∈ S, f a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using isFiniteCosetUnion_empty
  | @insert a t ha ih =>
    have hins : (⋃ x ∈ insert a t, f x) = f a ∪ ⋃ x ∈ t, f x := by
      ext z; simp
    rw [hins]
    exact isFiniteCosetUnion_union (hf a (Finset.mem_insert_self a t))
      (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))

lemma isSemilinear_empty : IsSemilinear (∅ : Set ℕ) := ⟨[], by simp⟩

lemma isSemilinear_univ : IsSemilinear (Set.univ : Set ℕ) := by
  refine ⟨[(0, 1)], ?_⟩
  ext n
  simp [arithProg]

lemma isSemilinear_union {S T : Set ℕ} (hS : IsSemilinear S) (hT : IsSemilinear T) :
    IsSemilinear (S ∪ T) := by
  obtain ⟨L1, rfl⟩ := hS
  obtain ⟨L2, rfl⟩ := hT
  refine ⟨L1 ++ L2, ?_⟩
  ext n
  simp [List.mem_append, or_and_right, exists_or]

lemma isSemilinear_inter_arithProg (a1 h1 a2 h2 : ℕ) :
    IsSemilinear (arithProg a1 h1 ∩ arithProg a2 h2) := by
  classical
  by_cases hne : (arithProg a1 h1 ∩ arithProg a2 h2).Nonempty
  · let n0 : ℕ := Nat.find hne
    have hn0 : n0 ∈ arithProg a1 h1 ∩ arithProg a2 h2 := Nat.find_spec hne
    have hmin : ∀ m, m ∈ arithProg a1 h1 ∩ arithProg a2 h2 → n0 ≤ m :=
      fun m hm => Nat.find_min' hne hm
    obtain ⟨k1, hk1⟩ := hn0.1
    obtain ⟨k2, hk2⟩ := hn0.2
    by_cases h10 : h1 = 0
    · subst h10
      have hn0a1 : n0 = a1 := by simpa using hk1
      refine ⟨[(a1, 0)], ?_⟩
      ext n
      simp only [List.mem_singleton, Set.iUnion_iUnion_eq_left, arithProg, zero_mul, add_zero,
        Set.mem_inter_iff, Set.mem_ofPred_eq, exists_const]
      constructor
      · rintro ⟨rfl, _⟩; rfl
      · rintro rfl; exact ⟨rfl, k2, hn0a1 ▸ hk2⟩
    · by_cases h20 : h2 = 0
      · subst h20
        have hn0a2 : n0 = a2 := by simpa using hk2
        refine ⟨[(a2, 0)], ?_⟩
        ext n
        simp only [List.mem_singleton, Set.iUnion_iUnion_eq_left, arithProg, zero_mul, add_zero,
          Set.mem_inter_iff, Set.mem_ofPred_eq, exists_const]
        constructor
        · rintro ⟨_, rfl⟩; rfl
        · rintro rfl; exact ⟨⟨k1, hn0a2 ▸ hk1⟩, rfl⟩
      · refine ⟨[(n0, Nat.lcm h1 h2)], ?_⟩
        ext n
        simp only [List.mem_singleton, Set.iUnion_iUnion_eq_left, Set.mem_inter_iff,
          arithProg, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨⟨j1, hj1⟩, ⟨j2, hj2⟩⟩
          have hle : n0 ≤ n := hmin n ⟨⟨j1, hj1⟩, ⟨j2, hj2⟩⟩
          have hd1 : h1 ∣ (n - n0) := by
            have hkj : k1 ≤ j1 := by nlinarith [Nat.pos_of_ne_zero h10]
            exact ⟨j1 - k1, by rw [Nat.mul_sub_left_distrib]; omega⟩
          have hd2 : h2 ∣ (n - n0) := by
            have hkj : k2 ≤ j2 := by nlinarith [Nat.pos_of_ne_zero h20]
            exact ⟨j2 - k2, by rw [Nat.mul_sub_left_distrib]; omega⟩
          obtain ⟨q, hq⟩ := Nat.lcm_dvd hd1 hd2
          exact ⟨q, by omega⟩
        · rintro ⟨q, rfl⟩
          obtain ⟨m1, hm1⟩ := Nat.dvd_lcm_left h1 h2
          obtain ⟨m2, hm2⟩ := Nat.dvd_lcm_right h1 h2
          exact ⟨⟨k1 + m1 * q, by rw [hk1, hm1]; ring⟩, ⟨k2 + m2 * q, by rw [hk2, hm2]; ring⟩⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact isSemilinear_empty

lemma isSemilinear_inter {S T : Set ℕ} (hS : IsSemilinear S) (hT : IsSemilinear T) :
    IsSemilinear (S ∩ T) := by
  obtain ⟨L1, rfl⟩ := hS
  obtain ⟨L2, rfl⟩ := hT
  induction L1 with
  | nil => simpa using isSemilinear_empty
  | cons p1 tl1 ih1 =>
    have hsplit : ((⋃ p ∈ (p1 :: tl1), arithProg p.1 p.2) ∩ (⋃ q ∈ L2, arithProg q.1 q.2)) =
        (arithProg p1.1 p1.2 ∩ ⋃ q ∈ L2, arithProg q.1 q.2) ∪
        ((⋃ p ∈ tl1, arithProg p.1 p.2) ∩ ⋃ q ∈ L2, arithProg q.1 q.2) := by
      ext n
      simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_iUnion, List.mem_cons]
      constructor
      · rintro ⟨⟨p, rfl | hp, hnp⟩, h2⟩
        · exact Or.inl ⟨hnp, h2⟩
        · exact Or.inr ⟨⟨p, hp, hnp⟩, h2⟩
      · rintro (⟨h1, h2⟩ | ⟨⟨p, hp, hnp⟩, h2⟩)
        · exact ⟨⟨p1, Or.inl rfl, h1⟩, h2⟩
        · exact ⟨⟨p, Or.inr hp, hnp⟩, h2⟩
    rw [hsplit]
    refine isSemilinear_union ?_ ih1
    clear ih1 hsplit
    induction L2 with
    | nil => simpa using isSemilinear_empty
    | cons p2 tl2 ih2 =>
      have hsplit2 : (arithProg p1.1 p1.2 ∩ ⋃ q ∈ (p2 :: tl2), arithProg q.1 q.2) =
          (arithProg p1.1 p1.2 ∩ arithProg p2.1 p2.2) ∪
          (arithProg p1.1 p1.2 ∩ ⋃ q ∈ tl2, arithProg q.1 q.2) := by
        ext n
        simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_iUnion, List.mem_cons]
        constructor
        · rintro ⟨h1, q, rfl | hq, hnq⟩
          · exact Or.inl ⟨h1, hnq⟩
          · exact Or.inr ⟨h1, q, hq, hnq⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, q, hq, hnq⟩)
          · exact ⟨h1, p2, Or.inl rfl, h2⟩
          · exact ⟨h1, q, Or.inr hq, hnq⟩
      rw [hsplit2]
      exact isSemilinear_union (isSemilinear_inter_arithProg p1.1 p1.2 p2.1 p2.2) ih2

lemma isSemilinear_biInter_finset {α : Type*} (S : Finset α) (f : α → Set ℕ)
    (hf : ∀ a ∈ S, IsSemilinear (f a)) :
    IsSemilinear (⋂ a ∈ S, f a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using isSemilinear_univ
  | @insert a t ha ih =>
    have hins : (⋂ x ∈ insert a t, f x) = f a ∩ ⋂ x ∈ t, f x := by
      ext n; simp
    rw [hins]
    exact isSemilinear_inter (hf a (Finset.mem_insert_self a t))
      (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))

lemma isPNormal_of_isSemilinear {p : ℕ} {S : Set ℕ} (hS : IsSemilinear S) : IsPNormal p S := by
  obtain ⟨L, rfl⟩ := hS
  refine ⟨L.map (fun q => arithProg q.1 q.2), ?_, ?_⟩
  · intro T hT
    rw [List.mem_map] at hT
    obtain ⟨⟨a, h⟩, _, rfl⟩ := hT
    exact Or.inl ⟨a, h, rfl⟩
  · ext n
    simp

/-! ### Part 2: Non-Vacuity Consistency Witnesses (`nv_*`) -/

private abbrev nvG : Bool → Type
  | false => ℤ
  | true => PUnit

private instance nvG_grp : ∀ b, AddCommGroup (nvG b)
  | false => inferInstanceAs (AddCommGroup ℤ)
  | true => inferInstanceAs (AddCommGroup PUnit)

private abbrev nvSubvar : Bool → Type
  | false => Option (Option ℤ)
  | true => Bool

private def nvCarrier : ∀ {b : Bool}, nvSubvar b → Set (nvG b)
  | false, none => ∅
  | false, some none => Set.univ
  | false, some (some x) => {x}
  | true, false => ∅
  | true, true => Set.univ

private def nvDim : ∀ {b : Bool}, nvSubvar b → ℕ
  | false, some none => 1
  | false, _ => 0
  | true, _ => 0

private def nvIsIntegral : ∀ {b : Bool}, nvSubvar b → Prop
  | false, none => False
  | false, some _ => True
  | true, false => False
  | true, true => True

private def nvHasPosStab : ∀ {b : Bool}, nvSubvar b → Prop
  | false, some none => True
  | false, _ => False
  | true, _ => False

private def nvPosSubgroup : Bool → Type
  | false => PUnit
  | true => PEmpty

private def nvSubgrpCarrier : ∀ {b : Bool}, nvPosSubgroup b → AddSubgroup (nvG b)
  | false, PUnit.unit => (⊤ : AddSubgroup ℤ)
  | true, h => h.elim

private def nvComponents : ∀ {b : Bool}, nvSubvar b → List (nvSubvar b)
  | false, none => []
  | false, some o => [some o]
  | true, false => []
  | true, true => [true]

/-- Concrete non-vacuity witness showing `VojtaSemiabelianInputs` and
`TranscendenceLiftInputs` are genuinely inhabited. -/
theorem nv_vojta_semiabelian_inputs_impl :
    Nonempty VojtaSemiabelianInputs.{0} ∧ Nonempty TranscendenceLiftInputs.{0} := by
  classical
  constructor
  · refine ⟨{
      Idx := Bool
      G := nvG
      grp := nvG_grp
      IntPts := fun _ => Set.univ
      Subvar := nvSubvar
      carrier := @nvCarrier
      dim := @nvDim
      isIntegral := @nvIsIntegral
      hasPosStab := @nvHasPosStab
      PosSubgroup := nvPosSubgroup
      subgrpCarrier := @nvSubgrpCarrier
      components := @nvComponents
      components_cover := fun {b} X => by
        cases b with
        | false =>
          cases X with
          | none => simp [nvCarrier, nvComponents]
          | some o =>
            cases o <;>
              (ext g; simp [nvComponents, nvCarrier])
        | true =>
          cases X with
          | false => simp [nvCarrier, nvComponents]
          | true => ext g; simp [nvComponents, nvCarrier]
      components_integral := fun {b} X W hW => by
        cases b with
        | false =>
          cases X with
          | none => simp [nvComponents] at hW
          | some o =>
            simp only [nvComponents, List.mem_singleton] at hW
            subst hW
            exact ⟨trivial, le_rfl⟩
        | true =>
          cases X with
          | false => simp [nvComponents] at hW
          | true =>
            simp only [nvComponents, List.mem_singleton] at hW
            subst hW
            exact ⟨trivial, le_rfl⟩
      dim_zero_singleton := fun {b} W hInt hdim => by
        cases b with
        | false =>
          cases W with
          | none => exact hInt.elim
          | some o =>
            cases o with
            | none => simp [nvDim] at hdim
            | some x => exact ⟨x, rfl⟩
        | true =>
          cases W with
          | false => exact hInt.elim
          | true =>
            refine ⟨PUnit.unit, ?_⟩
            ext ⟨⟩
            exact ⟨fun _ => rfl, fun _ => trivial⟩
      quotientDrop := fun {b} W hInt hdim hstab => by
        cases b with
        | false =>
          cases W with
          | none => exact hInt.elim
          | some o =>
            cases o with
            | none =>
              refine ⟨true, 0, PUnit.unit, true, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · intro ⟨⟩; exact ⟨0, rfl⟩
              · intro g
                exact ⟨fun _ => rfl, fun _ => trivial⟩
              · intro _ _; trivial
              · intro H'; exact H'.elim
              · simp [nvDim]
              · intro g; simp [nvCarrier]
            | some _ => exact hstab.elim
        | true => exact hstab.elim
      vojtaDrop := fun {b} W hInt hdim hnostab => by
        cases b with
        | false =>
          cases W with
          | none => exact hInt.elim
          | some o =>
            cases o with
            | none => exact (hnostab trivial).elim
            | some _ => simp [nvDim] at hdim
        | true => simp [nvDim] at hdim
      singletonCoset := fun {b} r b0 g x0 => by
        by_cases hex : ∃ z0 : Fin r → ℤ, evalAffineGroup b0 g z0 = x0
        · obtain ⟨z0, hz0⟩ := hex
          refine ⟨[⟨z0, (intLinearComb g).ker⟩], ?_⟩
          ext z
          simp only [returnSet, Set.mem_ofPred_eq, List.mem_singleton, Set.iUnion_iUnion_eq_left,
            IntCoset.toSet, AddMonoidHom.mem_ker, map_sub, sub_eq_zero]
          have heq : ∀ w : Fin r → ℤ, evalAffineGroup b0 g w = b0 + intLinearComb g w :=
            fun _ => rfl
          rw [heq z, ← hz0, heq z0]
          exact add_right_inj b0
        · refine ⟨[], ?_⟩
          ext z
          simp only [returnSet, Set.mem_ofPred_eq, List.not_mem_nil, Set.iUnion_of_empty,
            Set.iUnion_empty, Set.mem_empty_iff_false, iff_false]
          intro h
          exact hex ⟨z, h⟩
    }⟩
  · refine ⟨{
      Target := fun _ => PUnit
      returnOf := fun _ => Set.univ
      pullback := fun _ _ _ => PUnit.unit
      pullback_spec := fun _ _ _ _ => Iff.rfl
      rank_zero := fun _ => ⟨[⟨0, ⊤⟩], by ext z; simp [IntCoset.toSet]⟩
      exists_cert_modulus := fun _ _ => ⟨1, Set.univ, le_rfl, Set.Subset.rfl,
        fun _ _ => Or.inl (fun _ _ => trivial)⟩
    }⟩

/-- Concrete non-vacuity witness for `PositiveCharSkolemInput (ZMod 2) 2` via pigeonhole
ultimate periodicity of linear recurrences over finite rings. -/
theorem nv_positive_char_skolem_input_impl :
    Nonempty (PositiveCharSkolemInput (ZMod 2) 2) := by
  refine ⟨{
    he := by decide
    char_ann := by decide
    primes := [2]
    primes_dvd := by
      intro p hp
      simp only [List.mem_singleton] at hp
      subst hp
      exact ⟨Nat.prime_two, dvd_rfl⟩
    zeroSet_pNormal := by
      intro d c u hu
      let state : ℕ → (Fin d → ZMod 2) := fun n i => u (n + i.val)
      obtain ⟨m1, m2, hne, hst⟩ := Finite.exists_ne_map_eq_of_infinite state
      obtain ⟨a, b, hab, hst_ab⟩ : ∃ a b : ℕ, a < b ∧ state a = state b := by
        rcases lt_or_gt_of_ne hne with h | h
        · exact ⟨m1, m2, h, hst⟩
        · exact ⟨m2, m1, h, hst.symm⟩
      have hper_t : ∀ t : ℕ, u (a + t) = u (b + t) := by
        intro t
        induction t using Nat.strong_induction_on with
        | h t ih =>
          by_cases hlt : t < d
          · exact congrFun hst_ab ⟨t, hlt⟩
          · obtain ⟨k, rfl⟩ : ∃ k, t = k + d := ⟨t - d, by omega⟩
            have h1 : a + (k + d) = (a + k) + d := by omega
            have h2 : b + (k + d) = (b + k) + d := by omega
            rw [h1, h2, hu (a + k), hu (b + k)]
            refine Finset.sum_congr rfl fun i _ => ?_
            have h3 : a + k + i.val = a + (k + i.val) := by omega
            have h4 : b + k + i.val = b + (k + i.val) := by omega
            rw [h3, h4, ih (k + i.val) (by omega)]
      let P : ℕ := b - a
      have hP_pos : 0 < P := by omega
      have hshift : ∀ n : ℕ, a ≤ n → u (n + P) = u n := by
        intro n hn
        have h1 : n = a + (n - a) := by omega
        have h2 : n + P = b + (n - a) := by omega
        rw [h2, ← hper_t (n - a), ← h1]
      have hmult : ∀ (r k : ℕ), u (a + r + P * k) = u (a + r) := by
        intro r k
        induction k with
        | zero => simp
        | succ k ih =>
          have hstep : a + r + P * (k + 1) = (a + r + P * k) + P := by ring
          rw [hstep, hshift (a + r + P * k) (by omega), ih]
      let prefList : List (ℕ × ℕ) :=
        ((Finset.range a).filter (fun n => u n = 0)).toList.map (fun n => (n, 0))
      let perList : List (ℕ × ℕ) :=
        ((Finset.range P).filter (fun r => u (a + r) = 0)).toList.map (fun r => (a + r, P))
      have hsemi : IsSemilinear (zeroSet u) := by
        refine ⟨prefList ++ perList, ?_⟩
        ext n
        simp only [zeroSet, Set.mem_ofPred_eq, List.mem_append, Set.mem_iUnion, exists_prop]
        constructor
        · intro hn
          by_cases hlt : n < a
          · refine ⟨(n, 0), Or.inl ?_, ⟨0, by simp⟩⟩
            simp only [prefList, List.mem_map, Finset.mem_toList, Finset.mem_filter,
              Finset.mem_range]
            exact ⟨n, ⟨hlt, hn⟩, rfl⟩
          · let r : ℕ := (n - a) % P
            let k : ℕ := (n - a) / P
            have hr_lt : r < P := Nat.mod_lt (n - a) hP_pos
            have hn_eq : n = a + r + P * k := by
              have hdiv := Nat.div_add_mod (n - a) P
              dsimp only [r, k]
              omega
            have hur : u (a + r) = 0 := by
              rw [← hmult r k, ← hn_eq]
              exact hn
            refine ⟨(a + r, P), Or.inr ?_, ⟨k, hn_eq⟩⟩
            simp only [perList, List.mem_map, Finset.mem_toList, Finset.mem_filter,
              Finset.mem_range]
            exact ⟨r, ⟨hr_lt, hur⟩, rfl⟩
        · rintro ⟨⟨x, h⟩, hmem, ⟨k, rfl⟩⟩
          rcases hmem with hmem | hmem
          · simp only [prefList, List.mem_map, Finset.mem_toList, Finset.mem_filter,
              Finset.mem_range] at hmem
            obtain ⟨m, ⟨_, hm0⟩, hpair⟩ := hmem
            simp only [Prod.mk.injEq] at hpair
            rcases hpair with ⟨rfl, rfl⟩
            simpa using hm0
          · simp only [perList, List.mem_map, Finset.mem_toList, Finset.mem_filter,
              Finset.mem_range] at hmem
            obtain ⟨r, ⟨_, hr0⟩, hpair⟩ := hmem
            simp only [Prod.mk.injEq] at hpair
            rcases hpair with ⟨rfl, rfl⟩
            rw [hmult r k]
            exact hr0
      refine ⟨[(2, zeroSet u)], ?_, by simp⟩
      intro entry hentry
      simp only [List.mem_singleton] at hentry
      subst hentry
      exact ⟨by simp, isPNormal_of_isSemilinear hsemi⟩
  }⟩

/-! ### Part 3: Headline Theorems 1A, 1, 2(a), and 4 -/

/-- Theorem 1A (Number-field effective semiabelian Mordell--Lang) by genuine strong
induction on `dim X`. -/
theorem thm_1A_number_field_semiabelian_mordell_lang_impl
    (sys : VojtaSemiabelianInputs.{u}) (idx : sys.Idx) (X : sys.Subvar idx)
    (r : ℕ) (b : sys.G idx) (g : Fin r → sys.G idx)
    (hInt : ∀ z : Fin r → ℤ, evalAffineGroup b g z ∈ sys.IntPts idx) :
    IsFiniteCosetUnion (returnSet b g (sys.carrier X)) := by
  classical
  have hmain : ∀ d : ℕ,
      ∀ (idx : sys.Idx) (X : sys.Subvar idx), sys.dim X ≤ d →
        ∀ (b : sys.G idx) (g : Fin r → sys.G idx),
          (∀ z : Fin r → ℤ, evalAffineGroup b g z ∈ sys.IntPts idx) →
          IsFiniteCosetUnion (returnSet b g (sys.carrier X)) := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro idx X hdim b g hInt
      have hcov : returnSet b g (sys.carrier X) =
          ⋃ W ∈ sys.components X, returnSet b g (sys.carrier W) := by
        ext z
        simp only [returnSet, Set.mem_ofPred_eq, Set.mem_iUnion]
        rw [sys.components_cover X]
        simp
      rw [hcov]
      refine isFiniteCosetUnion_biUnion_list (sys.components X)
        (fun W => returnSet b g (sys.carrier W)) fun W hW => ?_
      obtain ⟨hWint, hWdim⟩ := sys.components_integral X W hW
      by_cases hW0 : sys.dim W = 0
      · obtain ⟨x0, hx0⟩ := sys.dim_zero_singleton W hWint hW0
        rw [hx0]
        exact sys.singletonCoset b g x0
      · have hW1 : 1 ≤ sys.dim W := Nat.pos_of_ne_zero hW0
        by_cases hstab : sys.hasPosStab W
        · obtain ⟨idx', Φ, _, W', _, _, hΦint, _, hdim', hpre⟩ :=
            sys.quotientDrop W hWint hW1 hstab
          have hret_eq : returnSet b g (sys.carrier W) =
              returnSet (Φ b) (fun i => Φ (g i)) (sys.carrier W') := by
            ext z
            simp only [returnSet, Set.mem_ofPred_eq, hpre]
            have hΦeval : Φ (evalAffineGroup b g z) =
                evalAffineGroup (Φ b) (fun i => Φ (g i)) z := by
              simp [evalAffineGroup, map_add, map_sum, map_zsmul]
            rw [hΦeval]
          rw [hret_eq]
          exact ih (sys.dim W') (lt_of_lt_of_le hdim' (hWdim.trans hdim))
            idx' W' le_rfl (Φ b) (fun i => Φ (g i)) fun z => by
              have hΦeval : evalAffineGroup (Φ b) (fun i => Φ (g i)) z =
                  Φ (evalAffineGroup b g z) := by
                simp [evalAffineGroup, map_add, map_sum, map_zsmul]
              rw [hΦeval]
              exact hΦint _ (hInt z)
        · obtain ⟨Z_W, E_W, hZdim, hZsub, hcap⟩ := sys.vojtaDrop W hWint hW1 hstab
          let E_W' : Finset (sys.G idx) := E_W.filter (fun x => x ∈ sys.carrier W)
          have hsplit : returnSet b g (sys.carrier W) =
              returnSet b g (sys.carrier Z_W) ∪
              ⋃ x ∈ E_W', returnSet b g {x} := by
            ext z
            simp only [returnSet, Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion,
              Set.mem_singleton_iff]
            constructor
            · intro hzW
              by_cases hzZ : evalAffineGroup b g z ∈ sys.carrier Z_W
              · exact Or.inl hzZ
              · refine Or.inr ⟨evalAffineGroup b g z, ?_, rfl⟩
                exact Finset.mem_filter.mpr ⟨hcap _ hzW (hInt z) hzZ, hzW⟩
            · rintro (hzZ | ⟨x, hxE, hxeq⟩)
              · exact hZsub hzZ
              · rw [hxeq]; exact (Finset.mem_filter.mp hxE).2
          rw [hsplit]
          refine isFiniteCosetUnion_union
            (ih (sys.dim Z_W) (lt_of_lt_of_le hZdim (hWdim.trans hdim)) idx Z_W le_rfl b g hInt)
            (isFiniteCosetUnion_biUnion_finset E_W' (fun x => returnSet b g {x}) fun x _ =>
              sys.singletonCoset b g x)
  exact hmain (sys.dim X) idx X le_rfl b g hInt

/-- Theorem 1 (Unrestricted effective semiabelian Mordell--Lang over arbitrary finitely
generated fields of characteristic zero) by genuine strong induction on rank `r`. -/
theorem thm_1_unrestricted_semiabelian_mordell_lang_impl
    (lift : TranscendenceLiftInputs.{u}) (r : ℕ) (T : lift.Target r) :
    IsFiniteCosetUnion (lift.returnOf T) := by
  classical
  induction r using Nat.strong_induction_on with
  | h r ih =>
    by_cases hr0 : r = 0
    · subst hr0
      exact lift.rank_zero T
    · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
      obtain ⟨N, R_s, hN1, hsub, hcert⟩ := lift.exists_cert_modulus hr1 T
      have hNposZ : (0 : ℤ) < (N : ℤ) := by exact_mod_cast hN1
      let box : Finset (Fin r → Fin N) := Finset.univ
      let cOf : (Fin r → Fin N) → (Fin r → ℤ) := fun c i => ((c i).val : ℤ)
      have hpart : lift.returnOf T =
          ⋃ c ∈ box, (residueClass N (cOf c) ∩ lift.returnOf T) := by
        ext z
        simp only [Set.mem_iUnion, Set.mem_inter_iff]
        constructor
        · intro hz
          let c : Fin r → Fin N := fun i =>
            ⟨(z i % (N : ℤ)).toNat, by
              have hnn := Int.emod_nonneg (z i) hNposZ.ne'
              have hlt := Int.emod_lt_of_pos (z i) hNposZ
              omega⟩
          refine ⟨c, Finset.mem_univ c, ⟨fun i => z i / (N : ℤ), ?_⟩, hz⟩
          ext i
          have hnn := Int.emod_nonneg (z i) hNposZ.ne'
          have hmod : cOf c i = z i % (N : ℤ) := by
            dsimp only [cOf, c]
            exact Int.toNat_of_nonneg hnn
          rw [hmod]
          have hdiv := Int.emod_add_mul_ediv (z i) (N : ℤ)
          linarith
        · rintro ⟨_, _, _, hz⟩
          exact hz
      rw [hpart]
      refine isFiniteCosetUnion_biUnion_finset box _ fun c _ => ?_
      have hc_bounds : ∀ i : Fin r, 0 ≤ cOf c i ∧ cOf c i < (N : ℤ) := fun i =>
        ⟨Int.natCast_nonneg _, by dsimp only [cOf]; exact_mod_cast (c i).isLt⟩
      rcases hcert (cOf c) hc_bounds with hWhole | ⟨L, hLcov, hLrank⟩
      · have heq : residueClass N (cOf c) ∩ lift.returnOf T = residueClass N (cOf c) :=
          Set.inter_eq_left.mpr hWhole
        rw [heq]
        let Nmul : (Fin r → ℤ) →+ (Fin r → ℤ) :=
          { toFun := fun w i => (N : ℤ) * w i
            map_zero' := by ext i; simp
            map_add' := fun x y => by ext i; simp [mul_add] }
        refine ⟨[⟨cOf c, Nmul.range⟩], ?_⟩
        ext z
        simp only [residueClass, Set.mem_ofPred_eq, List.mem_singleton, Set.iUnion_iUnion_eq_left,
          IntCoset.toSet, AddMonoidHom.mem_range]
        constructor
        · rintro ⟨w, rfl⟩
          refine ⟨w, ?_⟩
          ext i; simp [Nmul]
        · rintro ⟨w, hw⟩
          refine ⟨w, ?_⟩
          ext i
          have hi := congrFun hw i
          simp only [Nmul, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.sub_apply] at hi
          linarith
      · have hBranch : ∀ C : IntCoset r, C ∈ L →
            ∃ S_C : Set (Fin r → ℤ),
              IsFiniteCosetUnion S_C ∧
              S_C ⊆ residueClass N (cOf c) ∩ lift.returnOf T ∧
              ∀ w ∈ C.toSet, affineShiftZ N (cOf c) w ∈ lift.returnOf T →
                affineShiftZ N (cOf c) w ∈ S_C := by
          intro C hCL
          obtain ⟨d, B, hdr, hB⟩ := hLrank C hCL
          let NB : (Fin d → ℤ) →+ (Fin r → ℤ) :=
            { toFun := fun v i => (N : ℤ) * B v i
              map_zero' := by ext i; simp
              map_add' := fun x y => by ext i; simp [map_add, mul_add] }
          let baseC : Fin r → ℤ := affineShiftZ N (cOf c) C.base
          let T' : lift.Target d := lift.pullback T baseC NB
          obtain ⟨L', hL'⟩ := ih d hdr T'
          let pushCoset : IntCoset d → IntCoset r := fun C' =>
            ⟨fun i => baseC i + NB C'.base i, C'.sub.map NB⟩
          let S_C : Set (Fin r → ℤ) := ⋃ C' ∈ L', (pushCoset C').toSet
          have hSC_eq : S_C = {z : Fin r → ℤ | ∃ v ∈ lift.returnOf T',
              z = fun i => baseC i + NB v i} := by
            ext z
            simp only [S_C, Set.mem_iUnion, Set.mem_ofPred_eq, pushCoset, IntCoset.toSet,
              AddSubgroup.mem_map]
            constructor
            · rintro ⟨C', hC'L, u, huC', hu_eq⟩
              refine ⟨C'.base + u, ?_, ?_⟩
              · rw [hL']
                simp only [Set.mem_iUnion]
                exact ⟨C', hC'L, by simpa [IntCoset.toSet] using huC'⟩
              · ext i
                have hi := congrFun hu_eq i
                simp only [Pi.sub_apply, map_add, Pi.add_apply] at hi ⊢
                linarith
            · rintro ⟨v, hvT', rfl⟩
              rw [hL'] at hvT'
              simp only [Set.mem_iUnion] at hvT'
              obtain ⟨C', hC'L, hvC'⟩ := hvT'
              refine ⟨C', hC'L, v - C'.base, hvC', ?_⟩
              ext i
              simp only [map_sub, Pi.sub_apply]
              ring
          refine ⟨S_C, ⟨L'.map pushCoset, by ext z; simp [S_C]⟩, ?_, ?_⟩
          · intro z hz
            rw [hSC_eq] at hz
            obtain ⟨v, hvT', rfl⟩ := hz
            refine ⟨⟨fun i => C.base i + B v i, ?_⟩, (lift.pullback_spec T baseC NB v).mp hvT'⟩
            ext i
            simp [baseC, affineShiftZ, NB, mul_add, add_assoc]
          · intro w hwC hret
            rw [hSC_eq]
            obtain ⟨v, hvB⟩ := hB (w - C.base) hwC
            have hshift : affineShiftZ N (cOf c) w = fun i => baseC i + NB v i := by
              ext i
              have hi := congrFun hvB i
              simp only [Pi.sub_apply] at hi
              have hw_eq : w i = C.base i + B v i := by linarith
              simp [affineShiftZ, baseC, NB, hw_eq, mul_add, add_assoc]
            refine ⟨v, (lift.pullback_spec T baseC NB v).mpr (hshift ▸ hret), hshift⟩
        choose S_C hSC_fin hSC_sub hSC_cap using hBranch
        have hEqUnion : residueClass N (cOf c) ∩ lift.returnOf T =
            ⋃ C : {C // C ∈ L}, S_C C.1 C.2 := by
          ext z
          simp only [Set.mem_inter_iff, Set.mem_iUnion]
          constructor
          · rintro ⟨⟨w, hz⟩, hzT⟩
            have hz' : z = affineShiftZ N (cOf c) w := hz
            have hwRs : affineShiftZ N (cOf c) w ∈ R_s := hz' ▸ hsub hzT
            have hwU : w ∈ ⋃ C ∈ L, C.toSet := hLcov ▸ hwRs
            simp only [Set.mem_iUnion] at hwU
            obtain ⟨C, hCL, hwC⟩ := hwU
            exact ⟨⟨C, hCL⟩, hz'.symm ▸ hSC_cap C hCL w hwC (hz' ▸ hzT)⟩
          · rintro ⟨⟨C, hCL⟩, hz⟩
            exact hSC_sub C hCL hz
        rw [hEqUnion]
        have hEqList : (⋃ C : {C // C ∈ L}, S_C C.1 C.2) =
            ⋃ C ∈ L.attach, S_C C.1 C.2 := by
          ext z; simp
        rw [hEqList]
        exact isFiniteCosetUnion_biUnion_list L.attach (fun C => S_C C.1 C.2)
          fun C _ => hSC_fin C.1 C.2

/-- Helper: every coordinate of a matrix-power orbit `v (n + 1) = M *ᵥ v n` over a field `F`
satisfies a linear recurrence of order `Fintype.card ι` over `F` via Cayley--Hamilton. -/
private lemma matrix_orbit_coord_isLinearRecurrence {F : Type u} [Field F] {ι : Type*}
    [Fintype ι] [DecidableEq ι] (M : Matrix ι ι F) (v : ℕ → (ι → F))
    (hstep : ∀ n : ℕ, v (n + 1) = M.mulVec (v n)) (coord : ι) :
    ∃ c : Fin (Fintype.card ι) → F, IsLinearRecurrence (Fintype.card ι) c (fun n => v n coord) := by
  let D : ℕ := Fintype.card ι
  let p : Polynomial F := M.charpoly
  have hdeg : p.natDegree = D := Matrix.charpoly_natDegree_eq_dim M
  have hmonic : p.Monic := Matrix.charpoly_monic M
  have hCH : Polynomial.aeval M p = 0 := Matrix.aeval_self_charpoly M
  have hpow_step : ∀ (n k : ℕ), v (n + k) = (M ^ k).mulVec (v n) := by
    intro n k
    induction k with
    | zero => simp
    | succ k ih =>
      have : n + (k + 1) = (n + k) + 1 := by omega
      rw [this, hstep, ih, pow_succ', Matrix.mulVec_mulVec]
  have haeval_sum : ∑ k ∈ Finset.range (D + 1), p.coeff k • (M ^ k) = 0 := by
    rw [← hCH, Polynomial.aeval_eq_sum_range' (by omega : p.natDegree < D + 1)]
  rw [Finset.sum_range_succ, ← hdeg, hmonic.coeff_natDegree, one_smul, hdeg] at haeval_sum
  let c : Fin D → F := fun i => -(p.coeff i.val)
  refine ⟨c, ?_⟩
  intro n
  have hmul : ((∑ k ∈ Finset.range D, p.coeff k • (M ^ k) + M ^ D).mulVec (v n)) coord = 0 := by
    rw [haeval_sum, Matrix.zero_mulVec]; rfl
  rw [Matrix.add_mulVec, Pi.add_apply, ← hpow_step n D] at hmul
  have hsum_vec : ((∑ k ∈ Finset.range D, p.coeff k • (M ^ k)).mulVec (v n)) coord =
      ∑ i : Fin D, p.coeff i.val * v (n + i.val) coord := by
    rw [Matrix.sum_mulVec, Finset.sum_apply, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, ← hpow_step n i.val]
  rw [hsum_vec] at hmul
  have heq : v (n + D) coord = -(∑ i : Fin D, p.coeff i.val * v (n + i.val) coord) :=
    eq_neg_of_add_eq_zero_right hmul
  change v (n + D) coord = ∑ i : Fin D, c i * v (n + i.val) coord
  rw [heq, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => by simp [c]

/-- Theorem 2(a) (Effective Skolem--Mahler--Lech over `ℤ`-torsion-free finitely generated
rings and nonreduced `ℚ`-algebras). -/
theorem thm_2a_skolem_mahler_lech_torsion_free_impl
    {R : Type u} [CommRing R] (s : ℕ)
    (F : Fin s → Type u) [∀ j, Field (F j)]
    (E : Fin s → Type u) [∀ j, CommRing (E j)] [∀ j, Algebra (F j) (E j)]
    (m : Fin s → ℕ) (eBasis : ∀ j, Module.Basis (Fin (m j)) (F j) (E j))
    (hField : ∀ j, FieldSkolemInput (F j))
    (ι : R →+* ∀ j : Fin s, E j) (hι : Function.Injective ι)
    {d : ℕ} (c : Fin d → R) (u : ℕ → R) (hu : IsLinearRecurrence d c u) :
    IsSemilinear (zeroSet u) := by
  classical
  by_cases hd0 : d = 0
  · subst hd0
    have hall0 : zeroSet u = Set.univ := by
      ext n
      simp only [zeroSet, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      simpa using hu n
    rw [hall0]
    exact isSemilinear_univ
  · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
    have hzero_inter : zeroSet u = ⋂ j ∈ (Finset.univ : Finset (Fin s)),
        ⋂ a ∈ (Finset.univ : Finset (Fin (m j))),
          zeroSet (fun n => (eBasis j).repr (ι (u n) j) a) := by
      ext n
      simp only [zeroSet, Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_univ, forall_true_left]
      constructor
      · intro h0 j a
        rw [h0, map_zero]
        simp
      · intro hall
        apply hι
        ext j
        apply (eBasis j).repr.injective
        ext a
        simpa using hall j a
    rw [hzero_inter]
    refine isSemilinear_biInter_finset Finset.univ _ fun j _ =>
      isSemilinear_biInter_finset Finset.univ _ fun a _ => ?_
    let uE : ℕ → E j := fun n => ι (u n) j
    let cE : Fin d → E j := fun i => ι (c i) j
    have huE : ∀ n : ℕ, uE (n + d) = ∑ i : Fin d, cE i * uE (n + i.val) := by
      intro n
      have h := congrFun (congrArg ι (hu n)) j
      simpa [uE, cE, map_sum, map_mul] using h
    let v : ℕ → (Fin d × Fin (m j) → F j) :=
      fun n p => (eBasis j).repr (uE (n + p.1.val)) p.2
    let M : Matrix (Fin d × Fin (m j)) (Fin d × Fin (m j)) (F j) := fun p q =>
      if hlt : p.1.val + 1 < d then
        if q.1.val = p.1.val + 1 ∧ q.2 = p.2 then 1 else 0
      else
        (eBasis j).repr (cE q.1 * eBasis j q.2) p.2
    have hstep : ∀ n : ℕ, v (n + 1) = M.mulVec (v n) := by
      intro n
      ext ⟨k, b⟩
      by_cases hlt : k.val + 1 < d
      · have hidx : n + 1 + k.val = n + (k.val + 1) := by omega
        change (eBasis j).repr (uE (n + 1 + k.val)) b =
          ∑ q : Fin d × Fin (m j), M (k, b) q * v n q
        rw [hidx]
        let q0 : Fin d × Fin (m j) := (⟨k.val + 1, hlt⟩, b)
        rw [Finset.sum_eq_single q0]
        · simp [M, hlt, q0, v]
        · intro q _ hne
          have hcond : ¬ (q.1.val = k.val + 1 ∧ q.2 = b) := by
            rintro ⟨h1, h2⟩
            apply hne
            exact Prod.ext (Fin.ext h1) h2
          simp [M, hlt, hcond]
        · intro h; exact absurd (Finset.mem_univ q0) h
      · have hidx : n + 1 + k.val = n + d := by omega
        change (eBasis j).repr (uE (n + 1 + k.val)) b =
          ∑ q : Fin d × Fin (m j), M (k, b) q * v n q
        rw [hidx, huE n, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hdecomp : uE (n + i.val) =
            ∑ l : Fin (m j), ((eBasis j).repr (uE (n + i.val)) l) • eBasis j l :=
          ((eBasis j).sum_repr (uE (n + i.val))).symm
        conv_lhs => rw [hdecomp, Finset.mul_sum]
        rw [map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [mul_smul_comm, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
        simp [M, hlt, v, mul_comm]
    obtain ⟨cF, hcF⟩ := matrix_orbit_coord_isLinearRecurrence M v hstep (⟨0, hd_pos⟩, a)
    have hseq : (fun n => v n (⟨0, hd_pos⟩, a)) =
        (fun n => (eBasis j).repr (ι (u n) j) a) := by
      ext n; simp [v, uE]
    rw [hseq] at hcF
    exact (hField j).recurrence_semilinear cF _ hcF

/-- Theorem 4(a): Effective `S`-integral points on semiabelian varieties by genuine strong
induction on `dim X`. -/
private lemma thm_4a_impl (sys : VojtaSemiabelianInputs.{u}) (idx : sys.Idx) (X : sys.Subvar idx) :
    ∃ (F_X : Finset (sys.G idx)) (Ts : List (PosTranslate sys idx)),
      (↑F_X : Set (sys.G idx)) ⊆ sys.carrier X ∩ sys.IntPts idx ∧
      (∀ T ∈ Ts, T.toSet ⊆ sys.carrier X) ∧
      (sys.HasNoPosTranslate X → Ts = []) ∧
      sys.carrier X ∩ sys.IntPts idx =
        (↑F_X : Set (sys.G idx)) ∪ ⋃ T ∈ Ts, (T.toSet ∩ sys.IntPts idx) := by
  classical
  have hmain : ∀ d : ℕ, ∀ (idx : sys.Idx) (X : sys.Subvar idx), sys.dim X ≤ d →
      ∃ (F_X : Finset (sys.G idx)) (Ts : List (PosTranslate sys idx)),
        (↑F_X : Set (sys.G idx)) ⊆ sys.carrier X ∩ sys.IntPts idx ∧
        (∀ T ∈ Ts, T.toSet ⊆ sys.carrier X) ∧
        (sys.HasNoPosTranslate X → Ts = []) ∧
        sys.carrier X ∩ sys.IntPts idx =
          (↑F_X : Set (sys.G idx)) ∪ ⋃ T ∈ Ts, (T.toSet ∩ sys.IntPts idx) := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro idx X hdim
      have hcomp : ∀ W : sys.Subvar idx, W ∈ sys.components X →
          ∃ (F_W : Finset (sys.G idx)) (Ts_W : List (PosTranslate sys idx)),
            (↑F_W : Set (sys.G idx)) ⊆ sys.carrier W ∩ sys.IntPts idx ∧
            (∀ T ∈ Ts_W, T.toSet ⊆ sys.carrier W) ∧
            (sys.HasNoPosTranslate W → Ts_W = []) ∧
            sys.carrier W ∩ sys.IntPts idx =
              (↑F_W : Set (sys.G idx)) ∪ ⋃ T ∈ Ts_W, (T.toSet ∩ sys.IntPts idx) := by
        intro W hW
        obtain ⟨hWint, hWdim⟩ := sys.components_integral X W hW
        by_cases hW0 : sys.dim W = 0
        · obtain ⟨x0, hx0⟩ := sys.dim_zero_singleton W hWint hW0
          by_cases hxInt : x0 ∈ sys.IntPts idx
          · refine ⟨{x0}, [], ?_, by simp, fun _ => rfl, ?_⟩
            · simp [hx0, hxInt]
            · ext g; simp [hx0, hxInt]
          · refine ⟨∅, [], by simp, by simp, fun _ => rfl, ?_⟩
            ext g
            simp only [hx0, Set.mem_inter_iff, Set.mem_singleton_iff, Finset.coe_empty,
              List.not_mem_nil, Set.iUnion_of_empty, Set.iUnion_empty, Set.union_empty,
              Set.mem_empty_iff_false, iff_false]
            rintro ⟨rfl, hg⟩
            exact hxInt hg
        · have hW1 : 1 ≤ sys.dim W := Nat.pos_of_ne_zero hW0
          by_cases hstab : sys.hasPosStab W
          · obtain ⟨idx', Φ, H, W', hsurj, hker, hΦint, hpull, hdim', hpre⟩ :=
              sys.quotientDrop W hWint hW1 hstab
            by_cases hnotr : sys.HasNoPosTranslate W
            · have hempty : sys.carrier W = ∅ := by
                ext a
                simp only [Set.mem_empty_iff_false, iff_false]
                intro haW
                apply hnotr a H
                intro h hh
                rw [hpre, map_add, (hker h).mp hh, add_zero, ← hpre]
                exact haW
              refine ⟨∅, [], by simp [hempty], by simp, fun _ => rfl, by simp [hempty]⟩
            · obtain ⟨F', Ts', hF'sub, hTs'sub, _, hcov'⟩ :=
                ih (sys.dim W') (lt_of_lt_of_le hdim' (hWdim.trans hdim)) idx' W' le_rfl
              let liftsF : List (PosTranslate sys idx) :=
                F'.toList.map fun y => ⟨Classical.choose (hsurj y), H⟩
              let liftsT : List (PosTranslate sys idx) :=
                Ts'.map fun T' =>
                  ⟨Classical.choose (hsurj T'.base), Classical.choose (hpull T'.subgrp)⟩
              have hlifts_sub : ∀ T ∈ liftsF ++ liftsT, T.toSet ⊆ sys.carrier W := by
                intro T hT g ⟨h, hh, hgeq⟩
                rw [List.mem_append] at hT
                rcases hT with hT | hT
                · rw [List.mem_map] at hT
                  obtain ⟨y, hyF, rfl⟩ := hT
                  rw [hgeq, hpre, map_add, Classical.choose_spec (hsurj y), (hker h).mp hh, add_zero]
                  exact (hF'sub (Finset.mem_coe.mpr (Finset.mem_toList.mp hyF))).1
                · rw [List.mem_map] at hT
                  obtain ⟨T', hT'Ts, rfl⟩ := hT
                  rw [hgeq, hpre, map_add, Classical.choose_spec (hsurj T'.base)]
                  have hΦh : Φ h ∈ sys.subgrpCarrier T'.subgrp :=
                    (Classical.choose_spec (hpull T'.subgrp) h).mp hh
                  exact hTs'sub T' hT'Ts ⟨Φ h, hΦh, rfl⟩
              refine ⟨∅, liftsF ++ liftsT, by simp, hlifts_sub, fun h => absurd h hnotr, ?_⟩
              ext g
              simp only [Finset.coe_empty, Set.empty_union, Set.mem_inter_iff, Set.mem_iUnion]
              constructor
              · rintro ⟨hgW, hgInt⟩
                have hΦmem : Φ g ∈ sys.carrier W' ∩ sys.IntPts idx' :=
                  ⟨(hpre g).mp hgW, hΦint g hgInt⟩
                rw [hcov'] at hΦmem
                rcases hΦmem with hyF | hT'mem
                · refine ⟨⟨Classical.choose (hsurj (Φ g)), H⟩, List.mem_append_left _ ?_, ?_, hgInt⟩
                  · rw [List.mem_map]
                    exact ⟨Φ g, Finset.mem_toList.mpr (Finset.mem_coe.mp hyF), rfl⟩
                  · refine ⟨g - Classical.choose (hsurj (Φ g)), ?_, by abel⟩
                    rw [hker, map_sub, Classical.choose_spec (hsurj (Φ g)), sub_self]
                · simp only [Set.mem_iUnion, Set.mem_inter_iff] at hT'mem
                  obtain ⟨T', hT'Ts, ⟨h', hh', hΦeq⟩, _⟩ := hT'mem
                  refine ⟨⟨Classical.choose (hsurj T'.base),
                    Classical.choose (hpull T'.subgrp)⟩, List.mem_append_right _ ?_, ?_, hgInt⟩
                  · rw [List.mem_map]
                    exact ⟨T', hT'Ts, rfl⟩
                  · refine ⟨g - Classical.choose (hsurj T'.base), ?_, by abel⟩
                    rw [Classical.choose_spec (hpull T'.subgrp), map_sub,
                      Classical.choose_spec (hsurj T'.base), hΦeq, add_sub_cancel_left]
                    exact hh'
              · rintro ⟨T, hT, hgT, hgInt⟩
                exact ⟨hlifts_sub T hT hgT, hgInt⟩
          · obtain ⟨Z_W, E_W, hZdim, hZsub, hcap⟩ := sys.vojtaDrop W hWint hW1 hstab
            obtain ⟨F_Z, Ts_Z, hFZsub, hTsZsub, hZno, hZcov⟩ :=
              ih (sys.dim Z_W) (lt_of_lt_of_le hZdim (hWdim.trans hdim)) idx Z_W le_rfl
            let E_W' : Finset (sys.G idx) :=
              E_W.filter (fun x => x ∈ sys.carrier W ∧ x ∈ sys.IntPts idx)
            refine ⟨F_Z ∪ E_W', Ts_Z, ?_, ?_, ?_, ?_⟩
            · intro x hx
              rw [Finset.coe_union, Set.mem_union] at hx
              rcases hx with hx | hx
              · have h1 := hFZsub hx
                exact ⟨hZsub h1.1, h1.2⟩
              · exact (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
            · intro T hT
              exact (hTsZsub T hT).trans hZsub
            · intro hnoW
              refine hZno fun a H hH => hnoW a H fun h hh => hZsub (hH h hh)
            · ext g
              simp only [Finset.coe_union, Set.mem_inter_iff, Set.mem_union,
                Finset.mem_coe, Set.mem_iUnion]
              constructor
              · rintro ⟨hgW, hgInt⟩
                by_cases hgZ : g ∈ sys.carrier Z_W
                · have hmem : g ∈ sys.carrier Z_W ∩ sys.IntPts idx := ⟨hgZ, hgInt⟩
                  rw [hZcov] at hmem
                  rcases hmem with hF | hT
                  · exact Or.inl (Or.inl (Finset.mem_coe.mp hF))
                  · exact Or.inr (by simpa using hT)
                · exact Or.inl (Or.inr (Finset.mem_filter.mpr ⟨hcap g hgW hgInt hgZ, hgW, hgInt⟩))
              · rintro ((hgFZ | hgEW) | ⟨T, hT, hgT, hgInt⟩)
                · have h1 := hFZsub (Finset.mem_coe.mpr hgFZ)
                  exact ⟨hZsub h1.1, h1.2⟩
                · exact (Finset.mem_filter.mp hgEW).2
                · exact ⟨hZsub (hTsZsub T hT hgT), hgInt⟩
      have hagg : ∀ L : List (sys.Subvar idx), (∀ W ∈ L, W ∈ sys.components X) →
          ∃ (F_L : Finset (sys.G idx)) (Ts_L : List (PosTranslate sys idx)),
            (↑F_L : Set (sys.G idx)) ⊆ (⋃ W ∈ L, sys.carrier W) ∩ sys.IntPts idx ∧
            (∀ T ∈ Ts_L, T.toSet ⊆ ⋃ W ∈ L, sys.carrier W) ∧
            ((∀ W ∈ L, sys.HasNoPosTranslate W) → Ts_L = []) ∧
            (⋃ W ∈ L, sys.carrier W) ∩ sys.IntPts idx =
              (↑F_L : Set (sys.G idx)) ∪ ⋃ T ∈ Ts_L, (T.toSet ∩ sys.IntPts idx) := by
        intro L
        induction L with
        | nil =>
          intro _
          exact ⟨∅, [], by simp, by simp, fun _ => rfl, by simp⟩
        | cons W tl ihL =>
          intro hsub
          obtain ⟨F_W, Ts_W, hFW, hTsW, hnoW, hcovW⟩ := hcomp W (hsub W (by simp))
          obtain ⟨F_tl, Ts_tl, hFtl, hTstl, hnotl, hcovtl⟩ :=
            ihL fun U hU => hsub U (by simp [hU])
          refine ⟨F_W ∪ F_tl, Ts_W ++ Ts_tl, ?_, ?_, ?_, ?_⟩
          · intro x hx
            rw [Finset.coe_union, Set.mem_union] at hx
            rcases hx with hx | hx
            · have h := hFW hx
              exact ⟨by simp; exact Or.inl h.1, h.2⟩
            · have h := hFtl hx
              exact ⟨by simp at h ⊢; exact Or.inr h.1, h.2⟩
          · intro T hT g hg
            rw [List.mem_append] at hT
            rcases hT with hT | hT
            · simp; exact Or.inl (hTsW T hT hg)
            · have := hTstl T hT hg; simp at this ⊢; exact Or.inr this
          · intro hno
            rw [hnoW (hno W (by simp)), hnotl (fun U hU => hno U (by simp [hU]))]
            rfl
          · have hlhs : (⋃ U ∈ (W :: tl), sys.carrier U) ∩ sys.IntPts idx =
                (sys.carrier W ∩ sys.IntPts idx) ∪
                ((⋃ U ∈ tl, sys.carrier U) ∩ sys.IntPts idx) := by
              ext g
              simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_iUnion, List.mem_cons]
              constructor
              · rintro ⟨⟨U, rfl | hU, hgU⟩, hgInt⟩
                · exact Or.inl ⟨hgU, hgInt⟩
                · exact Or.inr ⟨⟨U, hU, hgU⟩, hgInt⟩
              · rintro (⟨hgW, hgInt⟩ | ⟨⟨U, hU, hgU⟩, hgInt⟩)
                · exact ⟨⟨W, Or.inl rfl, hgW⟩, hgInt⟩
                · exact ⟨⟨U, Or.inr hU, hgU⟩, hgInt⟩
            rw [hlhs, hcovW, hcovtl]
            ext g
            simp only [Set.mem_union, Finset.coe_union, Set.mem_iUnion, List.mem_append,
              Set.mem_inter_iff]
            constructor
            · rintro ((h1 | ⟨T, hT, h2⟩) | (h3 | ⟨T, hT, h4⟩))
              · exact Or.inl (Or.inl h1)
              · exact Or.inr ⟨T, Or.inl hT, h2⟩
              · exact Or.inl (Or.inr h3)
              · exact Or.inr ⟨T, Or.inr hT, h4⟩
            · rintro ((h1 | h3) | ⟨T, hT | hT, h2⟩)
              · exact Or.inl (Or.inl h1)
              · exact Or.inr (Or.inl h3)
              · exact Or.inl (Or.inr ⟨T, hT, h2⟩)
              · exact Or.inr (Or.inr ⟨T, hT, h2⟩)
      obtain ⟨F_X, Ts, hFX, hTs, hno, hcov⟩ := hagg (sys.components X) (fun _ h => h)
      rw [← sys.components_cover X] at hFX hTs hcov
      refine ⟨F_X, Ts, hFX, hTs, ?_, hcov⟩
      intro hnoX
      refine hno fun W hW a H hH => hnoX a H fun h hh => ?_
      rw [sys.components_cover X]
      simp only [Set.mem_iUnion]
      exact ⟨W, hW, hH h hh⟩
  exact hmain (sys.dim X) idx X le_rfl

/-- Theorem 4(b): All-arity non-degenerate `S`-unit solutions lie in `F_X` via unconditional
Dedekind--Artin torus-translate degeneracy. -/
private lemma thm_4b_impl {K : Type u} [Field K] (k : ℕ) (hk : 3 ≤ k)
    (U_S : Set (Fin (k - 1) → Kˣ))
    (F_X : Finset (Fin (k - 1) → Kˣ))
    (Ts : List ((Fin (k - 1) → Kˣ) × Subgroup (Fin (k - 1) → Kˣ)))
    (hTs : ∀ T ∈ Ts, (∃ h ∈ T.2, h ≠ 1) ∧
      ∀ h ∈ T.2, (1 : K) + ∑ i : Fin (k - 1), ((T.1 * h) i : K) = 0)
    (hcov : {u : Fin (k - 1) → Kˣ | (1 : K) + ∑ i : Fin (k - 1), (u i : K) = 0} ∩ U_S =
      (↑F_X : Set (Fin (k - 1) → Kˣ)) ∪
        ⋃ T ∈ Ts, ({u | ∃ h ∈ T.2, u = T.1 * h} ∩ U_S))
    (u : Fin (k - 1) → Kˣ)
    (hu : u ∈ {u : Fin (k - 1) → Kˣ | (1 : K) + ∑ i : Fin (k - 1), (u i : K) = 0} ∩ U_S)
    (hnd : IsNonDegenerateSum (Fin.cons (1 : K) (fun i : Fin (k - 1) => (u i : K)))) :
    u ∈ F_X := by
  classical
  rw [hcov] at hu
  rcases hu with huF | huT
  · exact Finset.mem_coe.mp huF
  · exfalso
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq] at huT
    obtain ⟨⟨a, H⟩, hTH, ⟨h, hhH, rfl⟩, _⟩ := huT
    obtain ⟨⟨h0, hh0H, hh0ne⟩, hTsum⟩ := hTs (a, H) hTH
    let eFin : Fin k ≃ Option (Fin (k - 1)) :=
      { toFun := fun i => if h0 : i.val = 0 then none else some ⟨i.val - 1, by omega⟩
        invFun := fun o => match o with
          | none => ⟨0, by omega⟩
          | some j => ⟨j.val + 1, by omega⟩
        left_inv := fun i => by
          by_cases h0 : i.val = 0
          · simp [h0]; ext; exact h0.symm
          · simp [h0]; ext; simp; omega
        right_inv := fun o => by
          cases o with
          | none => simp
          | some j => simp }
    let χ : Fin k → H →* Kˣ := fun i =>
      match eFin i with
      | none => 1
      | some j =>
        { toFun := fun x => x.1 j
          map_one' := rfl
          map_mul' := fun _ _ => rfl }
    let a' : Fin k → K := fun i =>
      match eFin i with
      | none => 1
      | some j => (a j : K)
    have hχ0 : χ ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hk⟩ = 1 := by
      simp [χ, eFin]
    have hnt : ∃ i : Fin k, χ i ≠ 1 := by
      have hex : ∃ j : Fin (k - 1), h0 j ≠ 1 := by
        by_contra hall
        push Not at hall
        exact hh0ne (funext hall)
      obtain ⟨j, hj⟩ := hex
      refine ⟨eFin.symm (some j), ?_⟩
      intro h1
      have hval := congrArg (fun (f : H →* Kˣ) => f ⟨h0, hh0H⟩) h1
      simp [χ, eFin.apply_symm_apply] at hval
      exact hj hval
    have ha'ne : ∀ i : Fin k, a' i ≠ 0 := by
      intro i
      dsimp only [a']
      cases eFin i with
      | none => exact one_ne_zero
      | some j => exact Units.ne_zero (a j)
    have hsum_eq : ∀ x : H, ∑ i : Fin k, a' i * (χ i x : K) =
        (1 : K) + ∑ j : Fin (k - 1), ((a * x.1) j : K) := by
      intro x
      rw [← Equiv.sum_comp eFin.symm]
      rw [Fintype.sum_option]
      simp [a', χ, eFin.apply_symm_apply, Pi.mul_apply]
    have hsum0 : ∀ x : H, ∑ i : Fin k, a' i * (χ i x : K) = 0 := by
      intro x
      rw [hsum_eq x]
      exact hTsum x.1 x.2
    obtain ⟨_, _, _, _, hdeg⟩ :=
      torus_hyperplane_stabilizer_exclusion_and_translate_degeneracy_impl k hk χ a'
        hχ0 hnt ha'ne hsum0
    let eCast : Fin k ≃ Fin ((k - 1) + 1) := finCongr (by omega)
    have htuple : (fun i : Fin k => a' i * (χ i ⟨h, hhH⟩ : K)) =
        (fun i : Fin k =>
          Fin.cons (α := fun _ => K) (1 : K) (fun j : Fin (k - 1) => ((a * h) j : K)) (eCast i)) := by
      ext i
      by_cases h0 : i.val = 0
      · have hi0 : i = ⟨0, by omega⟩ := Fin.ext h0
        rw [hi0]
        have he0 : eCast ⟨0, by omega⟩ = 0 := by ext; simp [eCast]
        rw [he0, Fin.cons_zero]
        simp [a', χ, eFin]
      · have he : eFin i = some ⟨i.val - 1, by omega⟩ := by simp [eFin, h0]
        rw [show a' i = (a ⟨i.val - 1, by omega⟩ : K) by simp [a', he]]
        rw [show (χ i ⟨h, hhH⟩ : K) = (h ⟨i.val - 1, by omega⟩ : K) by simp [χ, he]]
        have hfin : eCast i = (⟨i.val - 1, by omega⟩ : Fin (k - 1)).succ := by
          ext; simp [eCast]; omega
        rw [hfin, Fin.cons_succ]
        simp [Pi.mul_apply]
    have hnd' : IsNonDegenerateSum (fun i : Fin k => a' i * (χ i ⟨h, hhH⟩ : K)) := by
      rw [htuple]
      refine ⟨fun i => hnd.1 (eCast i), fun I hIne hIneq => ?_⟩
      let J : Finset (Fin ((k - 1) + 1)) := I.image eCast
      have hJne : J.Nonempty := hIne.image eCast
      have hJneq : J ≠ Finset.univ := by
        intro hJU
        apply hIneq
        ext i
        simp only [Finset.mem_univ, iff_true]
        have : eCast i ∈ J := hJU ▸ Finset.mem_univ (eCast i)
        obtain ⟨i', hi', heq⟩ := Finset.mem_image.mp this
        rwa [eCast.injective heq] at hi'
      have hsumJ :
          ∑ i ∈ I, Fin.cons (α := fun _ => K) (1 : K) (fun j : Fin (k - 1) => ((a * h) j : K)) (eCast i) =
          ∑ j ∈ J, Fin.cons (α := fun _ => K) (1 : K) (fun j : Fin (k - 1) => ((a * h) j : K)) j := by
        rw [Finset.sum_image (fun x _ y _ hxy => eCast.injective hxy)]
      exact hsumJ ▸ hnd.2 J hJne hJneq
    exact hdeg ⟨h, hhH⟩ hnd'

/-- Theorem 4(a)--(b) combined. -/
theorem thm_4_s_integral_points_and_s_unit_equations_impl :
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
  ⟨thm_4a_impl, fun k hk U_S F_X Ts hTs hcov u hu hnd =>
    thm_4b_impl k hk U_S F_X Ts hTs hcov u hu hnd⟩

end SkolemSemiabelian
