# Reading the unconditional $p$-adic Skolem–Mahler–Lech and sharp ring-splitting theorem

[SkolemMahlerLechTarget.skolem_mahler_lech_and_sharp_ring_splitting](RegistryChallenge.lean) is the sole comparison. The [proof](RegistrySolution.lean) formalizes the unconditional $p$-adic Skolem–Mahler–Lech theorem over `ℚ` and `ℤ`, Theorem 2(b) verbatim, and the mixed-characteristic ring-splitting and progression-closure core of Theorem 2(c) from [*The Skolem Problem Is Decidable in Every Finitely Generated Commutative Ring*](https://doi.org/10.5281/zenodo.25179553). See the [public v1.04 source](https://github.com/david44hello/paper_skolem-problem-commutative-rings/blob/a73f6663f75424b1a00f5e1c7e45d1b258550050/tex/goel_skolem_semiabelian_ml_v1.04.tex), lines 276–283 (Theorem 2), lines 602–627 (Proposition 5.1), and lines 778–790 (Theorem 2(b) and Theorem 2(c) algebraic splitting).

## Setting and Mathlib primitives

The compared statement in [RegistryChallenge.lean](RegistryChallenge.lean) imports only Mathlib (`Mathlib.Algebra.BigOperators.Group.Finset.Basic`, `Mathlib.Algebra.Polynomial.Basic`, `Mathlib.Data.ZMod.Basic`, `Mathlib.RingTheory.Ideal.Quotient.Operations`) and uses zero custom definitions, zero custom interface structures, and zero custom axioms: every concept is expressed directly via `Fin d → ℚ`, `Fin d → ℤ`, `Polynomial (ZMod p)`, `Ideal R`, `Ideal.Quotient.mk`, and `List (ℕ × ℕ)`.

The [proof](RegistrySolution.lean) uses the same four Mathlib public imports and privately imports only the unconditional modules `SkolemSemiabelian.Skolem.SkolemMahlerLech` and `SkolemSemiabelian.Skolem.RingReduction` (backed by `SkolemSemiabelian.Defs.Core` and `SkolemSemiabelian.Lift.PadicMahlerLift`).

## Structure of the theorem and proof

1. **Unconditional $p$-adic Skolem–Mahler–Lech over `ℚ` and `ℤ` (`SkolemMahlerLech`, backed by `PadicMahlerLift`).**
   - Strips zero-root degeneracy (`c 0 = 0` induction) to reduce to an invertible companion matrix `M ∈ GL_{d+1}(ℚ)` driving the tail of `u`.
   - Selects an odd prime `p > 2` avoiding all denominators of `M`, `M⁻¹`, and initial values, lifting `M` to an invertible matrix `M_p ∈ GL_{d+1}(ℤ_[p])`.
   - Takes `L = orderOf (M_p mod p) ≥ 1` in `GL_{d+1}(ℤ/pℤ)` so `M_p^L = I + p B`, expands each residue class `k ↦ u(r + k L)` into a convergent Mahler binomial series via the Legendre–Mahler valuation estimate `‖p^j / j!‖_p ≤ p^(-⌊j/2⌋)` and ultrametric Fubini summation, and applies univariate $p$-adic Strassmann finiteness (`PadicMahlerLift`) to conclude semilinearity over `ℚ` and hence over `ℤ`.
2. **Sharpness of `ℤ`-torsion-freeness in `ℤ × 𝔽_p[X]` (Theorem 2(b), `RingReduction`).**
   - For every prime `p`, shows `γ_n = (0, (1 + X)^n - 1 - X^n)` satisfies an explicit order-`3` linear recurrence, evaluates `(1 + X)^{p^j m} = (1 + X^{p^j})^m` via Frobenius to prove `{n | γ_n = 0} = {p^j | j ∈ ℕ}`, proves this set contains no infinite arithmetic progression, and deduces it is not semilinear.
3. **Mixed-characteristic ring splitting and Cayley–Hamilton progression closure (Theorem 2(c), `RingReduction`).**
   - For any commutative ring `R` and `e ≥ 1` annihilating `ℤ`-torsion `T`, proves `T ⊓ Ideal.span {e} = ⊥`, injectivity of `R ↪ (R/T) × (R/eR)`, and exact zero-set intersection; and proves by Cayley–Hamilton on the `h`-th power of the companion matrix that every order-`d` linear recurrence over `R` is closed under arithmetic-progression subsampling `k ↦ u(a + h · k)`.

## Scope boundary

This comparison covers unconditional $p$-adic Skolem–Mahler–Lech over `ℚ` and `ℤ`, Theorem 2(b) verbatim, and the ring-splitting and progression-closure algebraic core of Theorem 2(c). Effective computability of the semilinear witness, arbitrary nonreduced finitely generated rings and algebraic targets in Theorem 2(a), positive-characteristic $p_i$-normal decision algorithms in Theorem 2(c), and Theorems 1, 3, and 4 remain outside this comparison.

The [claim map](CLAIM_MAP.tsv) lists the sole compared theorem together with 9 unconditional component and supporting declarations in `SkolemSemiabelian`.

## Checking the result

See [How to verify](README.md) and [PrintAxioms](PrintAxioms.lean). The permitted axioms are propositional extensionality, classical choice, and quotient soundness. The independent statement module [RegistryChallenge.lean](RegistryChallenge.lean) has one deliberate placeholder warning (line 45 / line 79) and is excluded from proof replay; the solution and component library compile with zero warnings and zero open proofs. For the extended comparison use `lake comparator --paranoid`.

With ripgrep, GNU time, and the checkers installed, `bash scripts/kernel_replay.sh` performs native replay and checks the declaration export. The inventory covers the public, server, and private parts of the 6 proof modules (`SkolemSemiabelian`, its 4 submodules `Defs.Core`, `Lift.PadicMahlerLift`, `Skolem.RingReduction`, `Skolem.SkolemMahlerLech`, and `RegistrySolution`; 5 replayed modules and 1 confirmed declaration-free parent `SkolemSemiabelian`). All 350 requested safe names (350 distinct safe names; 182 private) were covered with 0 missing; 1 compiler-generated unsafe auxiliary (`SkolemSemiabelian.lucasCounterInt._unsafe_rec`, in `Defs.Core` only and unused by the compared theorem) was skipped from export and covered by native replay.

The six export runs use `leanchecker --from-export`, `leanchecker-paranoid --from-export`, `lean4lean --import` (28,797 declarations), `con-leche` (28,800 declarations), `con-ron` (28,800 declarations), and bundled NanoDa (30,328 declarations). The script passes each of `con-leche` and `con-ron` the export file alone; both run in their default verified mode (reported as `--verified`).

For a seventh run, pass `SkolemSemiabelian_export.ndjson.nanoda.json` from the new run directory under `.lake/kernel_replay/` to standalone NanoDa 0.4.32. In the separate batch procedure with the default single batch, the corresponding file is `batches/all/export.ndjson.nanoda.json` relative to the run directory. The two NanoDa runs use different versions of the same checker. All seven export runs passed on export `d1272955af03eec334e4afcb72ebcf52fb20633b60cd3939afe65d33167f34f5` (28,800 declaration records, 156,025,828 bytes). Both versions of NanoDa reported 30,328 declarations, zero type-checking errors, and one separate pretty-printer diagnostic (`"Unable to print axioms"`). The Lean probes list the axioms directly (`10` declarations all use `[propext, Classical.choice, Quot.sound]`).

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
