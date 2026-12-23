# The Skolem Problem Is Decidable in Every Finitely Generated Commutative Ring

Author: Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))

## Abstract

We prove that the Skolem Problem is algorithmically decidable in every finitely generated commutative unitary ring, and we establish an unrestricted effective Mordell–Lang theorem for semiabelian varieties over every finitely generated field of characteristic zero, lifting from number fields to arbitrary transcendence degree without injective specializations via algebraic invariant-subvariety certificates and $p$-adic Mahler–Tate interpolation. Over every $\mathbb{Z}$-torsion-free finitely generated ring (retaining arbitrary nilpotents), we compute exact semilinear zero sets of linear recurrences and algebraic-target linear orbits, prove $\mathbb{Z}$-torsion-freeness is sharp for semilinearity, and unify characteristic zero with positive characteristic across all finitely generated commutative rings. Over number fields, we compute the sporadic-plus-translate decomposition of $S$-integral points on semiabelian varieties and all non-degenerate solutions to all-arity $S$-unit equations. Finally, we compute all simultaneous orbit intersections for arbitrary affine linear and semiabelian self-maps, deciding Ghioca–Nguyen's affine-ray question and settling the general orbit-intersection and two-variable polynomial-exponential height conjecture (disproving and correcting its scalar clause).

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_skolem-problem-commutative-rings/tree/v2.02/lean (checked with `lake comparator` using `nanoda` 0.4.32; registered on Palomar at https://palomar-registry.org/entry?id=PALOMAR-2026-12-18-000085&version=1 ). One unified statement (`SkolemMahlerLechTarget.skolem_mahler_lech_and_sharp_ring_splitting`) is proved using only Lean's three standard axioms: the non-effective $p$-adic Skolem–Mahler–Lech theorem over $\mathbb{Q}$ and $\mathbb{Z}$, the $\mathbb{Z} \times \mathbb{F}_p[t]$ sharpness counterexample of Theorem 2(b), arithmetic-progression closure of linear recurrences over every commutative ring, and—given a positive integer $e \ge 1$ annihilating the $\mathbb{Z}$-torsion ideal $T$—the mixed-characteristic ring-splitting injection $R \hookrightarrow (R/T) \times (R/eR)$ and exact zero-set intersection in Theorem 2(c). Existence and computation of such a torsion exponent $e$ for finitely generated $R$, effective computability of the semilinear witness and arbitrary nonreduced rings and algebraic targets in Theorem 2(a), positive-characteristic $p_i$-normal decision algorithms in Theorem 2(c), and Theorems 1, 3, and 4 are not formalized as stated.

## Preprints

- Zenodo Concept DOI: https://doi.org/10.5281/zenodo.25179553
- Hexagon Math: https://hexagonmath.org/2612.01979
- MathPreprints: https://mathpreprints.org/GFIJJ.SFUQQ
- Palomar Registry: https://palomar-registry.org/entry?id=PALOMAR-2026-12-18-000085&version=1

## What is in this repository

- `paper/Goel_skolem_commutative_rings.pdf` — paper PDF (`v4`).
- `tex/goel_skolem_semiabelian_ml_v4.tex` — standalone public LaTeX source.
- Lean 4 formalization archive: preserved on tag [`v2.02`](https://github.com/david44hello/paper_skolem-problem-commutative-rings/tree/v2.02) (commit `63e4d458`).

## Rights

All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](timestamps/v4/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 03:08:07 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981266** (`2026-12-23 03:27:48 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
