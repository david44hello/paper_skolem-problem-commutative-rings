# The Skolem Problem Is Decidable in Every Finitely Generated Commutative Ring

Author: Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))

## Paper (`v3`)

- **Standalone paper (`v3`, 33 pages, 2 figures, 1 summary table; first version December 13, 2026; this version December 17, 2026):**
  - Proves that the Skolem Problem is algorithmically decidable in every finitely generated commutative unitary ring, unifying zero, positive, and mixed characteristic with arbitrary nilpotents and integer torsion.
  - Establishes an unrestricted effective Mordell–Lang theorem for semiabelian varieties over every finitely generated field of characteristic zero, lifting from number fields to arbitrary transcendence degree without injective specializations via algebraic invariant-subvariety certificates and single-disk $p$-adic Mahler–Tate interpolation.
  - Over every $\mathbb{Z}$-torsion-free finitely generated ring (retaining arbitrary nilpotents), computes exact semilinear zero sets of linear recurrences and algebraic-target linear orbits and proves $\mathbb{Z}$-torsion-freeness is sharp for semilinearity via $\mathbb{Z} \times \mathbb{F}_p[t]$.
  - Over number fields, computes the sporadic-plus-translate decomposition of $S$-integral points on semiabelian varieties and all non-degenerate solutions to all-arity $S$-unit equations, and computes all simultaneous orbit intersections for arbitrary affine linear and semiabelian self-maps (deciding Ghioca–Nguyen's affine-ray question and resolving Conjecture 6.3, disproving and correcting its scalar height clause).
  - **Version 3 changes:** Adds Abstract Lean 4 formalization & priority statements with page-1 footnotes linking our verified Lean 4 formalization (`tag v2.02`, commit `63e4d458`), expands the UTC public-release chronology and scope comparison to include Kravatskiy (`arXiv:2612.25347`), Alpöge–Anonymous–Claude (`AAC26`), Baccetti & GPT-6.3 Astra (`BA26`), and Jian & He (`JH26`), adds the corresponding References, and tightens layout cleanly to 33 pages.
  - **Preprints:** Zenodo Concept DOI [`https://doi.org/10.5281/zenodo.25179553`](https://doi.org/10.5281/zenodo.25179553); Hexagon Math [`https://hexagonmath.org/2612.01979`](https://hexagonmath.org/2612.01979) (`hexagon:2612.01979`).

## What is in this repository

- `paper/Goel_skolem_commutative_rings.pdf` — frozen PDF of `v3` (MD5 `1aa51eba3d5b8eeb3bd131f624ac0ef3`, SHA-256 `bec2921d5a1644b039e5e29eccfe28b4086277197dfa0cda6527dae557c94ac2`).
- `tex/goel_skolem_semiabelian_ml_v3.tex` — standalone public LaTeX source (MD5 `21fc010fa0216f1309ae8608393232d3`, compiles cleanly with `pdflatex` with all figures inlined).
- Lean 4 formalization archive: preserved on tag [`v2.02`](https://github.com/david44hello/paper_skolem-problem-commutative-rings/tree/v2.02) (commit `63e4d458`).

## Rights

All rights reserved.
