<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

The main results follow from cited external results, including two lemmas of the companion paper [DE]. For curves, one of these inputs includes a compactness step also proved in this paper’s own proof of Lemma 2.2. The inputs are explicit hypotheses. No custom axioms are declared.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | the proofs check in Lean's own kernel | passed |
| nanoda | an independent proof checker | passed |
| Comparator | the ten compared theorems match their stated Lean declarations | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_almost_every_metric_distinct_minimal_submanifold_areas/
<!-- LIVE-LINKS-END -->

# Lean 4 formalization: For almost every metric, different minimal submanifolds have different areas

Theorem numbers as in version 2 of the paper.

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_almost_every_metric_distinct_minimal_submanifold_areas).

The formalization covers Theorem 1.1, the two main statements of the abstract on areas and widths, Corollary 1.2 (a)–(e), Theorem 1.3 (a)–(c) and Theorem 1.4. The width results cover curves (`m = 1`) in all dimensions `n ≥ 2` and hypersurfaces (`m = n - 1`) in dimensions `3 ≤ n ≤ 7`. In Theorem 1.3(b), the tensor path and its time derivative are given on the whole real line, both smooth jointly in time and position.

- **Ten compared theorems plus five full-dimensional library theorems.** All fifteen paper theorems are exported in `DistinctAreas/Paper/Theorems.lean` and verified by Lean's kernel and `nanoda` given the cited results as explicit hypotheses, with no custom axioms (no `sorry`). `RegistryChallenge.lean` (984 lines, Mathlib-only imports) states ten of these theorems for an independent check with `lake comparator`: Theorem 1.1, the abstract claim on areas, Corollary 1.2 (a)–(e), and the standalone codimension-one (`2 ≤ n ≤ 7`) versions of Theorems 1.3 (a), 1.3 (b), and 1.4. The five full-dimensional theorems (`theorem_1_3_a_general`, `theorem_1_3_b_general`, `theorem_1_3_c_general`, `theorem_1_4_general`, and `abstract_widths_sentence`) depend on the general mod-2 cycle definitions in `MinimalEquidistribution` and are verified in the library outside `comparator.json`.
- **Cited external results (published theorems and preprints) and cited companion lemmas are typed hypotheses, never axioms.**
  - Corollary 1.2 (a)–(d) use no external hypotheses.
  - Theorem 1.1 and the abstract claim on areas use three published theorems: `LaplaceSolvability`, `SchauderEstimate`, and `StationaryNetworks`.
  - Corollary 1.2 (e) uses `AllardCompactness` and `StationaryNetworks`.
  - All three standalone codimension-one results (`theorem_1_3_a`, `theorem_1_3_b`, `theorem_1_4`) use `WidthsRealizedByHypersurfaces` and `WidthsRealizedByGeodesics`. Theorem 1.3 (b) and Theorem 1.4 also use `CompactnessBoundedIndex` and the three hypotheses of Theorem 1.1. Only Theorem 1.4 uses `WeylLaw` among these three.
  - The five full-dimensional theorems (`theorem_1_3_a_general`, `theorem_1_3_b_general`, `theorem_1_3_c_general`, `theorem_1_4_general`, `abstract_widths_sentence`) prove the envelope theorem (`MinimalEquidistribution.theorem_1_6`) and localized deformation (`MinimalEquidistribution.proposition_4_2`) inside the library, and take as explicit typed hypotheses:
    - constancy theorems from geometric measure theory: `VarifoldConstancy` (Allard 1972; Simon, Theorem 41.1) and, for Theorem 1.3 (c) and the abstract widths sentence, `Mod2CycleConstancy` (De Lellis–Hirsch–Marchese–Stuvard, Lemma 6.4 in the IAS copy / Lemma 7.4 in arXiv:1909.05172, citing De Pauw–Hardt, Theorem 7.6, applied in straightening charts with constant mod-2 multiplicity on connected overlaps; Federer, 4.2.26 and 4.1.31(2); Fleming 1966);
    - Almgren–Pitts and Federer min-max tools (`SweepoutDomainRestriction`, `DiscreteInterpolation`, `AlmgrenExtension`, `FlatHomotopyThreshold`, `PittsVarifoldConvergence`, `PittsTightening`, and for Theorem 1.3 (c) and the abstract widths sentence `FedererCycleCompactness`), plus `WeylLawGeneral` (for Theorem 1.4 and the abstract widths sentence) and the three hypotheses of Theorem 1.1 (for Theorem 1.4 and the abstract widths sentence; `StationaryNetworks` also for 1.3 (c));
    - two cited lemmas from [the companion paper on equidistribution](https://doi.org/10.5281/zenodo.25530726) [DE]. Lemma 2.1(C) (`Lemma_2_1_C_Stmt`) gives compactness of `b`-admissible varifolds along converging metrics for fixed `b ≥ 1` and masses in `[a, Λ]` with `0 < a ≤ Λ`. Lemma 2.1(E) (`Lemma_2_1_E_Stmt`) gives the almost-minimizing criterion.
- **Fixed width generator parameterization.** The five full-dimensional width theorems are stated for a fixed cohomology cocycle `lam` satisfying `IsWidthGenerator n m M lam`. Only Theorem 1.4 and the abstract widths statement among these five take `WeylLawGeneral n m M lam`. The cocycle must be a non-coboundary, with positive first width and finite widths at every positive index for every metric. The proofs use the exact same chosen class `lam` across the generator, domain-restriction, and Weyl-law hypotheses. Identifying `lam` with the canonical ball-collapse cohomology class of the space of mod-2 cycles is external to Lean.
- **Proved here, including details implicit in the paper.** The library proves unique continuation for elliptic inequalities, the smoothness of the solutions, the Fredholm property of the linearized equations, the compactness of closed geodesics of bounded length for converging metrics, the countability of closed manifolds up to diffeomorphism, the envelope theorem and localized deformation theorem of `[DE]`, and the neighborhood map homotopic after inclusion used in the cubical cover step (`CubicalRetraction.lean`, which does not require fixing the subcomplex `A`). (The finite mod-2 cycle realization bridge and the cup-product cover argument for Theorem 1.3 (c) follow the paper's own proof in Section 4.)
- **Scope of Lemma 2.2.** For curves, the compactness input from [DE] above includes the case of Lemma 2.2 with masses bounded away from zero. Both papers give the argument using totally geodesic slices. Lean assumes that compactness result. Corollary 1.2 (e) uses `AllardCompactness` for a single metric. Lean does not prove Lemma 2.2 in full. The formal proof of Theorem 1.1 does not need it. The expository remarks and literature comparisons in Sections 1 and 6 are outside Lean.

Start with [WHAT_TO_READ.md](WHAT_TO_READ.md). The scope of each statement is in [CLAIM_MAP.tsv](CLAIM_MAP.tsv).

## How to verify

Install Lean 4 with `elan` and run, in this folder:

```bash
./scripts/check.sh
```

Expected final output:

```text
PASS Build, source scan and mapped declaration audit.
```

The script verifies `FROZEN_STATEMENTS_SHA256SUMS`, scans all Lean sources, builds `DistinctAreas` and `RegistrySolution`, and checks Lean's kernel axiom reports for every declaration in `CLAIM_MAP.tsv`. To check the ten compared statements in `RegistryChallenge.lean` independently, run `lake comparator` (and `lake comparator --paranoid`) on `comparator.json`.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
