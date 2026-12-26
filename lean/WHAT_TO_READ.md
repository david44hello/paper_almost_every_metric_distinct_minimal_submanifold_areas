# What to read

This guide explains what the Lean files prove about *For almost every metric, different minimal submanifolds have different areas* (version 2) and where to look.

The comments above the compared theorems name all hypotheses. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

## The short version

1. All fifteen formalized theorems of the paper are in `DistinctAreas/Paper/Theorems.lean`, under their numbers: the ten compared theorems of `RegistryChallenge.lean` plus the five full-dimensional theorems (`theorem_1_3_a_general`, `theorem_1_3_b_general`, `theorem_1_3_c_general`, `theorem_1_4_general`, `abstract_widths_sentence`).
2. The core definitions are in `DistinctAreas/Defs/All.lean`, `DistinctAreas/Paper/Statements.lean`, `DistinctAreas/Paper/ClosedGeodesics.lean`, `DistinctAreas/Paper/WidthStatements.lean`, `DistinctAreas/General/Statements.lean`, and `MinimalEquidistribution/Defs/`.
3. The published theorems and companion-paper lemmas that appear as typed hypotheses are in `DistinctAreas/Inputs/`, `DistinctAreas/General/Inputs.lean`, `MinimalEquidistribution/Inputs/Published.lean`, and `MinimalEquidistribution/Paper/Thm16Lock.lean`.

To trust the result, read these files. Lean and `nanoda` check the rest.

**Range.** Every main theorem and abstract claim of the paper is proved: Theorem 1.1, Corollary 1.2 (a)–(e), Theorem 1.3 (a)–(c), and Theorem 1.4 in the full dimensional range of the paper (`ValidWidthDim n m`: curves `m = 1` in any closed connected manifold of dimension `n ≥ 2`, and hypersurfaces `m = n - 1` in dimensions `3 ≤ n ≤ 7`).

**Comparator scope.** `RegistryChallenge.lean` (984 lines, Mathlib-only imports) states ten compared theorems for `lake comparator` (`comparator.json`): Theorem 1.1, the abstract claim on areas, Corollary 1.2 (a)–(e), and the standalone codimension-one (`2 ≤ n ≤ 7`) versions of Theorems 1.3 (a), 1.3 (b), and 1.4. The five full-dimensional theorems depend on the general mod-2 cycle definitions in `MinimalEquidistribution` and are verified by Lean's kernel and `nanoda` inside the library outside `comparator.json`.

## Cited external results (published theorems and preprints, typed hypotheses)

| Name in Lean | What it says | Source | Used in |
| --- | --- | --- | --- |
| `LaplaceSolvability` | On a closed connected Riemannian manifold of dimension `m ≥ 1`, for every smooth `f` with mean value zero there is a smooth `u` with `-Δu = f`, in the weak sense | T. Aubin, *Some Nonlinear Problems in Riemannian Geometry*, 1998, Theorem 4.7 | Theorems 1.1, 1.3 (b) codim-1, 1.4 (both), abstract (both) |
| `SchauderEstimate` | The interior estimate in `C^{2,β}` on two concentric balls of `ℝ^m`, for a scalar elliptic operator of second order with smooth coefficients, symmetric positive definite principal part, no zeroth-order term and smooth functions, for `0 < β < 1` and radii `0 < r < R` | D. Gilbarg, N. Trudinger, *Elliptic Partial Differential Equations of Second Order*, Corollary 6.3; Aubin, Section 3.61 | Theorems 1.1, 1.3 (b) codim-1, 1.4 (both), abstract (both) |
| `StationaryNetworks` | On a closed Riemannian manifold a stationary integral 1-varifold is a finite sum of geodesic segments with positive integer multiplicities | W. K. Allard, F. J. Almgren, Invent. Math. 34 (1976), 83–97, theorem in Section 3 | Theorems 1.1, 1.3 (b) codim-1, 1.3 (c), 1.4 (both), abstract (both), Corollary 1.2 (e) |
| `AllardCompactness` | For one metric on a closed manifold the stationary integral 1-varifolds of mass at most `I` form a compact set for weak convergence | W. K. Allard, Ann. of Math. 95 (1972), Theorem 6.4 | Corollary 1.2 (e) |
| `WidthsRealizedByHypersurfaces` | For `3 ≤ n ≤ 7` each codimension-one width `ω_p(g)` is a nonempty finite sum of areas, with positive integer multiplicities, of disjoint connected closed embedded minimal hypersurfaces, with total index at most `p` | K. Irie, F. C. Marques, A. Neves, Ann. of Math. 187 (2018), Proposition 2.2 | Codimension-one Theorems 1.3 (a), (b), 1.4 |
| `WidthsRealizedByGeodesics` | On a closed connected surface each codimension-one width is a nonempty finite sum of lengths of primitive closed geodesics, distinct up to starting point and orientation, with positive integer multiplicities | O. Chodosh, C. Mantoulidis, Publ. Math. IHES 137 (2023), Theorem 1.2 | Codimension-one Theorems 1.3 (a), (b), 1.4 |
| `CompactnessBoundedIndex` | For `3 ≤ n ≤ 7` and metrics `g_j → g`, connected closed embedded minimal hypersurfaces of bounded area and index have a subsequence that converges to a minimal hypersurface of the same kind with the same index bound and positive integer multiplicity | B. Sharp, J. Differential Geom. 106 (2017), Theorem A.6 in arXiv:1501.02703 | Codimension-one Theorems 1.3 (b), 1.4 |
| `WeylLaw` | There is a constant `a > 0`, depending only on `n`, with `ω_p(g) p^{-1/n} → a vol_g(M)^{(n-1)/n}` | Y. Liokumovich, F. C. Marques, A. Neves, Ann. of Math. 187 (2018), Theorem 1.1 | Codimension-one Theorem 1.4 |
| `VarifoldConstancy` | A finite stationary integral `m`-varifold whose weight support lies in a connected closed embedded minimal `m`-submanifold is a nonnegative integer multiple of its varifold | W. K. Allard, Ann. of Math. 95 (1972); L. Simon, *Lectures on Geometric Measure Theory*, Theorem 41.1 | Full-dimensional Theorems 1.3 (a), (b), (c), 1.4, abstract widths |
| `Mod2CycleConstancy` | Two mod-2 integral `m`-cycles whose supports in an open set `W` lie in a connected smooth embedded `m`-submanifold `N` (relatively closed in `W`) and both have positive weight in `W` have zero mod-2 difference mass in `W` | C. De Lellis, J. Hirsch, A. Marchese, S. Stuvard, *Regularity of area minimizing currents mod p*, Lemma 6.4 in the IAS copy / Lemma 7.4 in arXiv:1909.05172 (citing T. De Pauw, R. Hardt, Theorem 7.6; plane version applied in straightening charts with constant mod-2 multiplicity on connected overlaps); H. Federer, *Geometric Measure Theory*, 4.2.26 and 4.1.31(2); W. H. Fleming, Trans. AMS 121 (1966) | Full-dimensional Theorem 1.3 (c), abstract widths |
| `SweepoutDomainRestriction` | For every `ε > 0`, existence of a mass-continuous `p`-sweepout with supremum mass within `ε` of `ω_p^m(g)` defined on a cubical subcomplex of dimension `≤ (n - m)p` in `[0, 1]^{2(n - m)p + 1}` | X. Wu, arXiv:2612.08553, Lemma 2.3 | Full-dimensional Theorems 1.3 (a), (b), (c), 1.4, abstract widths |
| `DiscreteInterpolation` | From an `F`-continuous map on a cubical subcomplex to a subdivision and fine vertex data with controlled neighbor mass jumps, flat proximity and vertex mass bound. The original map has oscillation at most δ on every new cell in both flat and Pitts distance | Y. Liokumovich, F. C. Marques, A. Neves, Ann. of Math. 187 (2018), Theorem 2.10 and Appendix A; F. C. Marques, A. Neves, Ann. of Math. 179 (2014), Theorem 13.1(i); T. Zhang, Z. Zhu, arXiv:2611.36864, Appendix A | Full-dimensional Theorems 1.3 (a), (b), (c), 1.4, abstract widths |
| `AlmgrenExtension` | From fine vertex data on a cubical subcomplex with small adjacent mass jumps to a mass-continuous extension with controlled cell mass oscillation | Y. Liokumovich, F. C. Marques, A. Neves, Ann. of Math. 187 (2018), Theorem 2.11; X. Wu, arXiv:2612.08553, Lemma 2.4 | Full-dimensional Theorems 1.3 (a), (b), (c), 1.4, abstract widths |
| `FlatHomotopyThreshold` | Uniform flat-distance threshold (depending on ambient cubical dimension) under which two flat-continuous maps on the same cubical domain are flat-homotopic | Y. Liokumovich, F. C. Marques, A. Neves, Proposition 2.12; F. C. Marques, A. Neves, Invent. Math. 209 (2017), Proposition 3.5 and Appendix A; L. Guth and Y. Liokumovich, Theorem 2.3 | Full-dimensional Theorems 1.3 (a), (b), (c), 1.4, abstract widths |
| `PittsVarifoldConvergence` | Flat convergence together with limsup of the masses at most the mass of the limit implies convergence of the associated varifolds in the Pitts metric | J. T. Pitts, *Existence and Regularity of Minimal Surfaces on Riemannian Manifolds*, 1981, 2.1(20) | Full-dimensional Theorems 1.3 (a), (b), (c), 1.4, abstract widths |
| `PittsTightening` | Compatible tightening maps on mass-bounded varifolds and cycles. The varifold map is continuous, fixes stationary varifolds and strictly decreases mass otherwise. On F-continuous cubical families the cycle map preserves F-continuity and flat homotopy class. | J. T. Pitts, 1981, Theorem 4.3 | Full-dimensional Theorems 1.3 (a), (b), (c), 1.4, abstract widths |
| `FedererCycleCompactness` | Flat compactness of mod-2 integral `m`-cycles of uniformly bounded mass, with lower semicontinuity of weight on every open set. Along the chosen subsequence, the differences from the limit admit fillings whose masses tend to zero. | H. Federer, *Geometric Measure Theory*, 4.2.17 and 4.2.26; W. H. Fleming, Trans. AMS 121 (1966) | Full-dimensional Theorem 1.3 (c), abstract widths |
| `WeylLawGeneral` | General Weyl law `ω_p^m(g) p^{-(n-m)/n} → a vol_g(M)^{m/n}` with `a > 0` uniform over metrics for fixed `M` and `lam` | X. Wu, arXiv:2612.08553, Theorem 1.1; Y. Liokumovich, F. C. Marques, A. Neves, Ann. of Math. 187 (2018), Theorem 1.1; L. Guth, Y. Liokumovich, Geom. Topol. 29 (2025); B. Staffa, arXiv:2410.23192 | Full-dimensional Theorem 1.4, abstract widths |

## Cited lemmas from the companion equidistribution paper `[DE]`

The paper cites Dave Goel, *Density and equidistribution of minimal submanifolds in every codimension for almost every metric*, preprint, 2026, doi:10.5281/zenodo.25530726 (`[DE]`). Inside this library, Theorem 1.6 (the envelope theorem, `MinimalEquidistribution.theorem_1_6`) and Proposition 4.2 (the localized deformation theorem, `MinimalEquidistribution.proposition_4_2`) of `[DE]` are **proved** from the Almgren–Pitts tools and Lemma 2.1 (C),(E) of `[DE]`, and are discharged within the library. Two supporting lemmas of `[DE]` remain explicit typed hypotheses of the five full-dimensional theorems:

| Name in Lean | What it says | Source | Used in |
| --- | --- | --- | --- |
| `Lemma_2_1_C_Stmt` | Compactness of `b`-admissible varifold classes `V_b^m(g_j)` along converging metrics `g_j → g` for uniformly bounded masses in `[a, Λ]` for fixed `b ≥ 1` and `0 < a ≤ Λ` | `[DE]`, Lemma 2.1 (C) | Full-dimensional Theorems 1.3 (a), (b), (c), 1.4, abstract widths |
| `Lemma_2_1_E_Stmt` | Almost-minimizing criterion: for `b ≥ 1`, a nonzero stationary finite `m`-varifold that is almost minimizing in at least one annulus of every `b`-admissible family belongs to `V_b^m(g)` | `[DE]`, Lemma 2.1 (E) | Full-dimensional Theorems 1.3 (a), (b), (c), 1.4, abstract widths |

## The definitions

- **Closed manifolds.** `ClosedManifold m` is a nonempty compact Hausdorff smooth manifold of dimension `m` without boundary. It need not be connected or orientable. Theorem 1.1 asks for connectedness of `M` separately.
- **Metrics.** `SymTensor n M` is the space of smooth symmetric 2-tensors, and `Met n M` is the subset of the positive definite ones, with the `C^∞` topology. `SmoothFun n M` is the space of smooth functions with the same topology.
- **Shy and residual.** `IsShy S` says that `S` is a Borel set and that there is a compactly supported Borel probability measure `μ` with `μ(S - g) = 0` for all `g`. `InShyBorel S` says that `S` lies in such a set. "Residual" is Mathlib's `residual`.
- **Planes and varifolds.** `Plane n M` is the space of all linear subspaces of tangent spaces, of all dimensions. A varifold is a measure on `Plane n M`. `IsIntegralVarifold m g V`, `IsStationary g V`, `IsMinimalImmersion g S f`, and `immersedVarifold g S f` are defined in `DistinctAreas/Defs/All.lean`.
- **The sets `S_m(g)`.** `stationaryClass g m`: for `m = 1` all nonzero stationary integral 1-varifolds, for `m ≥ 2` the varifolds of closed minimal immersions of dimension `m`.
- **The property (1).** `HasIndependentMasses g` says that every rational linear relation among masses of elements of `S_1(g) ∪ ... ∪ S_{n-1}(g)` holds as a signed measure relation among the varifolds themselves.
- **General `m`-cycle widths and fixed `lam`.** In `MinimalEquidistribution/Defs/`, `Mod2Cycle m M` is the space of mod-2 integral `m`-cycles, `ZeroCycleComp m M` is the path component of zero, and `mWidth m lam g hg p` is `ω_p^m(g)` defined from flat-continuous cubical sweepouts of bounded mass without concentration of mass whose pullback of a fixed cohomology class `lam : Cocycle (ZeroCycleComp m M) (n - m)` has nonzero `p`-th cup power. The five full-dimensional theorems take a fixed `lam` satisfying `IsWidthGenerator n m M lam` (and `WeylLawGeneral n m M lam` for Theorem 1.4 and the abstract widths claim), using the exact same `lam` throughout. Identifying `lam` as the canonical ball-collapse cohomology generator is external to Lean.
- **Valid width dimensions.** `ValidWidthDim n m` is `(2 ≤ n ∧ m = 1) ∨ (3 ≤ n ∧ n ≤ 7 ∧ m = n - 1)`.
- **Equidistributed on average.** `IsMEquidistributed m lam g P` states that every `ω_{P i}^m(g)` is realized in `S_m(g)` and that for every choice of realizers and every continuous symmetric 2-tensor `k`, the averaged trace ratio converges to `(m / n) * (1 / vol_g(M)) * ∫ tr_g k dvol_g`.

## The theorems

| Paper | Lean, in `Paper/Theorems.lean` | Main steps |
| --- | --- | --- |
| Theorem 1.1 | `theorem_1_1` | `Main/TheoremMain`, `Main/ShyForm`, `Main/Borel`, `Main/Assembly`, `Network/Sound`, `Surface/Sound` |
| Abstract (areas) | `abstract_main_sentence` | Theorem 1.1 and Corollary 1.2 (b) |
| Corollary 1.2 (a), (d) | `corollary_1_2_a`, `corollary_1_2_d` | `Main/Corollaries` |
| Corollary 1.2 (b) | `corollary_1_2_b` | `Main/Embedded`, `Minimal/*`, `Analysis/UniqueContinuation` |
| Corollary 1.2 (c) | `corollary_1_2_c` | `Main/Geodesics`, `Network/GeodesicEquation`, `Geometry/TangentLines` |
| Corollary 1.2 (e) | `corollary_1_2_e` | `Main/NetSpace` |
| Theorem 1.3 (a) codim-1 | `theorem_1_3_a` | `Width/Classes`, `Width/Sums`, Corollary 1.2 (a) |
| Theorem 1.3 (b) codim-1 | `theorem_1_3_b` | `Width/Continuity`, `Width/Envelope`, `Width/Limits`, `Width/Derivative` |
| Theorem 1.4 codim-1 | `theorem_1_4` | `Equidistribution/*` |
| Theorem 1.3 (a) general | `theorem_1_3_a_general` | `MinimalEquidistribution/Proofs/Envelope`, `General/RegularityBridge`, `General/WidthsGeneral` |
| Theorem 1.3 (b) general | `theorem_1_3_b_general` | `MinimalEquidistribution/Proofs/Envelope`, `General/RegularityBridge`, `General/WidthsGeneral` |
| Theorem 1.3 (c) general | `theorem_1_3_c_general` | `General/CurveCycles`, `General/RegularityBridge`, `General/CubicalRetraction`, `General/CupProductCover`, `MinimalEquidistribution/Proofs/LocalizedDeformation`, `General/WidthsGeneral` |
| Theorem 1.4 general | `theorem_1_4_general` | `MinimalEquidistribution/Proofs/Section5Shy`, `General/RegularityBridge`, `General/WidthsGeneral` |
| Abstract (widths) | `abstract_widths_sentence` | `General/WidthsGeneral` combining 1.3 (a)–(c) and 1.4 on one residual/shy-complement set |

## How the new full-dimensional proofs go

1. **Regularity bridge (`General/RegularityBridge.lean`, `General/CurveCycles.lean`).**
   - For curves (`m = 1`, `n ≥ 2`), `admissibleVarifolds 1 b g = IV 1 g = stationaryClass g 1`. Using `StationaryNetworks` (Allard–Almgren), the support of `V` decomposes into finitely many smooth embedded geodesic arcs disjoint from a finite set of vertices and transverse crossings. Applying `Mod2CycleConstancy` on each open arc gives an injection into K-bit strings. This proves finiteness of the mod-2 1-cycles supported in `varifoldSupport V` (`finite_cycles_curve`).
   - For hypersurfaces (`m = n - 1`, `3 ≤ n ≤ 7`), every `V ∈ admissibleVarifolds (n - 1) b g` has `HasOptimalRegularity g V` (every point of `varifoldSupport V` has an embedded minimal hypersurface chart). Connected components of `varifoldSupport V` are closed connected embedded minimal hypersurfaces (`exists_embeddedMinimal_of_component`, proving stationarity via `IsLocalMin.hasDerivAt_eq_zero` on the difference between auxiliary energy and actual area), `VarifoldConstancy` represents `V` as a positive integer linear combination of these components (`admissibleVarifolds_hypersurface_subset_stationaryClass`), and `Mod2CycleConstancy` gives finiteness of the supported mod-2 `(n-1)`-cycles by the same injection argument (`finite_cycles_hypersurface`).
2. **Theorems 1.3 (a) and 1.3 (b) (`General/WidthsGeneral.lean`).** `MinimalEquidistribution.theorem_1_6` (proved in the library) produces realizers in `admissibleVarifolds m p g ⊆ stationaryClass g m`; `HasIndependentMasses g` gives uniqueness (1.3 (a)) and forces almost-everywhere derivatives of the locally Lipschitz function `t ↦ ω_p^m(γ t)` to converge to `D_{γ'(0)}(V)` as `t → 0` via `Lemma_2_1_C_Stmt` (1.3 (b)).
3. **Theorem 1.3 (c) (`General/CubicalRetraction.lean`, `General/CupProductCover.lean`, `General/WidthsGeneral.lean`).** If `ω_p^m(g) = ω_{p+1}^m(g)`, the proof chooses and tightens sweepouts. Near the unique realizer, it compares the map separately with constant maps of value `Φ(x₀)` via `FlatHomotopyThreshold`. The pullback of `lam` is a coboundary on the subcomplex `Y`. If its `p`-th power vanished on `Z` as well, the cubical cover lemma would force global vanishing of the `(p+1)`-st power. Thus `Z` carries a `p`-sweepout. Localized deformation lowers its mass below the width, a contradiction.
4. **Theorem 1.4 and the abstract widths claim (`General/WidthsGeneral.lean`).** Intersecting the residual/shy-complement set `U` of Theorem 1.1 with `equidistGoodSet m lam κ` defined in `MinimalEquidistribution/Defs/WidthsAndClasses.lean` for a dense sequence `κ` chosen in `General/WidthsGeneral.lean` yields a residual set `U' ⊆ U` with shy complement in `Met(M)` on which Theorem 1.4 and all four clauses of the abstract widths sentence hold simultaneously.

## What is not covered

- Lemma 2.2 of the paper on compactness (not needed for the Lean proof of Theorem 1.1; its one-metric `m = 1` case is `AllardCompactness` in Corollary 1.2 (e), and compactness of `b`-admissible classes along converging metrics is the companion-paper hypothesis `Lemma_2_1_C_Stmt`).
- The expository remarks and comparison with earlier results in Sections 1 and 6.

## Checks

The library is checked by Lean 4 (`v4.35.0`), the independent proof checker `nanoda`, and `lake comparator` (standard and `--paranoid` modes on the ten compared statements in `RegistryChallenge.lean` via `comparator.json`).
