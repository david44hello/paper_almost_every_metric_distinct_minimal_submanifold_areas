# Notes on scope

## Assumptions

No file declares a custom axiom. All cited external results (published theorems and preprints) and the two cited lemmas of the companion equidistribution paper `[DE]` occur as explicit typed hypotheses, each only in the theorems that use it.

| Theorem of the paper | Typed hypotheses |
| --- | --- |
| Theorem 1.1, abstract main sentence on areas | `LaplaceSolvability`, `SchauderEstimate`, `StationaryNetworks` |
| Corollary 1.2 (a), (b), (c), (d) | none |
| Corollary 1.2 (e) | `AllardCompactness`, `StationaryNetworks` |
| Theorem 1.3 (a), codimension one (compared) | `WidthsRealizedByHypersurfaces`, `WidthsRealizedByGeodesics` |
| Theorem 1.3 (b), codimension one (compared) | `LaplaceSolvability`, `SchauderEstimate`, `StationaryNetworks`, `WidthsRealizedByHypersurfaces`, `WidthsRealizedByGeodesics`, `CompactnessBoundedIndex` |
| Theorem 1.4, codimension one (compared) | the six of Theorem 1.3 (b) codim-1 and `WeylLaw` |
| Theorem 1.3 (a), full dimensional range (`theorem_1_3_a_general`) | `VarifoldConstancy`, `SweepoutDomainRestriction`, `DiscreteInterpolation`, `AlmgrenExtension`, `FlatHomotopyThreshold`, `PittsVarifoldConvergence`, `PittsTightening`, `Lemma_2_1_C_Stmt`, `Lemma_2_1_E_Stmt` |
| Theorem 1.3 (b), full dimensional range (`theorem_1_3_b_general`) | same 9 hypotheses as `theorem_1_3_a_general` |
| Theorem 1.3 (c), full dimensional range (`theorem_1_3_c_general`) | `StationaryNetworks`, `VarifoldConstancy`, `Mod2CycleConstancy`, `SweepoutDomainRestriction`, `DiscreteInterpolation`, `AlmgrenExtension`, `FlatHomotopyThreshold`, `PittsVarifoldConvergence`, `PittsTightening`, `FedererCycleCompactness`, `Lemma_2_1_C_Stmt`, `Lemma_2_1_E_Stmt` |
| Theorem 1.4, full dimensional range (`theorem_1_4_general`) | `LaplaceSolvability`, `SchauderEstimate`, `StationaryNetworks`, `VarifoldConstancy`, `SweepoutDomainRestriction`, `DiscreteInterpolation`, `AlmgrenExtension`, `FlatHomotopyThreshold`, `PittsVarifoldConvergence`, `PittsTightening`, `Lemma_2_1_C_Stmt`, `Lemma_2_1_E_Stmt`, `WeylLawGeneral` |
| Abstract widths sentence (`abstract_widths_sentence`) | `LaplaceSolvability`, `SchauderEstimate`, `StationaryNetworks`, `VarifoldConstancy`, `Mod2CycleConstancy`, `SweepoutDomainRestriction`, `DiscreteInterpolation`, `AlmgrenExtension`, `FlatHomotopyThreshold`, `PittsVarifoldConvergence`, `PittsTightening`, `FedererCycleCompactness`, `Lemma_2_1_C_Stmt`, `Lemma_2_1_E_Stmt`, `WeylLawGeneral` |

Inside the library, `MinimalEquidistribution.theorem_1_6` (Theorem 1.6 of `[DE]`) and `MinimalEquidistribution.proposition_4_2` (Proposition 4.2 of `[DE]`) are proved and discharged before exporting `DistinctAreas/Paper/Theorems.lean`.

## Key conventions

- **Comparator scope.** `RegistryChallenge.lean` (984 lines, Mathlib-only imports) keeps the ten compared theorems listed in `comparator.json`. The five full-dimensional theorems (`theorem_1_3_a_general`, `theorem_1_3_b_general`, `theorem_1_3_c_general`, `theorem_1_4_general`, `abstract_widths_sentence`) are exported in `DistinctAreas/Paper/Theorems.lean`, verified by Lean's kernel and `nanoda`, and scoped outside `comparator.json`.
- **Fixed width generator `lam`.** All five full-dimensional theorems are parameterized by a fixed cohomology cocycle `lam : Cocycle (ZeroCycleComp m M) (n - m)` satisfying `IsWidthGenerator n m M lam` (and `WeylLawGeneral n m M lam` where the Weyl law is used), sharing the exact same `lam` across generator, domain restriction, and Weyl-law hypotheses. Identifying `lam` with the canonical ball-collapse class of the space of mod-2 cycles is external to Lean.
- **Mod-2 constancy citation.** `Mod2CycleConstancy` in `DistinctAreas/General/Inputs.lean` cites De Lellis–Hirsch–Marchese–Stuvard, *Regularity of area minimizing currents mod p*, Lemma 6.4 in the IAS copy / Lemma 7.4 in arXiv:1909.05172 (citing De Pauw–Hardt, Theorem 7.6; plane version applied in straightening charts with constant mod-2 multiplicity on connected overlaps), together with Federer, *Geometric Measure Theory*, 4.2.26 and 4.1.31(2), and Fleming (1966).
- **Default values.** Every smooth map's area measure is proved to exist, be unique, and be finite; `IsWidthGenerator` guarantees positive finite widths `0 < mWidth m lam g hg p < ⊤` for all `p ≥ 1`; and along smooth paths `γ` with `γ 0 ∈ Met n M`, `γ t ∈ Met n M` holds on an open neighborhood of `0`, so the `else 0` branch in the path differentiability statements never enters near `0`.
