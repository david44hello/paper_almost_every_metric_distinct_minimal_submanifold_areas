# For almost every metric, different minimal submanifolds have different areas

Lean 4 formalization of all main theorems and abstract claims of the paper with this title by Dave Goel ([doi:10.5281/zenodo.25533821](https://doi.org/10.5281/zenodo.25533821)): Theorem 1.1, Corollary 1.2 (a)–(e), Theorem 1.3 (a)–(c), and Theorem 1.4 in the full dimensional range of the paper (curves $`m = 1`$ in all dimensions $`n \ge 2`$, and hypersurfaces $`m = n - 1`$ in dimensions $`3 \le n \le 7`$).

Can two different closed minimal submanifolds of a Riemannian manifold have the same area? On a round sphere they can: all great circles have the same length. For almost every metric on a closed connected manifold of dimension $`n\ge2`$ this does not happen. The areas of the connected closed embedded minimal submanifolds, of all dimensions from $`1`$ to $`n-1`$ together, are linearly independent over the rational numbers.

For the min-max widths of curves in all dimensions $`n \ge 2`$ and of hypersurfaces in dimensions $`3 \le n \le 7`$, the library proves that for almost every metric the widths are pairwise different ($`\omega_p^m(g) < \omega_{p+1}^m(g)`$), each width is realized by a unique geodesic net or minimal hypersurface with multiplicities, each width is differentiable along every smooth path of metrics, and a sequence of these unique minimal objects becomes equidistributed on average.

**What rests on what.**

| Statement | Cited external results (published theorems and preprints) and companion lemmas supplied as typed hypotheses |
| --- | --- |
| Theorem 1.1 and the abstract claim on areas | three: the Laplace equation on closed manifolds (Aubin, Theorem 4.7), the interior Schauder estimate (Gilbarg and Trudinger, Corollary 6.3), the structure of stationary integral 1-varifolds (Allard and Almgren 1976) |
| Corollary 1.2 (a), (b), (c), (d), for one metric with the property (1) | none |
| Corollary 1.2 (e), for one metric with the property (1) | two: Allard's compactness theorem (1972, Theorem 6.4) for one metric and dimension 1, and the structure theorem of Allard and Almgren |
| Theorem 1.3 (a) in codimension one (compared) | two: realization of codimension-one widths by minimal hypersurfaces (Irie, Marques and Neves 2018, Proposition 2.2) and, on surfaces, by closed geodesics (Chodosh and Mantoulidis 2023, Theorem 1.2) |
| Theorem 1.3 (b) in codimension one (compared) | six: the three of Theorem 1.1, the two of part (a), and compactness of minimal hypersurfaces with bounded area and index (Sharp 2017, Theorem A.6) |
| Theorem 1.4 in codimension one (compared) | seven: the six of Theorem 1.3 (b) and the Weyl law for codimension-one widths (Liokumovich, Marques and Neves 2018, Theorem 1.1) |
| Theorems 1.3 (a), (b), (c), Theorem 1.4, and abstract widths claim in full dimensional range (library theorems in `lean/DistinctAreas/Paper/Theorems.lean`) | constancy theorems (`VarifoldConstancy`: Allard 1972 / Simon Theorem 41.1; `Mod2CycleConstancy`: De Lellis–Hirsch–Marchese–Stuvard Lemma 6.4 / De Pauw–Hardt Theorem 7.6 / Federer 4.2.26 / Fleming 1966), Almgren–Pitts and Federer min-max tools, `WeylLawGeneral`, the three hypotheses of Theorem 1.1 (where used), and two cited lemmas (`Lemma_2_1_C_Stmt`, `Lemma_2_1_E_Stmt`) of the companion equidistribution paper (its envelope theorem and localized deformation theorem are proved inside the library) |

Every cited result is a typed hypothesis of the Lean theorem that uses it, never an axiom. All fifteen paper theorems are verified given the cited results as explicit hypotheses, with no custom axioms.

**What is in this repository:**

- [`lean/`](lean/README.md) — Lean 4 library, statements, proofs, verification script, and scope documentation.
- `LICENSE`, `NOTICE` — Apache License 2.0.

## What is compared

`lean/RegistryChallenge.lean` (984 lines, Mathlib-only imports) states ten compared theorems for `lake comparator` (`lean/comparator.json`): Theorem 1.1, the abstract claim on areas, Corollary 1.2 (a)–(e), and the standalone codimension-one ($`2 \le n \le 7`$) versions of Theorems 1.3 (a), 1.3 (b), and 1.4. The five full-dimensional theorems (`theorem_1_3_a_general`, `theorem_1_3_b_general`, `theorem_1_3_c_general`, `theorem_1_4_general`, and `abstract_widths_sentence`, parameterized by a fixed width generator $`\lambda`$ satisfying `IsWidthGenerator`) are exported in `lean/DistinctAreas/Paper/Theorems.lean` and checked by Lean's kernel and `nanoda` outside `lean/comparator.json`.

## Check it

```bash
cd lean
./scripts/check.sh
```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `LICENSE`.
