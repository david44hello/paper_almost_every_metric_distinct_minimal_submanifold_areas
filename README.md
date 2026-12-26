# For Almost Every Metric, Different Minimal Submanifolds Have Different Areas

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-26)  
**Permanent record:** https://mathpreprints.org/KNLSX.MFQGT  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25663529  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25533820

## Abstract

Can two different minimal submanifolds of a Riemannian manifold have the same area? We prove that for almost every metric on a closed connected manifold the answer is no. More precisely, the areas of the connected closed embedded minimal submanifolds, of all positive dimensions and codimensions together, are linearly independent over the rational numbers. Also two different geodesic nets with integer multiplicities have different lengths. Here almost every is meant in the sense of prevalence, and the same is true for a residual set of metrics. The proof is short. It reduces the problem to finitely many parameters and applies Sard's theorem, and it does not use White's bumpy metrics theorem. For hypersurfaces and residual sets of metrics, results of this kind are due to Marques and Neves and to Mazurowski. We apply the theorem to the min-max widths, a nonlinear analogue of the eigenvalues of the Laplacian. Uhlenbeck proved that for generic metrics all eigenvalues are simple. We prove a counterpart for the widths of curves in all dimensions, and of hypersurfaces in dimensions three to seven. For almost every metric the widths are pairwise different, and each of them is realized by exactly one geodesic net, respectively minimal hypersurface, with multiplicities. The widths are differentiable along each smooth path through such a metric, and a sequence of these unique minimal objects becomes equidistributed on average.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_almost_every_metric_distinct_minimal_submanifold_areas/tree/main/lean

Lean 4 and nanoda 0.4.32 checked 15 principal statements. The command `lake comparator` compared the proofs with 10 of these statements. The other five were checked in the library.

The formalization covers Theorem 1.1, Corollary 1.2 (a)–(e), Theorem 1.3 (a)–(c), Theorem 1.4 and the abstract’s claims about areas and widths. The width results cover curves (`m = 1`) in all dimensions `n ≥ 2` and hypersurfaces (`m = n - 1`) in dimensions `3 ≤ n ≤ 7`.

Corollary 1.2 (a)–(d) use only Lean’s three standard axioms. The other 11 statements take cited results from published work and preprints as explicit hypotheses. No custom axioms are declared. The cited external inputs include solvability of the Laplace equation, the interior Schauder estimate, Allard–Almgren structure and Allard compactness for stationary integral 1-varifolds, realization of widths by minimal hypersurfaces and closed geodesics, bounded-index compactness, the Weyl law, varifold and mod-2 cycle constancy, interpolation, extension, tightening and compactness results of Almgren, Pitts and Federer, and two lemmas from the companion equidistribution paper [DE] (`Lemma_2_1_C_Stmt` and `Lemma_2_1_E_Stmt`).

In Theorem 1.3(b), the tensor path and its time derivative are given on the whole real line, both smooth jointly in time and position.

For each fixed `b ≥ 1` and masses in `[a, Λ]` with `0 < a ≤ Λ`, the five library statements assume compactness along converging metrics from [the companion paper](https://doi.org/10.5281/zenodo.25530726), Lemma 2.1(C). For curves this includes the case of Lemma 2.2 in this paper with masses bounded away from zero. Both papers give the argument using totally geodesic slices. Lean takes that compactness result as a hypothesis.

The five library statements for the full range of dimensions use a fixed cohomology cocycle `lam` satisfying the width-generator condition. Among these five, only Theorem 1.4 and the abstract’s claim about widths also take the Weyl law for that same cocycle as a hypothesis. Identifying `lam` with the canonical ball-collapse cohomology class remains outside Lean.

Lean does not prove Lemma 2.2 in full. The formal proof of Theorem 1.1 does not need it. The expository remarks and literature comparisons in Sections 1 and 6 are outside Lean. See [the proof summary](lean/README.md), [the reading guide](lean/WHAT_TO_READ.md) and [the claim map](lean/CLAIM_MAP.tsv).

Theorem numbers as in version 2 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_almost_every_metric_distinct_minimal_submanifold_areas/

## Contents

- `paper/almost_every_metric_distinct_minimal_submanifold_areas_v2.pdf`: the paper (v2, 13 pages).
- `paper/almost_every_metric_distinct_minimal_submanifold_areas_v2.tex`: its LaTeX source.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_almost_every_metric_distinct_minimal_submanifold_areas/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_almost_every_metric_distinct_minimal_submanifold_areas/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-22 16:11:57 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981196** (`2026-12-22 17:27:13 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_almost_every_metric_distinct_minimal_submanifold_areas/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_almost_every_metric_distinct_minimal_submanifold_areas/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-26 19:10:50 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981724** (`2026-12-26 19:33:54 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
