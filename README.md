# For Almost Every Metric, Different Minimal Submanifolds Have Different Areas

**Author:** Dave Goel (ORCID: https://orcid.org/0009-0008-7568-1943)
**Version:** v1 (12 pages)
**Zenodo DOI (latest version):** https://doi.org/10.5281/zenodo.25533820
**First version (v1):** https://doi.org/10.5281/zenodo.25533821 (December 22, 2026)
**MathPreprints:** https://mathpreprints.org/KNLSX.MFQGT
**Timestamp proofs:** [timestamps/](https://github.com/david44hello/paper_almost_every_metric_distinct_minimal_submanifold_areas/tree/main/timestamps)

## Abstract

Can two different minimal submanifolds of a Riemannian manifold have the same area? We prove that for almost every metric on a closed connected manifold the answer is no. More precisely, the areas of the connected closed embedded minimal submanifolds, of all positive dimensions and codimensions together, are linearly independent over the rational numbers. Also two different geodesic nets with integer multiplicities have different lengths. Here almost every is meant in the sense of prevalence, and the same is true for a residual set of metrics. The proof is short. It reduces the problem to finitely many parameters and applies Sard's theorem, and it does not use White's bumpy metrics theorem. For hypersurfaces and residual sets of metrics, results of this kind are due to Marques and Neves and to Mazurowski.

We apply the theorem to the min-max widths, a nonlinear analogue of the eigenvalues of the Laplacian. Uhlenbeck proved that for generic metrics all eigenvalues are simple. We prove a counterpart for the widths of curves in all dimensions, and of hypersurfaces in dimensions three to seven. For almost every metric the widths are pairwise different, and each of them is realized by exactly one geodesic net, respectively minimal hypersurface, with multiplicities. The widths are differentiable along each smooth path through such a metric, and a sequence of these unique minimal objects becomes equidistributed on average.

## Contents

- `paper/almost_every_metric_distinct_minimal_submanifold_areas_v1.pdf` — compiled preprint (12 pages)
- `paper/almost_every_metric_distinct_minimal_submanifold_areas_v1.tex` — standalone LaTeX source
- `lean/` — Lean 4 formalization
- `timestamps/` — RFC 3161 and OpenTimestamps cryptographic proofs

## Lean 4 Formalization

See [`lean/README.md`](lean/README.md) for the Lean 4 formalization, scope, and verification instructions. The numbering in the Lean documentation also matches version 1. References there to version 2 of the paper concern the draft.

## Rights

Dual-scope repository license (see [`LICENSE`](LICENSE) and [`LICENSE-APACHE`](LICENSE-APACHE)): manuscript files in `paper/` are Copyright (C) Dave Goel 2026–now, all rights reserved; Lean 4 formalization files in `lean/` and repository documentation are licensed under the Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-22 16:11:57 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981196** (`2026-12-22 17:27:13 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
