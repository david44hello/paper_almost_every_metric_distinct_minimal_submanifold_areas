# Different Minimal Submanifolds Have Different Areas for Almost Every Metric

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v3` (2026-12-28)  
**Permanent record:** https://mathpreprints.org/KNLSX.MFQGT  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25713779  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25533820  
**Hexagon Math:** https://hexagonmath.org/2612.08778

## Abstract

Can two different closed minimal submanifolds of a Riemannian manifold have the same area? For almost every metric on a closed connected smooth manifold of dimension n ≥ 2 — in the sense of prevalence, and for a residual set of metrics, including within every conformal class — we prove that the answer is no, as varifolds. The areas of all connected closed embedded minimal submanifolds of dimensions 1 ≤ m ≤ n-1 together are linearly independent over ℚ, and distinct geodesic nets with integer multiplicities have different lengths. The proof of area separation uses finite-parameter charts and Sard's theorem without bumpy metrics. For mod 2 min-max p-widths (in the zero-cycle component) of curves in all dimensions and hypersurfaces in dimensions three to seven, almost every metric has strictly increasing widths, differentiable at the metric along smooth paths, each realized by a unique geodesic net or smooth closed minimal hypersurface (with integer multiplicities), with an averaged equidistributed sequence (repetitions allowed).

## Contents

- `paper/almost_every_metric_distinct_minimal_submanifold_areas_v3.pdf`: the paper (v3, 15 pages).
- `paper/almost_every_metric_distinct_minimal_submanifold_areas_v3.tex`: its LaTeX source.
- `paper/fig1_area_independence.pdf, paper/fig2_minmax_widths.pdf, paper/fig3_width_splitting.pdf`: the figures.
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
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_almost_every_metric_distinct_minimal_submanifold_areas/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_almost_every_metric_distinct_minimal_submanifold_areas/blob/main/timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-28 13:13:36 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982005** (`2026-12-28 13:25:17 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
