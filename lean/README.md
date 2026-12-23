# Lean 4 formalization: For almost every metric, different minimal submanifolds have different areas

This folder proves Theorem 1.1, the main sentence of the abstract on areas, Corollary 1.2 (a) to (e), and in codimension one Theorem 1.3 (a), (b) and Theorem 1.4 of the paper. The statements are about smooth Riemannian metrics on closed manifolds, integral varifolds, closed minimal immersions and min-max widths.

- **Published theorems are hypotheses.** Theorem 1.1 and the sentence of the abstract use three: `LaplaceSolvability`, `SchauderEstimate` and `StationaryNetworks`. Corollary 1.2 (e) uses `AllardCompactness` and `StationaryNetworks`. Corollary 1.2 (a) to (d) use none. Theorem 1.3 (a) uses `WidthsRealizedByHypersurfaces` and `WidthsRealizedByGeodesics`. Theorem 1.3 (b) uses these two, the three of Theorem 1.1 and `CompactnessBoundedIndex`. Theorem 1.4 uses these six and `WeylLaw`.
- **Proved here, although the paper only refers to it:** unique continuation for elliptic inequalities, the smoothness of the solutions, the Fredholm property of the linearized equations, the compactness of closed geodesics of bounded length for converging metrics, and that there are only countably many closed manifolds up to diffeomorphism. For submanifolds of dimension at least 2 the Fredholm property and the smoothness use `LaplaceSolvability` and `SchauderEstimate`.
- **Not covered:** Theorem 1.3 (c), and Theorems 1.3 and 1.4 for curves in manifolds of dimension at least 3. Lemma 2.2 on compactness and the remarks of the paper are not formalized either.

All proofs use only Lean's three standard axioms. The one file with open proofs is `RegistryChallenge.lean`. It states the ten compared theorems for an independent check with `lake comparator`. Start with [WHAT_TO_READ.md](WHAT_TO_READ.md). The scope of each statement is in `CLAIM_MAP.tsv` and [AUDIT_NOTES.md](AUDIT_NOTES.md).

## How to check it

Install Lean 4 with `elan` and run, in this folder:

```bash
./scripts/check.sh
```

The script scans the sources, builds the library and `RegistrySolution`, and compares the axiom reports of the declarations in `CLAIM_MAP.tsv` with `AUDIT.md`. It does not build `RegistryChallenge`. The comparator checks that file separately.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
