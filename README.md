# For almost every metric, different minimal submanifolds have different areas

Lean 4 formalization of Theorem 1.1, Corollary 1.2, and in codimension one Theorem 1.3 (a), (b) and Theorem 1.4 of the paper with this title by Dave Goel ([doi:10.5281/zenodo.25533821](https://doi.org/10.5281/zenodo.25533821)).

Can two different closed minimal submanifolds of a Riemannian manifold have the same area? On a round sphere they can: all great circles have the same length. For almost every metric on a closed connected manifold of dimension $`n\ge2`$ this does not happen. The areas of the connected closed embedded minimal submanifolds, of all dimensions from $`1`$ to $`n-1`$ together, are linearly independent over the rational numbers.

The min-max widths of a Riemannian manifold are, by published theorems, sums of such areas or of lengths of closed geodesics, with multiplicities. So for almost every metric each width belongs to exactly one sum of minimal objects. This is formalized for cycles of codimension one in dimensions $`2\le n\le7`$: hypersurfaces for $`n\ge3`$ and curves on surfaces.

**What rests on what.**

| Statement | Published theorems that are hypotheses |
| --- | --- |
| Theorem 1.1 and the main sentence of the abstract | three: the Laplace equation on closed manifolds (Aubin, Theorem 4.7), the interior Schauder estimate (Gilbarg and Trudinger, Corollary 6.3), the structure of stationary integral 1-varifolds (Allard and Almgren 1976) |
| Corollary 1.2 (a), (b), (c), (d), for one metric with the property (1) | none |
| Corollary 1.2 (e), for one metric with the property (1) | two: Allard's compactness theorem (1972, Theorem 6.4) for one metric and dimension 1, and the structure theorem of Allard and Almgren |
| Theorem 1.3 (a) in codimension one | two: the widths are sums of areas of minimal hypersurfaces (Irie, Marques and Neves 2018, Proposition 2.2) and, on surfaces, of lengths of closed geodesics (Chodosh and Mantoulidis 2023, Theorem 1.2) |
| Theorem 1.3 (b) in codimension one | six: the three of Theorem 1.1, the two of part (a), and the compactness of minimal hypersurfaces with bounded area and index (Sharp 2017, Theorem A.6) |
| Theorem 1.4 in codimension one | seven: the six of Theorem 1.3 (b) and the Weyl law for the widths (Liokumovich, Marques and Neves 2018, Theorem 1.1) |

Each of these theorems is a hypothesis of the Lean theorem that uses it, and it is stated about the same objects. No file declares an axiom.

**Not covered:** Theorem 1.3 (c), that consecutive widths are different, and the widths of curves in manifolds of dimension $`n\ge3`$ in Theorems 1.3 and 1.4. Lemma 2.2 on compactness and the remarks of the paper are not formalized either.

## What is compared

`lean/RegistryChallenge.lean` has the definitions and ten theorems. It imports Mathlib only. The library in `lean/DistinctAreas/` proves the theorems, and `lean/RegistrySolution.lean` collects them.

Let $`M`$ be a closed manifold of dimension $`n`$. A metric $`g`$ has **the property (1)** if every linear relation with rational coefficients between the masses of elements of $`\mathcal S_1(g)\cup\dots\cup\mathcal S_{n-1}(g)`$ is a relation between the varifolds. Here $`\mathcal S_1(g)`$ is the set of all nonzero stationary integral 1-varifolds, and for $`m\ge2`$ the set $`\mathcal S_m(g)`$ consists of the varifolds of closed minimal immersions of dimension $`m`$.

1. **Theorem 1.1.** Let $`M`$ be connected and $`n\ge2`$. The set of all metrics with the property (1) is residual in the space of metrics, and its complement is shy. For every metric $`g_0`$ the same holds for the functions $`u\in C^\infty(M)`$ for which $`e^{2u}g_0`$ has the property.
2. **The main sentence of the abstract.** Let $`M`$ be connected and $`n\ge2`$. The metrics for which the areas of the connected closed embedded minimal submanifolds, of all dimensions from $`1`$ to $`n-1`$ together, are linearly independent over $`\mathbb Q`$ form a residual set, and all other metrics lie in a shy Borel set.
3. **Corollary 1.2 (a).** If $`g`$ has the property (1), then two different elements of $`\mathcal S_1(g)\cup\dots\cup\mathcal S_{n-1}(g)`$ have different masses.
4. **Corollary 1.2 (b).** If $`g`$ has the property (1), then the areas of the connected closed embedded minimal submanifolds, of all dimensions from $`1`$ to $`n-1`$ together, are linearly independent over $`\mathbb Q`$.
5. **Corollary 1.2 (c).** If $`g`$ has the property (1) and $`n\ge2`$, then the lengths of the primitive closed geodesics, up to the starting point and the orientation, are linearly independent over $`\mathbb Q`$.
6. **Corollary 1.2 (d).** If $`g`$ has the property (1), then the varifold does not change along a smooth family of closed minimal immersions of a manifold of dimension $`1\le m\le n-1`$.
7. **Corollary 1.2 (e).** If $`g`$ has the property (1) and $`n\ge2`$, then for every $`I\ge0`$ the geodesic nets of length at most $`I`$ (the elements of $`\mathcal S_1(g)`$ of mass at most $`I`$), together with $`V=0`$, form a compact set that is homeomorphic to a compact subset of $`\mathbb R`$ of measure zero.

For the last three theorems let $`M`$ be connected and $`2\le n\le7`$, and let $`\omega_p(g)`$, $`p\ge1`$, be the $`p`$-width of $`(M,g)`$ for cycles of dimension $`n-1`$ modulo 2 that are boundaries. For a varifold $`V`$ and a symmetric 2-tensor $`k`$ put $`D_k(V)=\frac12\int\mathrm{tr}_Sk\,dV(x,S)`$.

8. **Theorem 1.3 (a) in codimension one.** If $`g`$ has the property (1), then exactly one element of $`\mathcal S_{n-1}(g)`$ has the mass $`\omega_p(g)`$.
9. **Theorem 1.3 (b) in codimension one.** Let $`g`$ have the property (1), let $`V`$ be the element in part (a), and let $`g_t`$ be a smooth path with $`g_0=g`$. Then $`\omega_p(g_t)`$ is differentiable at $`t=0`$ with the derivative $`D_k(V)`$, where $`k=\partial_tg_t|_{t=0}`$.
10. **Theorem 1.4 in codimension one.** There is a residual set of metrics with the property (1), whose complement in the set of all metrics is shy, such that for each of these metrics $`g`$ there are integers $`p_i\to\infty`$ for which the elements $`V_i`$ of $`\mathcal S_{n-1}(g)`$ with the masses $`\omega_{p_i}(g)`$ are equidistributed on average: for all continuous symmetric 2-tensors $`k`$ the quotient of $`\sum_{i<q}\int\mathrm{tr}_Sk\,dV_i`$ and $`\sum_{i<q}\omega_{p_i}(g)`$ tends to $`\frac{n-1}{n}`$ times the average of $`\mathrm{tr}_gk`$ over $`M`$ as $`q\to\infty`$.

"Shy" means: a Borel set $`S`$ for which there is a compactly supported Borel probability measure $`\mu`$ with $`\mu(S-g)=0`$ for all $`g`$. "Residual" means: the set contains a countable intersection of dense open sets. The space of metrics and the space of functions have the $`C^\infty`$ topology.

The guide in the folder [`lean`](lean/README.md) explains the definitions and how the proof goes.

## Check it

```bash
cd lean
./scripts/check.sh
```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `LICENSE`.
