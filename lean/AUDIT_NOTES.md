# Notes on scope

## Assumptions

No file declares an axiom. Eight published theorems occur as hypotheses, each only in the theorems that use it.

| Theorem of the paper | Hypotheses from the literature |
| --- | --- |
| Theorem 1.1, main sentence of the abstract | `LaplaceSolvability`, `SchauderEstimate`, `StationaryNetworks` |
| Corollary 1.2 (a), (b), (c), (d) | none |
| Corollary 1.2 (e) | `AllardCompactness`, `StationaryNetworks` |
| Theorem 1.3 (a), codimension one | `WidthsRealizedByHypersurfaces`, `WidthsRealizedByGeodesics` |
| Theorem 1.3 (b), codimension one | `LaplaceSolvability`, `SchauderEstimate`, `StationaryNetworks`, `WidthsRealizedByHypersurfaces`, `WidthsRealizedByGeodesics`, `CompactnessBoundedIndex` |
| Theorem 1.4, codimension one | the six of Theorem 1.3 (b) and `WeylLaw` |

Corollary 1.2 and Theorem 1.3 are about one metric with the property (1). That almost every metric has this property is Theorem 1.1.

The hypotheses are stated for the objects of the library and in at least the generality that is needed:

- **`LaplaceSolvability`** is the weak form with smooth test functions. It does not claim uniqueness or an estimate. The published theorem says more.
- **`SchauderEstimate`** is for smooth coefficients, no term of order zero, smooth functions and concentric balls. The constant depends on the operator, the exponent and the balls, not on the function. In dimensions 0 and 1 the statement is elementary.
- **`StationaryNetworks`** gives finitely many geodesic segments, because the manifold is compact and the multiplicities are integers. It does not claim that the segments are disjoint or that their number is bounded by the mass.
- **`AllardCompactness`** is the case of a fixed metric, dimension 1 and no first variation.
- **`WidthsRealizedByHypersurfaces`** names the components of the hypersurfaces in the source. Areas and indices add over components. There is at least one, because the widths are positive.
- **`WidthsRealizedByGeodesics`** says that the geodesics are primitive and different up to the starting point and the orientation. They may intersect themselves and each other.
- **`CompactnessBoundedIndex`** measures the area with the metric $g_j$. The source uses one fixed metric, which is the same up to a constant factor, because the metrics converge. The multiplicity is the constant number of leaves in the source.
- **`WeylLaw`** is for closed connected manifolds. The source also allows a boundary.

Two sources speak of cycles modulo 2 without a further condition (Chodosh and Mantoulidis; Liokumovich, Marques and Neves). Here these are boundaries, the path component of zero, as in the paper and in Irie, Marques and Neves. Both proofs are about boundaries: the first uses that the boundary map from sets to cycles is a double cover, and the second uses the homotopy groups of the space of cycles at zero, which see only the path component of zero. The hypotheses do not ask that $M$ is orientable, like the four theorems as they are printed.

## Conventions

- **Dimension.** Theorem 1.1 and the sentence of the abstract ask for $n \ge 2$ and a connected manifold $M$. The dimensions $m$ run from $1$ to $n-1$.
- **Codimension one.** Theorems 1.3 (a), (b) and 1.4 ask for $2 \le n \le 7$, a connected manifold $M$ and $p \ge 1$. For $p = 0$ the function `width` has the value $\infty$, because there is no sweepout.
- **Mass of a cycle.** The mass of $\partial U$ is the area of the points where $U$ has neither density 0 nor density 1. By theorems of De Giorgi and Federer this is the perimeter of $U$. This identity is not proved in Lean, it explains the definition.
- **Paths.** In Theorem 1.3 (b) the path is defined for all real times and consists of symmetric 2-tensors. Near $t = 0$ they are metrics, because the metrics form an open set. A path of metrics on an interval agrees with such a path near $t = 0$.
- **Critical points.** A minimal immersion is an immersion whose area has derivative zero for all smooth variations $F : \mathbb{R}\times S \to M$. A geodesic segment has constant positive speed, and its energy is critical for variations with fixed end points. These conditions are equivalent to the usual equations.
- **Infinite families.** Linear independence over $\mathbb{Q}$ is Mathlib's `LinearIndependent`, for families of any size.
- **Default values.** Lean gives a value to every expression, for example to the area measure of a map that has none. The library proves that the area measure of every smooth map exists, is unique and is finite. The tangent plane maps are measurable, and the elements of $\mathcal S_m(g)$ have finite mass. The integrand in `IsStationary` is bounded and continuous, because $M$ is compact. This last fact is not proved in Lean for general $V$. So no default value enters the theorems.
- **Weak convergence.** In Corollary 1.2 (e) the topology is Mathlib's topology on finite measures on the space of planes.

## What the property (1) excludes

It does not hold for every metric. On the round sphere two different great circles have the same length and different varifolds.
