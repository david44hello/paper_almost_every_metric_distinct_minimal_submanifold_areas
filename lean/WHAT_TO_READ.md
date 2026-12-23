# What to read

This guide explains what the Lean files prove about *For almost every metric, different minimal submanifolds have different areas* and where to look.

## The short version

1. The formalized theorems of the paper are in `DistinctAreas/Paper/Theorems.lean`, under their numbers.
2. The definitions are in `DistinctAreas/Defs/All.lean`, `DistinctAreas/Paper/Statements.lean`, `DistinctAreas/Paper/ClosedGeodesics.lean` and `DistinctAreas/Paper/WidthStatements.lean`. The widths are in the last section of `Defs/All.lean`. The convergence of varifolds and the Morse index are in `DistinctAreas/Inputs/Widths.lean`. Among the statements only the published theorems use them.
3. The published theorems that are hypotheses are in the folder `DistinctAreas/Inputs/`.

To trust the result, read these files. Lean checks the rest.

**Range.** Theorem 1.1 and Corollary 1.2 are complete. Theorem 1.3 (a), (b) and Theorem 1.4 are proved for cycles of codimension one: hypersurfaces for $3 \le n \le 7$ and curves on surfaces. Theorem 1.3 (c) is not in Lean, and neither are the widths of curves in manifolds of dimension $n \ge 3$.

## The published theorems

| Name in Lean | What it says | Source | Used in |
| --- | --- | --- | --- |
| `LaplaceSolvability` | On a closed connected Riemannian manifold of dimension $m \ge 1$, for every smooth $f$ with mean value zero there is a smooth $u$ with $-\Delta u = f$, in the weak sense | T. Aubin, *Some Nonlinear Problems in Riemannian Geometry*, 1998, Theorem 4.7 | Theorems 1.1, 1.3 (b), 1.4, abstract |
| `SchauderEstimate` | The interior estimate in $C^{2,\beta}$ on two concentric balls of $\mathbb{R}^m$, for a scalar elliptic operator of second order with smooth coefficients and smooth functions | D. Gilbarg, N. Trudinger, *Elliptic Partial Differential Equations of Second Order*, Corollary 6.3; Aubin, Section 3.61 | Theorems 1.1, 1.3 (b), 1.4, abstract |
| `StationaryNetworks` | On a closed Riemannian manifold a stationary integral 1-varifold is a finite sum of geodesic segments with positive integer multiplicities | W. K. Allard, F. J. Almgren, Invent. Math. 34 (1976), 83–97, theorem in Section 3 | Theorems 1.1, 1.3 (b), 1.4, abstract, Corollary 1.2 (e) |
| `AllardCompactness` | For one metric on a closed manifold the stationary integral 1-varifolds of mass at most $I$ form a compact set for weak convergence | W. K. Allard, Ann. of Math. 95 (1972), Theorem 6.4 | Corollary 1.2 (e) |
| `WidthsRealizedByHypersurfaces` | For $3 \le n \le 7$ each width $\omega_p(g)$ is a sum of areas, with positive integer multiplicities, of disjoint connected closed embedded minimal hypersurfaces, and the sum of their indices is at most $p$ | K. Irie, F. C. Marques, A. Neves, Ann. of Math. 187 (2018), Proposition 2.2 | Theorems 1.3 (a), (b), 1.4 |
| `WidthsRealizedByGeodesics` | On a closed connected surface each width is a sum of lengths of primitive closed geodesics with positive integer multiplicities | O. Chodosh, C. Mantoulidis, Publ. Math. IHES 137 (2023), Theorem 1.2 | Theorems 1.3 (a), (b), 1.4 |
| `CompactnessBoundedIndex` | For $3 \le n \le 7$ and metrics $g_j \to g$, connected closed embedded minimal hypersurfaces of bounded area and index have a subsequence that converges to a minimal hypersurface of the same kind with a multiplicity | B. Sharp, J. Differential Geom. 106 (2017), Theorem A.6 in arXiv:1501.02703 | Theorems 1.3 (b), 1.4 |
| `WeylLaw` | There is a constant $a > 0$, which depends only on $n$, with $\omega_p(g)\,p^{-1/n} \to a \operatorname{vol}_g(M)^{(n-1)/n}$ | Y. Liokumovich, F. C. Marques, A. Neves, Ann. of Math. 187 (2018), Theorem 1.1 | Theorem 1.4 |

## The definitions

- **Closed manifolds.** `ClosedManifold m` is a nonempty compact Hausdorff smooth manifold of dimension $m$ without boundary. It need not be connected or orientable. Theorem 1.1 asks for connectedness of $M$ separately.
- **Metrics.** `SymTensor n M` is the space of smooth symmetric 2-tensors, and `Met n M` is the subset of the positive definite ones. The topology is the $C^\infty$ topology: uniform convergence of all derivatives of the coordinate expressions on compact subsets of all charts. `SmoothFun n M` is the space of smooth functions with the same kind of topology.
- **Shy.** `IsShy S` says that $S$ is a Borel set and that there is a compactly supported Borel probability measure $\mu$ with $\mu(S-g)=0$ for all $g$. `InShyBorel S` says that $S$ lies in such a set. This is what the paper means by "for almost every metric" about the exceptions. "Residual" is Mathlib's `residual`.
- **Planes and varifolds.** `Plane n M` is the space of all linear subspaces of tangent spaces, of all dimensions. A varifold is a measure on this space. `IsIntegralVarifold m g V` says that $V$ has finite mass and is a countable sum of varifolds of compact pieces of embedded $C^1$ submanifolds of dimension $m$. A piece that occurs $q$ times contributes $q$ to the multiplicity. `IsStationary g V` says that $V$ has finite mass and that the derivative of the mass is zero for every smooth family of maps of $M$ that starts at the identity.
- **Minimal immersions.** `IsMinimalImmersion g S f` says that $f : S \to M$ is a smooth immersion whose area is critical under all smooth variations. `immersedVarifold g S f` is the image of the area measure under $x \mapsto df(T_xS)$.
- **The sets $\mathcal S_m(g)$.** `stationaryClass g m`: for $m=1$ all nonzero stationary integral 1-varifolds, for $m \ge 2$ the varifolds of closed minimal immersions of dimension $m$.
- **The property (1).** `HasIndependentMasses g`. The conclusion says that the signed measure $\sum_a c_aV_a$ vanishes on every Borel set of planes.
- **Independent areas.** `HasIndependentAreas g` is about any family of connected closed manifolds of dimensions between $1$ and $n-1$ with injective minimal immersions whose images are pairwise different subsets of $M$. An injective immersion of a compact manifold is an embedding.
- **Paths of metrics.** `HasPathDeriv γ γ'` says that $\gamma$ is a path of symmetric 2-tensors, smooth in the time and the point together, with the time derivative $\gamma'$. `massDerivative g k V` is $D_k(V) = \frac12\int \operatorname{tr}_S k\, dV$.
- **Widths.** `width g p` is $\omega_p(g)$ in codimension one, as Irie, Marques and Neves define it. A cycle is the boundary of a Borel set $U$. Its mass is the Hausdorff measure of dimension $n-1$, for the distance of $g$, of the essential boundary of $U$. A family of cycles over a finite simplicial complex is continuous if over each simplex one can choose between $U_x$ and its complement such that the chosen sets are continuous in $L^1$. The class $\lambda$ of the family measures whether one choice is possible over the whole complex, and the family is a $p$-sweepout if the $p$-th cup power of $\lambda$ is not a coboundary. The width is the infimum over all $p$-sweepouts without concentration of mass of the supremum of the masses. This is the min-max number itself, not a function that is only assumed to have its properties.
- **Morse index.** `HasIndexAtLeast g S f k` says that there is a smooth family of maps with $k$ parameters that starts at $f$ and for which the second derivative of the area is negative in every direction.
- **Equidistributed on average.** `IsEquidistributed g P` is the limit in Theorem 1.4 for all continuous symmetric 2-tensors $k$. It also says that each of the widths is the mass of an element of $\mathcal S_{n-1}(g)$.
- **Closed geodesics.** `IsClosedGeodesic g γ`: a smooth curve of period 1 with constant positive speed whose energy is critical under all smooth variations of period 1. `IsPrimitiveGeodesic` adds that 1 is the smallest period. `SameUpToOrientation` allows another starting point and the opposite direction.

## The theorems

| Paper | Lean, in `Paper/Theorems.lean` | Main steps |
| --- | --- | --- |
| Theorem 1.1 | `theorem_1_1` | `Main/TheoremMain`, `Main/ShyForm`, `Main/Borel`, `Main/Assembly`, `Network/Sound`, `Surface/Sound` |
| Abstract | `abstract_main_sentence` | Theorem 1.1 and Corollary 1.2 (b) |
| Corollary 1.2 (a), (d) | `corollary_1_2_a`, `corollary_1_2_d` | `Main/Corollaries` |
| Corollary 1.2 (b) | `corollary_1_2_b` | `Main/Embedded`, the folder `Minimal`, `Analysis/UniqueContinuation` |
| Corollary 1.2 (c) | `corollary_1_2_c` | `Main/Geodesics`, `Network/GeodesicEquation`, `Geometry/TangentLines` |
| Corollary 1.2 (e) | `corollary_1_2_e` | `Main/NetSpace` |
| Theorem 1.3 (a) | `theorem_1_3_a` | `Width/Classes`, `Width/Sums`, Corollary 1.2 (a) |
| Theorem 1.3 (b) | `theorem_1_3_b` | `Width/Continuity`, `Width/Envelope`, `Width/Limits`, `Width/Derivative` |
| Theorem 1.4 | `theorem_1_4` | the folder `Equidistribution` |

## How the proof of Theorem 1.1 goes

1. **Local models.** Near a metric and a minimal object the minimal objects for all nearby metrics are the zeros of the gradient of one functional. For $m=1$ this is the energy of a net with fixed combinatorial type in a Hilbert space (folder `Network`). For $m \ge 2$ it is the area of normal graphs over an immersion plus a quadratic term in the other components, in a space of $C^{2,\beta}$ functions (folder `Surface`). The manifold is embedded in a Euclidean space, so that all fields are functions.
2. **Finitely many parameters.** The linearization is a Fredholm operator. Along a smooth path of metrics every zero gives a critical point of a smooth function $L(t,x)$ with $x$ in a finite-dimensional space (`Analysis/Reduction`), and the derivative of the area is $\partial_tL$. The Fredholm property also shows that zeros for a convergent sequence of metrics have a subsequence that converges to a zero (`Analysis/Proper`). This is a statement near one zero, and it is proved. The compactness theorems of Allard and Sharp are statements about whole classes of minimal objects, of bounded mass and for Sharp also of bounded index, and they are hypotheses. Countably many models are enough, because there are only countably many closed manifolds and the space of pairs has a countable base.
3. **Sard's theorem.** Suppose that a rational combination of masses is zero and that its derivative in a direction $k$ is not zero. On each line in the direction $k$ this happens only for a null set of times (`Analysis/Sard`). For fixed local models and coefficients, the metrics for which it happens, with a lower bound for the derivative, form a closed subset of the space of metrics.
4. **Residual and shy.** A closed set that meets every line of one direction in a null set has no interior. A random series in countably many dense directions gives one measure for all these sets (`Analysis/Probe`).
5. **From weights to varifolds.** If the derivative vanishes in all directions, the relation holds for the weights of the varifolds, and then for the varifolds (`Geometry/Weights`, Lemma 2.1 of the paper).
6. **Borel sets.** Every zero of these models comes from a minimal object or from $V=0$. So the exceptional set is exactly a countable union of such closed sets. For $m \ge 2$ this uses that the zeros are smooth. It is proved with the implicit function theorem for the translated equation (`Surface/SmoothCritical`).

## How the proof of Theorem 1.3 (a), (b) goes

1. **Two metrics.** If $g \le g' \le (1+\delta)^2 g$, then distances, areas and the condition on the concentration of mass compare directly (`Width/Comparison`). So the widths are continuous in the metric, and locally Lipschitz along smooth paths of metrics (`Width/Continuity`).
2. **A class that realizes the width.** The proof uses three properties of a class of minimal objects (`Width/Blocks`): the elements belong to $\mathcal S_{n-1}(g)$, the width is the mass of a finite sum of elements, and every sequence of elements of bounded mass for converging metrics has a subsequence that converges to a positive integer multiple of an element of the class. For $3 \le n \le 7$ the class consists of the connected closed embedded minimal hypersurfaces of index at most $p$. For $n = 2$ it consists of the closed geodesics, and their limits are proved from the geodesic equation (`Width/Classes`, `Width/GeodesicLimits`).
3. **Part (a).** The width is the mass of a finite sum, and a finite sum belongs to $\mathcal S_{n-1}(g)$ (`Width/Sums`). Corollary 1.2 (a) gives uniqueness.
4. **Part (b).** By Sard's theorem (Lemma 4.1) and the local models of Theorem 1.1, for almost every time the derivative of the width is the derivative of the mass of every such sum that realizes it (`Width/Envelope`). By step 2 and uniqueness these sums converge to the element of part (a) as $t \to 0$ (`Width/Limits`). A Lipschitz function is the integral of its derivative, so the width is differentiable at $t = 0$ (`Width/Derivative`).

## How the proof of Theorem 1.4 goes

1. **Defect sets.** Fix a dense sequence of tensors $k_i$. The trace defect of a varifold $V$ for $k$ is the average of $\operatorname{tr}_S k$ over $V$ minus $\frac{n-1}{n}$ times the average of $\operatorname{tr}_g k$ over $M$. A defect set consists of the metrics for which, from some index on, every width is realized by a sum in the class with a defect of at least $c > 0$ (`Equidistribution/Exceptional`).
2. **Closed.** The defect sets are closed in the set of metrics, by the limits in the class (`Equidistribution/Residual`).
3. **Null on lines.** Take a line in the direction $k$. Near each time at which the tensor on the line is a metric, the functions $p^{-1/n}\omega_p$ are Lipschitz with one constant for all large $p$. They converge to $a \operatorname{vol}^{(n-1)/n}$ by the Weyl law. So for almost every time their derivatives do not stay above the derivative of the limit by a fixed amount (`Equidistribution/Derivatives`, `Equidistribution/NullSets`).
4. **Residual and shy.** So the defect sets are of the same kind as the exceptional sets of Theorem 1.1, and the same argument applies to all of them together.
5. **One sequence.** For a metric outside of all these sets no linear combination of the defects stays above a positive number. A choice step by step gives $p_i \to \infty$ for which all weighted averages of the defects tend to zero (`Equidistribution/Sequence`). Smooth tensors are dense in the continuous ones (`Equidistribution/Density`).

## Where the Lean proof differs from the paper

- The compactness lemma of the paper (Lemma 2.2) is not used for Theorem 1.1. Closed sets come from step 2 of its proof.
- The paper uses unique continuation for Corollary 1.2 (b). Here it is proved with a Carleman estimate (`Analysis/CarlemanEstimate`).
- For Corollary 1.2 (c) the paper counts intersections of geodesics. Here the sets of tangent lines of different primitive closed geodesics are disjoint, because a geodesic is determined by one of its tangent lines.
- For Theorem 1.3 the paper asks that the hypersurfaces in one sum are disjoint and that the sum of their indices is at most $p$. The proof in Lean uses only that each of them has index at most $p$.
- For curves on surfaces the paper takes all elements of $\mathcal S_1(g)$ and the compactness of integral varifolds. In Lean the class consists of closed geodesics, by the theorem of Chodosh and Mantoulidis.
- The paper derives Theorem 1.4 from the proof in another paper of the author. The argument in Lean, the five steps for Theorem 1.4 above, does not use that paper.

## What is not covered

- Theorem 1.3 (c), that $\omega_p(g) < \omega_{p+1}(g)$. So the sentence of the abstract that the widths are pairwise different is not in Lean.
- Curves in manifolds of dimension $n \ge 3$ in Theorem 1.3 (a), (b) and Theorem 1.4.
- Lemma 2.2 of the paper on compactness. Its case of one metric and dimension 1 is the hypothesis `AllardCompactness` of Corollary 1.2 (e).
- The remarks in the last section and the comparison with earlier results.
- Unnumbered remarks in Sections 1 and 2.
