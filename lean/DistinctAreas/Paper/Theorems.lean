/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Main.TheoremMain
public import DistinctAreas.Main.Geodesics
public import DistinctAreas.Main.NetSpace
public import DistinctAreas.Equidistribution.Main

/-!
# The theorems of the paper

Theorem 1.1, the main sentence of the abstract and Corollary 1.2 (a) to (e), under their numbers in
the paper. Theorems that are used from the literature are hypotheses, and every statement here names
the ones that it needs.
-/

@[expose] public section

open scoped Manifold ContDiff
open MeasureTheory Set

namespace DistinctAreas

/-- **Theorem 1.1.** Let `M` be a closed connected manifold of dimension `n ≥ 2`. The set of all
metrics with the property (1) is residual, and its complement in the set of metrics is shy. The
same holds in every conformal class: for every metric `g₀` the set of all smooth functions `u` for
which `e^{2u} g₀` has the property is residual, and its complement is shy. Three published theorems
are used: the solvability of the Laplace equation on closed manifolds, the interior Schauder
estimate, and the structure of stationary integral 1-varifolds. -/
theorem theorem_1_1 (hL : LaplaceSolvability) (hE : SchauderEstimate) (hN : StationaryNetworks) :
    TheoremMain :=
  theoremMain hL hE hN

/-- **The main sentence of the abstract.** For almost every metric on a closed connected manifold of
dimension `n ≥ 2`, and for a residual set of metrics, the areas of the connected closed embedded
minimal submanifolds, of all dimensions from `1` to `n - 1` together, are linearly independent over
the rational numbers. The same three published theorems are used. -/
theorem abstract_main_sentence (hL : LaplaceSolvability) (hE : SchauderEstimate)
    (hN : StationaryNetworks) : AbstractClaim :=
  abstractClaim hL hE hN

/-- **Corollary 1.2 (a).** Let the metric `g` have the property (1). Two different elements of
`S_1(g) ∪ ... ∪ S_{n-1}(g)` have different masses. -/
theorem corollary_1_2_a {n : ℕ} {M : ClosedManifold n} {g : SymTensor n M} (_hgM : g ∈ Met n M)
    (hg : HasIndependentMasses g) {V W : Measure (Plane n M)}
    (hV : ∃ m, 1 ≤ m ∧ m ≤ n - 1 ∧ V ∈ stationaryClass g m)
    (hW : ∃ m, 1 ≤ m ∧ m ≤ n - 1 ∧ W ∈ stationaryClass g m) (hne : V ≠ W) : V univ ≠ W univ :=
  fun h => hne (eq_of_mass_eq hg hV hW h)

/-- **Corollary 1.2 (b).** Let the metric `g` have the property (1). The areas of all connected
closed embedded minimal submanifolds, of all dimensions from `1` to `n - 1` together, are linearly
independent over the rational numbers. -/
theorem corollary_1_2_b {n : ℕ} {M : ClosedManifold n} {g : SymTensor n M} (hgM : g ∈ Met n M)
    (hg : HasIndependentMasses g) : HasIndependentAreas g :=
  hg.hasIndependentAreas hgM

/-- **Corollary 1.2 (c).** Let the metric `g` have the property (1), `n ≥ 2`. The lengths of
primitive closed geodesics, no two of which are the same up to the starting point and the
orientation, are linearly independent over the rational numbers. -/
theorem corollary_1_2_c {n : ℕ} {M : ClosedManifold n} {g : SymTensor n M} (hn : 2 ≤ n)
    (hgM : g ∈ Met n M) (hg : HasIndependentMasses g) {ι : Type} (γ : ι → ℝ → M)
    (hγ : ∀ a, IsPrimitiveGeodesic g (γ a))
    (hne : ∀ a b, a ≠ b → ¬ SameUpToOrientation (γ a) (γ b)) :
    LinearIndependent ℚ fun a => curveLength g (γ a) :=
  linearIndependent_lengths hn hgM hg γ hγ hne

/-- **Corollary 1.2 (d).** Let the metric `g` have the property (1), and let `f_τ`, `0 ≤ τ ≤ 1`,
be a smooth family of closed minimal immersions of a manifold of dimension `1 ≤ m ≤ n - 1`. Then the
varifold of `f_τ` does not depend on `τ`. -/
theorem corollary_1_2_d {n m : ℕ} {M : ClosedManifold n} {g : SymTensor n M} (hgM : g ∈ Met n M)
    (hg : HasIndependentMasses g) (h1 : 1 ≤ m) (hmn : m ≤ n - 1) {S : ClosedManifold m}
    {f : ℝ × S → M} (hf : ContMDiffOn (𝓘(ℝ).prod (𝓡 m)) (𝓡 n) ∞ f (Icc 0 1 ×ˢ univ))
    (hmin : ∀ τ ∈ Icc (0 : ℝ) 1, IsMinimalImmersion g S fun x => f (τ, x)) :
    ∀ τ ∈ Icc (0 : ℝ) 1, ∀ τ' ∈ Icc (0 : ℝ) 1,
      immersedVarifold g S (fun x => f (τ, x)) = immersedVarifold g S fun x => f (τ', x) :=
  immersedVarifold_family_const hgM hg h1 hmn hf hmin

/-- **Corollary 1.2 (e).** Let the metric `g` have the property (1), `n ≥ 2`. For every `I ≥ 0`
the geodesic nets of length at most `I`, together with `V = 0`, form a compact set that is
homeomorphic to a compact subset of `ℝ` of measure zero. For `I < 0` the set is empty. Two published
theorems are used: the compactness theorem of Allard and the structure of stationary integral
1-varifolds. -/
theorem corollary_1_2_e (hA : AllardCompactness) (hN : StationaryNetworks) {n : ℕ}
    {M : ClosedManifold n} {g : SymTensor n M} (hn : 2 ≤ n) (hgM : g ∈ Met n M)
    (hg : HasIndependentMasses g) (I : ℝ) :
    IsCompact (netsUpTo g I) ∧
      ∃ C : Set ℝ, IsCompact C ∧ volume C = 0 ∧ Nonempty (netsUpTo g I ≃ₜ C) :=
  netsUpTo_compact_null hA hN hn hgM hg I

/-- **Theorem 1.3 (a)** in codimension one. Let `M` be a closed connected manifold of dimension
`2 ≤ n ≤ 7`, let the metric `g` have the property (1), and let `p ≥ 1`. There is exactly one element
of `S_{n-1}(g)` with the mass `ω_p(g)`. Two published theorems are used: the widths are realized by
minimal hypersurfaces for `n ≥ 3`, and by closed geodesics for `n = 2`. -/
theorem theorem_1_3_a (hR : WidthsRealizedByHypersurfaces) (hG : WidthsRealizedByGeodesics)
    {n : ℕ} {M : ClosedManifold n} (h2 : 2 ≤ n) (h7 : n ≤ 7) (hM : ConnectedSpace M)
    {g : SymTensor n M} (hgM : g ∈ Met n M) (hg : HasIndependentMasses g) {p : ℕ} (hp : 1 ≤ p) :
    ∃! V : Measure (Plane n M), V ∈ stationaryClass g (n - 1) ∧ V univ = width g p :=
  widthsUniquelyRealized hR hG h2 h7 hM hgM hg p hp

/-- **Theorem 1.3 (b)** in codimension one. Let `M` be a closed connected manifold of dimension
`2 ≤ n ≤ 7`, let the metric `g` have the property (1), and let `p ≥ 1`. Let `γ` be a smooth path of
tensors with `γ 0 = g` and the time derivative `γ'`, and let `V` be the element of `S_{n-1}(g)` with
the mass `ω_p(g)`. Then `ω_p(γ t)` is differentiable at `t = 0` with the derivative `D_k(V)`, where
`k = γ' 0`. Six published theorems are used: the three of Theorem 1.1, the two of part (a), and the
compactness of minimal hypersurfaces with bounded area and index. -/
theorem theorem_1_3_b (hL : LaplaceSolvability) (hE : SchauderEstimate) (hN : StationaryNetworks)
    (hR : WidthsRealizedByHypersurfaces) (hG : WidthsRealizedByGeodesics)
    (hC : CompactnessBoundedIndex) {n : ℕ} {M : ClosedManifold n} (h2 : 2 ≤ n) (h7 : n ≤ 7)
    (hM : ConnectedSpace M) {g : SymTensor n M} (hgM : g ∈ Met n M) (hg : HasIndependentMasses g)
    {p : ℕ} (hp : 1 ≤ p) {γ γ' : ℝ → SymTensor n M} (hγ : HasPathDeriv γ γ') (h0 : γ 0 = g)
    {V : Measure (Plane n M)} (hV : V ∈ stationaryClass g (n - 1)) (hVm : V univ = width g p) :
    HasDerivAt (fun t => (width (γ t) p).toReal) (massDerivative g (γ' 0) V) 0 :=
  widthsDifferentiable hL hE hN hR hG hC h2 h7 hM hgM hg p hp γ γ' hγ h0 V hV hVm

/-- **Theorem 1.4** in codimension one. Let `M` be a closed connected manifold of dimension
`2 ≤ n ≤ 7`. There is a residual set of metrics with the property (1), whose complement in the set
of metrics is shy, such that for each of these metrics there are integers `p_i → ∞` for which the
varifolds that realize the widths `ω_{p_i}` are equidistributed on average. Seven published theorems
are used: the six of Theorem 1.3 (b) and the Weyl law for the widths. -/
theorem theorem_1_4 (hL : LaplaceSolvability) (hE : SchauderEstimate) (hN : StationaryNetworks)
    (hR : WidthsRealizedByHypersurfaces) (hG : WidthsRealizedByGeodesics)
    (hC : CompactnessBoundedIndex) (hW : WeylLaw) : TheoremEquidistribution :=
  theoremEquidistribution hL hE hN hR hG hC hW

end DistinctAreas
