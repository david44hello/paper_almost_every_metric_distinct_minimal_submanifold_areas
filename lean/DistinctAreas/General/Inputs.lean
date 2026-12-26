/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import MinimalEquidistribution.Paper.Thm16Lock
public import DistinctAreas.Inputs.Widths

/-!
# Published constancy theorems for varifolds and mod-2 cycles

Two standard published geometric measure theory constancy theorems used in Section 4 of the paper:
1. **Constancy theorem for stationary integral varifolds** (W. K. Allard, *On the first variation
   of a varifold*, Ann. of Math. 95 (1972); L. Simon, *Lectures on Geometric Measure Theory*,
   Theorem 41.1): a stationary integral `m`-varifold supported in a connected closed embedded
   minimal `m`-submanifold is a nonnegative integer multiple of the varifold of that submanifold.
2. **Constancy theorem for mod-2 integral cycles** (C. De Lellis, J. Hirsch, A. Marchese,
   S. Stuvard, *Regularity of area minimizing currents mod p*, Lemma 6.4, citing T. De Pauw and
   R. Hardt, Theorem 7.6; H. Federer, *Geometric Measure Theory*, 4.2.26 and 4.1.31(2) for flat
   chains modulo 2; W. H. Fleming, *Flat chains over a finite coefficient group*, Trans. AMS 121
   (1966)): two mod-2 integral `m`-cycles whose supports inside an open set `W` lie in a connected
   smooth embedded `m`-submanifold `N` (relatively closed in `W`) and both have positive weight in
   `W` agree modulo 2 on `W`.

All other published inputs (min-max sweepout tools, Pitts tightening, Federer cycle compactness,
Allard compactness, Schoen–Simon compactness, Weyl law, Laplace/Schauder/Allard–Almgren) are
already defined in `DistinctAreas.Inputs.*` and `MinimalEquidistribution.Inputs.Published`.
-/

@[expose] public section

open scoped Manifold ContDiff Topology ENNReal
open MeasureTheory Set Filter

namespace DistinctAreas

open MinimalEquidistribution

/-- **Constancy theorem for stationary integral varifolds** (Allard 1972; Simon, *Lectures on GMT*,
Theorem 41.1, intrinsic Riemannian form): on a closed connected smooth `n`-manifold `(M, g)`
(`n ≥ 2`, `1 ≤ m ≤ n - 1`), any finite stationary integral `m`-varifold `V` whose weight support
is contained in a connected closed embedded minimal `m`-submanifold `f : S → M` (`IsEmbeddedMinimal`
enforces `ConnectedSpace S`, `IsMinimalImmersion g S f`, and `Function.Injective f`) equals
`q • immersedVarifold g S f` for some nonnegative integer `q : ℕ`. -/
def VarifoldConstancy : Prop :=
  ∀ (n m : ℕ) (M : ClosedManifold n), 2 ≤ n → 1 ≤ m → m ≤ n - 1 → ConnectedSpace M →
  ∀ (g : SymTensor n M), g ∈ Met n M →
  ∀ (S : ClosedManifold m) (f : S → M), IsEmbeddedMinimal g S f →
  ∀ (V : Measure (Plane n M)), IsMVarifold m V → IsIntegralVarifold m g V → IsStationary g V →
    varifoldSupport V ⊆ range f →
    ∃ q : ℕ, V = q • immersedVarifold g S f

/-- **Constancy theorem for mod-2 integral cycles** (De Lellis–Hirsch–Marchese–Stuvard,
*Regularity of area minimizing currents mod p*, Lemma 6.4, citing De Pauw–Hardt Theorem 7.6;
Federer, *Geometric Measure Theory*, 4.2.26 and 4.1.31(2); Fleming, Trans. AMS 121 (1966)): let
`W ⊆ M` be open and let `N ⊆ W` be a nonempty connected smooth embedded `m`-submanifold of `M`
that is relatively closed in `W` (`1 ≤ m ≤ n - 1`). If two mod-2 integral `m`-cycles `T₁, T₂`
have their supports in `W` contained in `N` and both have positive weight in `W`, then their
mod-2 difference has zero mass in `W`. -/
def Mod2CycleConstancy : Prop :=
  ∀ (n m : ℕ) (M : ClosedManifold n), 2 ≤ n → 1 ≤ m → m ≤ n - 1 → ConnectedSpace M →
  ∀ (g : SymTensor n M) (hg : g ∈ Met n M) (W N : Set M) (hW : IsOpen W),
    N ⊆ W → IsConnected N → (∃ C : Set M, IsClosed C ∧ N = C ∩ W) →
    (∀ x ∈ N, ∃ (U : Set M) (φ : Eu m → M),
      IsOpen U ∧ U ⊆ W ∧ x ∈ U ∧
      ContMDiff (𝓡 m) (𝓡 n) ∞ φ ∧ Topology.IsEmbedding φ ∧
      (∀ y, Function.Injective (mfderiv (𝓡 m) (𝓡 n) φ y)) ∧
      N ∩ U = range φ) →
    ∀ (T₁ T₂ : Mod2Cycle m M),
      T₁.1.support ∩ W ⊆ N → T₂.1.support ∩ W ⊆ N →
      0 < cycleWeight g hg T₁ W → 0 < cycleWeight g hg T₂ W →
      ((T₁.1 - T₂.1).restrict W hW.measurableSet).mass g hg = 0

end DistinctAreas
