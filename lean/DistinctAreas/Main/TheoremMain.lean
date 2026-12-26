/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Main.ShyForm
public import DistinctAreas.Main.Embedded
public import DistinctAreas.Network.Sound
public import DistinctAreas.Surface.Sound

/-!
# Theorem 1.1

On a closed connected manifold of dimension at least two, for a residual set of metrics, and for all
metrics outside a shy set, every relation with rational coefficients between the masses of minimal
objects is a relation between their varifolds.
The same holds in every conformal class. The proof uses three published theorems, which are
hypotheses here.
-/

@[expose] public section

namespace DistinctAreas

/-- **Theorem 1.1** of the paper, for closed connected manifolds of dimension at least two, from
three published theorems: the solvability of the Laplace equation on closed manifolds, the interior
Schauder estimate, and the structure of stationary integral 1-varifolds. -/
theorem theoremMain (hL : LaplaceSolvability) (hE : SchauderEstimate) (hN : StationaryNetworks) :
    TheoremMain := by
  refine theoremMain_of_sound_models fun n M m h1 _ => ?_
  rcases h1.eq_or_lt with rfl | h2
  · exact hasSoundModels_one hN
  · exact hasSoundModels_surface hL hE h2

/-- **The main sentence of the abstract,** from the same three published theorems: on a closed
connected manifold of dimension at least two, for almost every metric and for a residual set of
metrics, the areas of the connected closed embedded minimal submanifolds are linearly independent
over the rational numbers. -/
theorem abstractClaim (hL : LaplaceSolvability) (hE : SchauderEstimate) (hN : StationaryNetworks) :
    AbstractClaim :=
  abstractClaim_of_theoremMain (theoremMain hL hE hN)

end DistinctAreas
