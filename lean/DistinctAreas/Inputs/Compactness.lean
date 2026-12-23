/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Defs.All

/-!
# A published theorem that Corollary 1.2 (e) uses: compactness of stationary integral 1-varifolds

W. K. Allard, *On the first variation of a varifold*, Ann. of Math. 95 (1972), Theorem 6.4, for one
metric and dimension `1`. It is stated as a proposition about the real objects, and the theorem that
uses it has it as a hypothesis.
-/

@[expose] public section

open MeasureTheory Set

namespace DistinctAreas

/-- **Compactness of stationary integral 1-varifolds.** On a closed Riemannian manifold the
stationary integral 1-varifolds of mass at most `I` form a compact set for the weak convergence of
measures on the bundle of planes. -/
def AllardCompactness : Prop :=
  ∀ (n : ℕ) (M : ClosedManifold n) (g : SymTensor n M), g ∈ Met n M → ∀ I : ℝ,
    IsCompact {V : FiniteMeasure (Plane n M) | (V : Measure (Plane n M)).real univ ≤ I ∧
      IsIntegralVarifold 1 g (V : Measure (Plane n M)) ∧ IsStationary g (V : Measure (Plane n M))}

end DistinctAreas
