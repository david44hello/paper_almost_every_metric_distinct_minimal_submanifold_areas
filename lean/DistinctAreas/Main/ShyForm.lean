/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Main.Families
public import DistinctAreas.Main.Borel

/-!
# The complement of the set `U` is shy

If every zero of the local models comes from an element of `S_m(g)`, then the set of metrics without
the property (1) is a Borel set. In a conformal class the exceptional set is the preimage of this
Borel set under a continuous map. So the exceptional sets of Theorem 1.1 are shy.
-/

@[expose] public section

open MeasureTheory Set

namespace DistinctAreas

/-- A Borel set that is contained in a shy set is shy. -/
theorem InShyBorel.isShy {E : Type} [AddCommGroup E] [TopologicalSpace E] {S : Set E}
    (h : InShyBorel S) (hS : MeasurableSet[borel E] S) : IsShy S := by
  obtain ⟨B, hSB, -, μ, h1, h2, h3⟩ := h
  refine ⟨hS, μ, h1, h2, fun g => ?_⟩
  exact @measure_mono_null E (@Measure E (borel E)) _ _ μ {x | x + g ∈ S} {x | x + g ∈ B}
    (fun x (hx : x + g ∈ S) => hSB hx) (h3 g)

/-- **Theorem 1.1 from sound local models.** The hypothesis says that for every closed manifold of
dimension `n` and `1 ≤ m ≤ n - 1` the elements of `S_m(g)` are realized by countably many sound
local models. -/
theorem theoremMain_of_sound_models
    (hmod : ∀ (n : ℕ) (M : ClosedManifold n) (m : ℕ), 1 ≤ m → m ≤ n - 1 → HasSoundModels M m) :
    TheoremMain := by
  intro n M hn hconn
  obtain ⟨h1, h2, h3⟩ := theoremMainWeak_of_models
    (fun n M m h h' => (hmod n M m h h').hasModels) n M hn hconn
  have hB := measurableSet_not_hasIndependentMasses hn (hmod n M)
  refine ⟨h1, h2.isShy hB, fun g₀ hg₀ => ⟨(h3 g₀ hg₀).1, (h3 g₀ hg₀).2.isShy ?_⟩⟩
  have h4 : {u : SmoothFun n M | ¬ HasIndependentMasses (conformal u g₀)} =
      (fun u : SmoothFun n M => conformal u g₀) ⁻¹'
        {g | g ∈ Met n M ∧ ¬ HasIndependentMasses g} := by
    ext u
    exact ⟨fun h => ⟨conformal_mem_Met u hg₀, h⟩, fun h => h.2⟩
  rw [h4]
  exact (continuous_conformal g₀).borel_measurable hB

end DistinctAreas
