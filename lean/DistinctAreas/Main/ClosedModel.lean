/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Main.GradientModel

/-!
# Local models with fewer zeros

A closed set in the space of unknowns of a local model gives a local model with the zeros in this
set. For a family of functionals this gives models in which all zeros lie in a given closed set and
in a small ball, for metrics in a given neighbourhood.
-/

@[expose] public section

open scoped Manifold ContDiff Topology
open MeasureTheory Set Filter Metric

namespace DistinctAreas

variable {n : ℕ} {M : ClosedManifold n}

/-- The model with the zeros in a closed set `Z`. -/
def Model.restrictTo (A : Model M) (Z : Set A.U) (hZ : IsClosed Z) : Model M where
  U := A.U
  domain := A.domain
  domain_closed := A.domain_closed
  zeros := fun g => A.zeros g ∩ Z
  value := A.value
  deriv := A.deriv
  compact := by
    intro s g hs hsd hg u hu
    obtain ⟨φ, v, hφ, hv, hvz, hval, hder⟩ := A.compact s g hs hsd hg u fun j => (hu j).1
    exact ⟨φ, v, hφ, hv, ⟨hvz, hZ.mem_of_tendsto hv (Eventually.of_forall fun j => (hu _).2)⟩,
      hval, hder⟩
  chart := by
    intro γ γ' hγ t₀ ht₀ u hu
    obtain ⟨C, hC⟩ := A.chart γ γ' hγ t₀ ht₀ u hu.1
    exact ⟨C, hC.mono fun p hp hpd hpz => hp hpd hpz.1⟩

/-- **Local models with zeros in a closed set.** Near a point where the derivative of the gradient
is a Fredholm operator there is a local model for the zeros of the gradients in a closed set `Z`, in
a ball with a radius at most `r₀`, and for metrics in a neighbourhood `V`. -/
theorem GradientFamily.exists_model_on {U F : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace U] [CompleteSpace F]
    (𝓖 : GradientFamily M U F) {g₀ : SymTensor n M} {u₀ : U}
    (h : (fderiv ℝ (𝓖.grad g₀) u₀).IsFredholm) {Z : Set U} (hZ : IsClosed Z)
    {V : Set (SymTensor n M)} (hV : V ∈ 𝓝 g₀) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ B ∈ 𝓝 g₀, ∃ r > 0, ∃ 𝓜 : Model M,
      (∀ g ∈ B ∩ Met n M, ∀ u ∈ closedBall u₀ r, u ∈ Z → 𝓖.grad g u = 0 →
        𝓜.Realizes g (𝓖.energy g u) fun k => 𝓖.deriv g k u) ∧
      ∀ g ∈ 𝓜.domain, ∀ v ∈ 𝓜.zeros g, g ∈ V ∩ Met n M ∧ ∃ u ∈ closedBall u₀ r₀, u ∈ Z ∧
        𝓖.grad g u = 0 ∧ 𝓜.value g v = 𝓖.energy g u ∧ ∀ k, 𝓜.deriv g k v = 𝓖.deriv g k u := by
  have := firstCountable_tensors (M := M)
  have := regularSpace_tensors (M := M)
  obtain ⟨B₁, hB₁, r₁, hr₁, hfred⟩ := 𝓖.exists_fredholm_nhds h
  obtain ⟨B₂, hB₂, r₂, hr₂, -, hproper⟩ := exists_proper_neighbourhood one_pos univ_mem
    (𝓖.isRegularNear u₀) ((𝓖.contDiff_grad_const g₀).differentiable (by simp) u₀).hasFDerivAt h
  obtain ⟨B, hB, hBc, hBB⟩ := exists_mem_nhds_isClosed_subset (inter_mem hV (inter_mem hB₁ hB₂))
  let r := min r₀ (min r₁ r₂)
  have hr₀' : r ≤ r₀ := min_le_left _ _
  have hr₁' : r ≤ r₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hr₂' : r ≤ r₂ := (min_le_right _ _).trans (min_le_right _ _)
  let 𝓜 : Model M := 𝓖.model B hBc u₀ r
    (fun g hg u hu => hfred g (hBB hg).2.1 u (closedBall_subset_closedBall hr₁' hu))
    (fun g hg s hs hsg u hu hz => by
      obtain ⟨φ, v, hφ, hv, -, hvz⟩ := hproper g (hBB hg).2.2 s (fun j => (hBB (hs j)).2.2) hsg u
        (fun j => closedBall_subset_closedBall hr₂' (hu j)) hz
      exact ⟨φ, v, hφ, hv, isClosed_closedBall.mem_of_tendsto hv
        (Eventually.of_forall fun j => hu _), hvz⟩)
  refine ⟨B, hB, r, lt_min hr₀ (lt_min hr₁ hr₂), 𝓜.restrictTo Z hZ, fun g hg u hu huZ hz =>
    ⟨hg, u, ⟨⟨hu, hz⟩, huZ⟩, rfl, fun k => rfl⟩, fun g hg v hv => ⟨⟨(hBB hg.1).1, hg.2⟩, v,
      closedBall_subset_closedBall hr₀' hv.1.1, hv.2, hv.1.2, rfl, fun k => rfl⟩⟩

end DistinctAreas
