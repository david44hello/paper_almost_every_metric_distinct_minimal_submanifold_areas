/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Geometry.CurvePieces
public import DistinctAreas.Paper.ClosedGeodesics

/-!
# The tangent lines of an immersed curve

The tangent lines of an immersed curve on the unit interval form a compact set of planes, the
varifold of the curve is concentrated on this set, and two curves with the same tangent line have
proportional velocities.
-/

@[expose] public section

open scoped Manifold ContDiff Topology
open MeasureTheory Set Filter

namespace DistinctAreas

variable {n : ℕ} {M : ClosedManifold n} {g : SymTensor n M} {γ δ : ℝ → M}

/-- The derivative of a curve is linear. -/
theorem mfderiv_curve_eq_smul (γ : ℝ → M) (t r : ℝ) : (mfderiv 𝓘(ℝ) (𝓡 n) γ t r : Eu n) =
    r • (mfderiv 𝓘(ℝ) (𝓡 n) γ t (1 : ℝ) : Eu n) :=
  (congrArg (mfderiv 𝓘(ℝ) (𝓡 n) γ t) (mul_one (M := ℝ) r)).symm.trans
    ((mfderiv 𝓘(ℝ) (𝓡 n) γ t).map_smul r (1 : ℝ))

set_option backward.isDefEq.respectTransparency false in
/-- The tangent line of a curve is the tangent plane of the map `y ↦ γ (y 0)`. -/
theorem tangentPlane_curve_line (hγ : ContMDiff 𝓘(ℝ) (𝓡 n) ∞ γ) (y : Eu 1) :
    tangentPlane (fun y : Eu 1 => γ (y 0)) y = curvePlane γ (y 0) := by
  have h0 : HasMFDerivAt (𝓡 1) 𝓘(ℝ) (fun y : Eu 1 => y 0) y
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt.hasMFDerivAt
  have h1 : HasMFDerivAt 𝓘(ℝ) (𝓡 n) γ (y 0) (mfderiv 𝓘(ℝ) (𝓡 n) γ (y 0)) :=
    ((hγ (y 0)).mdifferentiableAt (by simp)).hasMFDerivAt
  have h2 := (h1.comp y h0).mfderiv
  have h3 : ∀ v : Eu 1, (mfderiv (𝓡 1) (𝓡 n) (fun y : Eu 1 => γ (y 0)) y v : Eu n) =
      mfderiv 𝓘(ℝ) (𝓡 n) γ (y 0) (v 0) := fun v =>
    congrArg (fun A : Eu 1 →L[ℝ] Eu n => A v) h2
  refine congrArg (Plane.mk (γ (y 0))) (Submodule.ext fun x => ⟨?_, ?_⟩)
  · rintro ⟨v, rfl⟩
    exact ⟨(show Eu 1 from v) 0, (h3 v).symm⟩
  · rintro ⟨s, rfl⟩
    exact ⟨linePoint s, h3 (linePoint s)⟩

/-- **The tangent lines of an immersed curve** on the unit interval form a compact set. -/
theorem isCompact_tangentLines (hγ : ContMDiff 𝓘(ℝ) (𝓡 n) ∞ γ)
    (hi : ∀ t ∈ Icc (0 : ℝ) 1, mfderiv 𝓘(ℝ) (𝓡 n) γ t (1 : ℝ) ≠ 0) :
    IsCompact (curvePlane γ '' Icc (0 : ℝ) 1) := by
  have h1 : ContinuousOn (tangentPlane fun y : Eu 1 => γ (y 0)) {y | y 0 ∈ Icc (0 : ℝ) 1} :=
    continuousOn_tangentPlane (fun y _ => (contMDiff_curve_line hγ y).of_le (by simp))
      fun y hy => injective_mfderiv_curve_line hγ y (hi _ hy)
  have h2 : ContinuousOn (curvePlane γ) (Icc (0 : ℝ) 1) :=
    (h1.comp (f := linePoint) continuous_linePoint.continuousOn fun t ht => ht).congr
      fun t _ => (tangentPlane_curve_line hγ (linePoint t)).symm
  exact isCompact_Icc.image_of_continuousOn h2

/-- The varifold of a curve gives a set that contains all tangent lines of the curve the length of
the curve, and a set that contains no tangent line the mass zero. -/
theorem curveVarifold_real_tangentLines (hγ : ContMDiff 𝓘(ℝ) (𝓡 n) ∞ γ)
    (hi : ∀ t ∈ Icc (0 : ℝ) 1, mfderiv 𝓘(ℝ) (𝓡 n) γ t (1 : ℝ) ≠ 0) {B : Set (Plane n M)}
    (hB : MeasurableSet B) :
    ((∀ t ∈ Icc (0 : ℝ) 1, curvePlane γ t ∈ B) →
      (curveVarifold g γ).real B = curveLength g γ) ∧
    ((∀ t ∈ Icc (0 : ℝ) 1, curvePlane γ t ∉ B) → (curveVarifold g γ).real B = 0) := by
  constructor
  · intro h
    have h1 := (integral_curveVarifold (g := g) (F := B.indicator 1) (h := fun _ => 1) hγ hi
      continuousOn_const fun t ht => indicator_of_mem (h t ht) _).2
    rw [integral_indicator_one hB] at h1
    simpa only [mul_one, curveLength] using h1
  · intro h
    have h1 := (integral_curveVarifold (g := g) (F := B.indicator 1) (h := fun _ => 0) hγ hi
      continuousOn_const fun t ht => indicator_of_notMem (h t ht) _).2
    rw [integral_indicator_one hB] at h1
    simpa only [mul_zero, intervalIntegral.integral_zero] using h1

/-- The velocity of the image of a curve under an embedding in a Euclidean space. -/
theorem deriv_embedding_curve {N : ℕ} (e : EuclideanEmbedding n M N)
    (hγ : ContMDiff 𝓘(ℝ) (𝓡 n) ∞ γ) (t : ℝ) : deriv (fun t => e.1 (γ t)) t =
      mfderiv (𝓡 n) (𝓡 N) e.1 (γ t) (mfderiv 𝓘(ℝ) (𝓡 n) γ t (1 : ℝ)) := by
  have h1 := mfderiv_comp_apply t (e.2.1.mdifferentiableAt (by simp))
    (hγ.mdifferentiableAt (by simp)) (1 : ℝ)
  rw [mfderiv_eq_fderiv] at h1
  exact h1

/-- **Two curves with the same tangent line** have, in the Euclidean space, the same position and
proportional velocities. -/
theorem exists_smul_of_curvePlane_eq {N : ℕ} (e : EuclideanEmbedding n M N)
    (hγ : ContMDiff 𝓘(ℝ) (𝓡 n) ∞ γ) (hδ : ContMDiff 𝓘(ℝ) (𝓡 n) ∞ δ) {s t : ℝ}
    (h : curvePlane γ s = curvePlane δ t) : e.1 (γ s) = e.1 (δ t) ∧
      ∃ μ : ℝ, deriv (fun r => e.1 (δ r)) t = μ • deriv (fun r => e.1 (γ r)) s := by
  refine ⟨congrArg (fun P : Plane n M => e.1 P.pt) h, ?_⟩
  have h1 : deriv (fun r => e.1 (δ r)) t ∈ e.image (curvePlane δ t) := by
    rw [deriv_embedding_curve e hδ t]
    exact Submodule.mem_map_of_mem ⟨1, rfl⟩
  rw [← h] at h1
  obtain ⟨v, ⟨r, rfl⟩, hv⟩ := h1
  refine ⟨r, hv.symm.trans ?_⟩
  rw [deriv_embedding_curve e hγ s]
  exact (congrArg (mfderiv (𝓡 n) (𝓡 N) e.1 (γ s)) (mfderiv_curve_eq_smul γ s r)).trans
    ((mfderiv (𝓡 n) (𝓡 N) e.1 (γ s)).map_smul r _)

end DistinctAreas
