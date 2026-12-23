/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Geometry.PlaneIntegral
public import DistinctAreas.Main.Assembly

/-!
# The mass of the varifold of a curve and its derivatives

The derivative of the mass in the direction of a tensor, and the mass of the image under a smooth
map, as integrals over the unit interval.
-/

@[expose] public section

open scoped Manifold ContDiff Topology
open MeasureTheory Set Filter

namespace DistinctAreas

variable {n : ℕ} {M : ClosedManifold n}

/-- For a Riemannian metric `g (γ', γ') > 0` if the velocity is not zero. -/
private theorem curveForm_pos_of_velocity_ne_zero {g : SymTensor n M}
    (hg : g ∈ Met n M) {γ : ℝ → M} {t : ℝ}
    (ht : mfderiv 𝓘(ℝ) (𝓡 n) γ t (1 : ℝ) ≠ 0) :
    0 < curveForm g γ t := by
  exact hg (γ t) _ ht

/-- The tangent line of a curve is spanned by the velocity. -/
private theorem curvePlane_dir_eq_span (γ : ℝ → M) (t : ℝ) :
    (curvePlane γ t).dir =
      Submodule.span ℝ {mfderiv 𝓘(ℝ) (𝓡 n) γ t (1 : ℝ)} := by
  let L : ℝ →L[ℝ] TangentSpace (𝓡 n) (γ t) :=
    mfderiv 𝓘(ℝ) (𝓡 n) γ t
  change L.range = Submodule.span ℝ {L (1 : ℝ)}
  apply le_antisymm
  · rintro v ⟨r, rfl⟩
    have hL : L r = r • L (1 : ℝ) := by
      simpa only [smul_eq_mul, mul_one] using L.map_smul r (1 : ℝ)
    exact Submodule.mem_span_singleton.mpr ⟨r, hL.symm⟩
  · apply Submodule.span_le.mpr
    intro v hv
    have hv' : v = L (1 : ℝ) := by
      simpa only [Set.mem_singleton_iff] using hv
    subst v
    exact ⟨1, rfl⟩

/-- The tangent line has dimension one if the velocity is not zero. -/
private theorem curvePlane_dir_finrank {γ : ℝ → M} {t : ℝ}
    (ht : mfderiv 𝓘(ℝ) (𝓡 n) γ t (1 : ℝ) ≠ 0) :
    Module.finrank ℝ (curvePlane γ t).dir = 1 := by
  rw [curvePlane_dir_eq_span]
  exact finrank_span_singleton (K := ℝ) ht

/-- An index set with one element. -/
@[instance_reducible]
private def uniqueFinOfEqOne {d : ℕ} (hd : d = 1) : Unique (Fin d) where
  default := ⟨0, by omega⟩
  uniq i := by
    apply Fin.ext
    change i.val = 0
    have hi := i.isLt
    omega

/-- A basis vector of the tangent line is a nonzero multiple of the velocity. -/
private theorem curvePlane_basis_smul (γ : ℝ → M) (t : ℝ)
    (i : Fin (Module.finrank ℝ (curvePlane γ t).dir)) :
    ∃ c : ℝ, c ≠ 0 ∧
      (Module.finBasis ℝ (curvePlane γ t).dir i).val =
        c • mfderiv 𝓘(ℝ) (𝓡 n) γ t (1 : ℝ) := by
  let L : ℝ →L[ℝ] TangentSpace (𝓡 n) (γ t) :=
    mfderiv 𝓘(ℝ) (𝓡 n) γ t
  change Fin (Module.finrank ℝ L.range) at i
  change ∃ c : ℝ, c ≠ 0 ∧
    (Module.finBasis ℝ L.range i).val = c • L (1 : ℝ)
  have hb : (Module.finBasis ℝ L.range i).val ≠ 0 := by
    intro h
    apply (Module.finBasis ℝ L.range).ne_zero i
    exact Subtype.ext h
  obtain ⟨c, hc⟩ := (Module.finBasis ℝ L.range i).property
  have hL : L c = c • L (1 : ℝ) := by
    simpa only [smul_eq_mul, mul_one] using L.map_smul c (1 : ℝ)
  refine ⟨c, ?_, hc.symm.trans hL⟩
  intro hc0
  apply hb
  rw [← hc, hc0, map_zero]

/-- For `1 × 1` matrices the trace of `A⁻¹ B` is the quotient of the entries. -/
private theorem matrix_trace_inv_mul_unique {ι : Type*}
    [Unique ι] [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℝ) :
    (A⁻¹ * B).trace = B default default / A default default := by
  simp [Matrix.trace, Matrix.mul_apply, Matrix.inv_subsingleton,
    Ring.inverse_eq_inv, div_eq_mul_inv, mul_comm]

/-- A rule for square roots. -/
private theorem curveVarifold_sqrt_mul_div_two {x y : ℝ} (hx : 0 < x) :
    √x * (y / (2 * x)) = y / (2 * √x) := by
  have hs : √x ≠ 0 := (Real.sqrt_pos.2 hx).ne'
  have hsq : √x * √x = x := Real.mul_self_sqrt hx.le
  rw [← mul_div_assoc]
  apply (div_eq_div_iff
    (mul_ne_zero (by norm_num) hx.ne')
    (mul_ne_zero (by norm_num) hs)).2
  calc
    √x * y * (2 * √x) = (2 * y) * (√x * √x) := by ring
    _ = y * (2 * x) := by rw [hsq]; ring

/-- A rule for square roots. -/
private theorem curveVarifold_sqrt_mul_sqrt_div {x y : ℝ} (hx : 0 < x) :
    √x * √(y / x) = √y := by
  rw [← Real.sqrt_mul hx.le]
  congr 1
  field_simp [hx.ne']

/-- The derivative of the mass as an integral over the unit interval, from the formula for the trace
on the tangent lines. -/
private theorem massDerivative_curveVarifold_of_planeTrace
    {g : SymTensor n M} (hg : g ∈ Met n M) (k : SymTensor n M)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ) (𝓡 n) ∞ γ)
    (hi : ∀ t ∈ Icc (0 : ℝ) 1, mfderiv 𝓘(ℝ) (𝓡 n) γ t (1 : ℝ) ≠ 0)
    (htrace : ∀ t ∈ Icc (0 : ℝ) 1,
      planeTrace g k (curvePlane γ t) = curveForm k γ t / curveForm g γ t) :
    Integrable (fun P => planeTrace g k P / 2) (curveVarifold g γ) ∧
      massDerivative g k (curveVarifold g γ) =
        ∫ t in (0 : ℝ)..1, curveForm k γ t / (2 * √(curveForm g γ t)) := by
  have hpos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < curveForm g γ t := by
    intro t ht
    exact curveForm_pos_of_velocity_ne_zero hg (hi t ht)
  have hcg : Continuous (curveForm g γ) :=
    (contDiff_curveForm_one g hγ).continuous
  have hck : Continuous (curveForm k γ) :=
    (contDiff_curveForm_one k hγ).continuous
  have hh :
      ContinuousOn
        (fun t => curveForm k γ t / (2 * curveForm g γ t))
        (Icc (0 : ℝ) 1) := by
    apply hck.continuousOn.div (continuous_const.mul hcg).continuousOn
    intro t ht
    exact mul_ne_zero (by norm_num) (hpos t ht).ne'
  have hF : ∀ t ∈ Icc (0 : ℝ) 1,
      planeTrace g k (curvePlane γ t) / 2 =
        curveForm k γ t / (2 * curveForm g γ t) := by
    intro t ht
    rw [htrace t ht, div_div, mul_comm (curveForm g γ t) (2 : ℝ)]
  obtain ⟨hI, hEq⟩ :=
    integral_curveVarifold (g := g)
      (F := fun P => planeTrace g k P / 2) hγ hi hh hF
  refine ⟨hI, ?_⟩
  change (∫ P, planeTrace g k P / 2 ∂(curveVarifold g γ)) = _
  rw [hEq]
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ Icc (0 : ℝ) 1 := by
    simpa only [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using ht
  exact curveVarifold_sqrt_mul_div_two (hpos t ht')

/-- For a Riemannian metric `g` and a smooth curve with nonzero velocity on the unit interval the
trace of a tensor `k` is integrable for the varifold of the curve, and the derivative of the mass is
`∫ k (γ', γ') / (2 |γ'|)` over the unit interval. -/
theorem massDerivative_curveVarifold {g : SymTensor n M} (hg : g ∈ Met n M) (k : SymTensor n M)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ) (𝓡 n) ∞ γ)
    (hi : ∀ t ∈ Icc (0 : ℝ) 1, mfderiv 𝓘(ℝ) (𝓡 n) γ t (1 : ℝ) ≠ 0) :
    Integrable (fun P => planeTrace g k P / 2) (curveVarifold g γ) ∧
      massDerivative g k (curveVarifold g γ) =
        ∫ t in (0 : ℝ)..1, curveForm k γ t / (2 * √(curveForm g γ t)) := by
  apply massDerivative_curveVarifold_of_planeTrace hg k hγ hi
  intro t ht
  let : Unique (Fin (Module.finrank ℝ (curvePlane γ t).dir)) :=
    uniqueFinOfEqOne (curvePlane_dir_finrank (hi t ht))
  let b : TangentSpace (𝓡 n) (γ t) :=
    (Module.finBasis ℝ (curvePlane γ t).dir
      (default : Fin (Module.finrank ℝ (curvePlane γ t).dir))).val
  obtain ⟨c, hc, hb⟩ :=
    curvePlane_basis_smul γ t
      (default : Fin (Module.finrank ℝ (curvePlane γ t).dir))
  have hval (a : SymTensor n M) :
      a.1 (γ t) b b = c ^ 2 * curveForm a γ t := by
    dsimp only [b]
    rw [hb]
    simp only [curveForm, map_smul, smul_apply, smul_eq_mul]
    ring
  unfold planeTrace
  rw [matrix_trace_inv_mul_unique]
  change k.1 (γ t) b b / g.1 (γ t) b b =
    curveForm k γ t / curveForm g γ t
  rw [hval k, hval g]
  have hx : curveForm g γ t ≠ 0 :=
    (curveForm_pos_of_velocity_ne_zero hg (hi t ht)).ne'
  field_simp [hc, hx]

/-- The mass of the image as an integral over the unit interval, from the formula for the change of
the length of the tangent lines. -/
private theorem integral_planeJacobian_curveVarifold_of_pointwise
    {g : SymTensor n M} (hg : g ∈ Met n M) {γ : ℝ → M}
    (hγ : ContMDiff 𝓘(ℝ) (𝓡 n) ∞ γ)
    (hi : ∀ t ∈ Icc (0 : ℝ) 1, mfderiv 𝓘(ℝ) (𝓡 n) γ t (1 : ℝ) ≠ 0) {φ : M → M}
    (hφ : ContMDiff (𝓡 n) (𝓡 n) ∞ φ)
    (hjac : ∀ t ∈ Icc (0 : ℝ) 1,
      planeJacobian g φ (curvePlane γ t) =
        √(curveForm g (fun s => φ (γ s)) t / curveForm g γ t)) :
    Integrable (planeJacobian g φ) (curveVarifold g γ) ∧
      ∫ P, planeJacobian g φ P ∂(curveVarifold g γ) =
        ∫ t in (0 : ℝ)..1, √(curveForm g (fun s => φ (γ s)) t) := by
  have hpos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < curveForm g γ t := by
    intro t ht
    exact curveForm_pos_of_velocity_ne_zero hg (hi t ht)
  have hcomp : ContMDiff 𝓘(ℝ) (𝓡 n) ∞ (fun s => φ (γ s)) :=
    hφ.comp hγ
  have hh :
      ContinuousOn
        (fun t => √(curveForm g (fun s => φ (γ s)) t / curveForm g γ t))
        (Icc (0 : ℝ) 1) := by
    exact ((contDiff_curveForm_one g hcomp).continuous.continuousOn.div
      (contDiff_curveForm_one g hγ).continuous.continuousOn
      (fun t ht => (hpos t ht).ne')).sqrt
  obtain ⟨hI, hEq⟩ :=
    integral_curveVarifold (g := g) (F := planeJacobian g φ) hγ hi hh hjac
  refine ⟨hI, ?_⟩
  rw [hEq]
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ Icc (0 : ℝ) 1 := by
    simpa only [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using ht
  exact curveVarifold_sqrt_mul_sqrt_div (hpos t ht')

/-- The mass of the image of the varifold of a curve under a smooth map `φ` is the length of the
curve `φ ∘ γ`. The curve is smooth and has a nonzero velocity on the unit interval. -/
theorem integral_planeJacobian_curveVarifold {g : SymTensor n M} (hg : g ∈ Met n M) {γ : ℝ → M}
    (hγ : ContMDiff 𝓘(ℝ) (𝓡 n) ∞ γ)
    (hi : ∀ t ∈ Icc (0 : ℝ) 1, mfderiv 𝓘(ℝ) (𝓡 n) γ t (1 : ℝ) ≠ 0) {φ : M → M}
    (hφ : ContMDiff (𝓡 n) (𝓡 n) ∞ φ) :
    Integrable (planeJacobian g φ) (curveVarifold g γ) ∧
      ∫ P, planeJacobian g φ P ∂(curveVarifold g γ) =
        ∫ t in (0 : ℝ)..1, √(curveForm g (fun s => φ (γ s)) t) := by
  apply integral_planeJacobian_curveVarifold_of_pointwise hg hγ hi hφ
  intro t ht
  let : Unique (Fin (Module.finrank ℝ (curvePlane γ t).dir)) :=
    uniqueFinOfEqOne (curvePlane_dir_finrank (hi t ht))
  let b : TangentSpace (𝓡 n) (γ t) :=
    (Module.finBasis ℝ (curvePlane γ t).dir
      (default : Fin (Module.finrank ℝ (curvePlane γ t).dir))).val
  obtain ⟨c, hc, hb⟩ :=
    curvePlane_basis_smul γ t
      (default : Fin (Module.finrank ℝ (curvePlane γ t).dir))
  have hchain :
      mfderiv 𝓘(ℝ) (𝓡 n) (fun s => φ (γ s)) t (1 : ℝ) =
        mfderiv (𝓡 n) (𝓡 n) φ (γ t)
          (mfderiv 𝓘(ℝ) (𝓡 n) γ t (1 : ℝ)) := by
    exact mfderiv_comp_apply t
      (hφ.mdifferentiable (by simp) (γ t))
      (hγ.mdifferentiable (by simp) t) (1 : ℝ)
  have hden :
      g.1 (γ t) b b = c ^ 2 * curveForm g γ t := by
    dsimp only [b]
    rw [hb]
    simp only [curveForm, map_smul, smul_apply, smul_eq_mul]
    ring
  have hnum :
      g.1 (φ (γ t))
          (mfderiv (𝓡 n) (𝓡 n) φ (γ t) b)
          (mfderiv (𝓡 n) (𝓡 n) φ (γ t) b) =
        c ^ 2 * curveForm g (fun s => φ (γ s)) t := by
    dsimp only [b]
    rw [hb]
    simp only [curveForm, hchain, map_smul,
      smul_apply, smul_eq_mul]
    ring
  unfold planeJacobian
  simp only [Matrix.det_unique]
  change
    √(g.1 (φ (γ t))
        (mfderiv (𝓡 n) (𝓡 n) φ (γ t) b)
        (mfderiv (𝓡 n) (𝓡 n) φ (γ t) b) /
      g.1 (γ t) b b) =
      √(curveForm g (fun s => φ (γ s)) t / curveForm g γ t)
  rw [hnum, hden]
  congr 1
  have hx : curveForm g γ t ≠ 0 :=
    (curveForm_pos_of_velocity_ne_zero hg (hi t ht)).ne'
  field_simp [hc, hx]

end DistinctAreas
