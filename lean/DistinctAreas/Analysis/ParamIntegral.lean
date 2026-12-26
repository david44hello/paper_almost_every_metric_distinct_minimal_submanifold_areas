/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import Mathlib

/-!
# Integrals that depend smoothly on a parameter, and a bounded change of the time

The integral over the unit interval of a smooth function of the time and the variable is
differentiable in the time. We also construct a smooth bounded change of the time with the
derivative `1` at the time `0`, smooth vector fields with given values at finitely many points, and
the graph that is formed by finitely many pairs of points.
-/

@[expose] public section

open scoped ContDiff Topology
open MeasureTheory Set Filter Metric

namespace DistinctAreas

/-- The integral over the unit interval of a smooth function of the parameter and the variable is
differentiable in the parameter. -/
theorem exists_hasDerivAt_integral {H : ℝ × ℝ → ℝ} (hH : ContDiff ℝ ∞ H) (s₀ : ℝ) :
    ∃ D, HasDerivAt (fun s => ∫ t in (0 : ℝ)..1, H (s, t)) D s₀ := by
  let H' : ℝ × ℝ → ℝ := fun x => fderiv ℝ H x (1, 0)
  have hH' : Continuous H' := (hH.continuous_fderiv (by simp)).clm_apply continuous_const
  have hd : ∀ s t, HasDerivAt (fun s => H (s, t)) (H' (s, t)) s := fun s t => by
    have h : HasFDerivAt (fun s : ℝ => H (s, t))
        (fderiv ℝ H (s, t) ∘L ContinuousLinearMap.inl ℝ ℝ ℝ) s :=
      (hH.differentiable (by simp) (s, t)).hasFDerivAt.comp s (hasFDerivAt_prodMk_left s t)
    exact h.hasDerivAt
  have hcomp : IsCompact (Icc (s₀ - 1) (s₀ + 1) ×ˢ Icc (0 : ℝ) 1) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hH'.continuousOn
  have hslice : ∀ {h : ℝ × ℝ → ℝ}, Continuous h → ∀ s, Continuous fun t => h (s, t) :=
    fun hh s => hh.comp (by fun_prop)
  refine ⟨_, (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s t => H (s, t)) (F' := fun s t => H' (s, t)) (bound := fun _ => C)
    (Icc_mem_nhds (by linarith) (by linarith) : Icc (s₀ - 1) (s₀ + 1) ∈ 𝓝 s₀)
    (Eventually.of_forall fun s => (hslice hH.continuous s).aestronglyMeasurable)
    ((hslice hH.continuous s₀).intervalIntegrable _ _)
    (hslice hH' s₀).aestronglyMeasurable
    (Eventually.of_forall fun t ht s hs => ?_) intervalIntegrable_const
    (Eventually.of_forall fun t _ s _ => hd s t)).2⟩
  rw [uIoc_of_le zero_le_one] at ht
  exact hC (s, t) ⟨hs, ht.1.le, ht.2⟩

/-- A smooth function of two variables is differentiable in the second one. -/
theorem hasDerivAt_snd {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : ℝ × ℝ → W}
    (hf : ContDiff ℝ ∞ f) (s t : ℝ) :
    HasDerivAt (fun t => f (s, t)) (fderiv ℝ f (s, t) (0, 1)) t := by
  have h : HasFDerivAt (fun t : ℝ => f (s, t))
      (fderiv ℝ f (s, t) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ) t :=
    (hf.differentiable (by simp) (s, t)).hasFDerivAt.comp t (hasFDerivAt_prodMk_right s t)
  exact h.hasDerivAt

/-- The energy density `|∂_t f (s, t)|²` of a smooth family of curves in a space with a scalar
product is smooth. -/
theorem contDiff_norm_deriv_sq {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {f : ℝ × ℝ → W} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ fun x : ℝ × ℝ => ‖deriv (fun t => f (x.1, t)) x.2‖ ^ 2 := by
  have h1 : (fun x : ℝ × ℝ => ‖deriv (fun t => f (x.1, t)) x.2‖ ^ 2) =
      fun x => ‖fderiv ℝ f x (0, 1)‖ ^ 2 := by
    funext x
    rw [(hasDerivAt_snd hf x.1 x.2).deriv]
  rw [h1]
  exact ((hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).norm_sq ℝ

/-- The energy of a smooth family of curves that starts with the curve zero has the derivative
zero. -/
theorem hasDerivAt_integral_norm_sq {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {f : ℝ × ℝ → W} (hf : ContDiff ℝ ∞ f) (h0 : ∀ t, f (0, t) = 0) :
    HasDerivAt (fun s => ∫ t in (0 : ℝ)..1, ‖deriv (fun t => f (s, t)) t‖ ^ 2) 0 0 := by
  obtain ⟨D, hD⟩ := exists_hasDerivAt_integral (contDiff_norm_deriv_sq hf) 0
  have h1 : D = 0 := by
    refine IsLocalMin.hasDerivAt_eq_zero (Eventually.of_forall fun s => ?_) hD
    have h2 : ∫ t in (0 : ℝ)..1, ‖deriv (fun t => f (0, t)) t‖ ^ 2 = 0 := by simp [h0]
    refine h2.le.trans ?_
    exact intervalIntegral.integral_nonneg zero_le_one fun t _ => by positivity
  rwa [h1] at hD

/-- The derivative of the integral of a sum. -/
theorem hasDerivAt_integral_add {H₁ H₂ : ℝ × ℝ → ℝ} (h1 : Continuous H₁) (h2 : Continuous H₂)
    {D : ℝ} (hD₁ : HasDerivAt (fun s => ∫ t in (0 : ℝ)..1, H₁ (s, t)) D 0)
    (hD₂ : HasDerivAt (fun s => ∫ t in (0 : ℝ)..1, H₂ (s, t)) 0 0) :
    HasDerivAt (fun s => ∫ t in (0 : ℝ)..1, (H₁ (s, t) + H₂ (s, t))) D 0 := by
  have h3 := hD₁.add hD₂
  rw [add_zero] at h3
  refine h3.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  exact intervalIntegral.integral_add
    ((h1.comp (by fun_prop : Continuous fun t : ℝ => (s, t))).intervalIntegrable _ _)
    ((h2.comp (by fun_prop : Continuous fun t : ℝ => (s, t))).intervalIntegrable _ _)

/-- There is a smooth bounded change of the time with the derivative `1` at the time `0`, such that
the product with every vector of norm at most `C` is shorter than `δ`. -/
theorem exists_bounded_time {δ C : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C) (W : Type*) [NormedAddCommGroup W]
    [NormedSpace ℝ W] : ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ θ 0 = 0 ∧ HasDerivAt θ 1 0 ∧
      ∀ (s : ℝ) (v : W), ‖v‖ ≤ C → ‖θ s • v‖ < δ := by
  let κ : ℝ := δ / (C + 1)
  have hκ : 0 < κ := by positivity
  refine ⟨fun s => κ * Real.sin (s / κ), by fun_prop, by simp, ?_, fun s v hv => ?_⟩
  · have h1 : HasDerivAt (fun s : ℝ => s / κ) (1 / κ) 0 := (hasDerivAt_id 0).div_const κ
    have h2 := (h1.sin).const_mul κ
    have h3 : κ * (Real.cos (0 / κ) * (1 / κ)) = 1 := by
      rw [zero_div, Real.cos_zero]; field_simp
    rwa [h3] at h2
  · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hκ]
    calc κ * |Real.sin (s / κ)| * ‖v‖ ≤ κ * 1 * C := by
          gcongr; exact Real.abs_sin_le_one _
      _ < κ * (C + 1) := by rw [mul_one]; gcongr; linarith
      _ = δ := by simp only [κ]; field_simp

/-- A smooth vector field with compact support and given values at finitely many points. -/
theorem exists_smooth_interpolation {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {k : ℕ} {p : Fin k → V} (hp : Function.Injective p) (y : Fin k → V) :
    ∃ X : V → V, ContDiff ℝ ∞ X ∧ HasCompactSupport X ∧ ∀ j, X (p j) = y j := by
  classical
  have h1 : ∀ j, ∃ f : V → ℝ, HasCompactSupport f ∧ ContDiff ℝ ∞ f ∧ f (p j) = 1 ∧
      ∀ i, i ≠ j → f (p i) = 0 := by
    intro j
    let S : Set V := (p '' {i | i ≠ j})ᶜ
    have hS : S ∈ 𝓝 (p j) := by
      refine ((toFinite (p '' {i | i ≠ j})).isClosed.isOpen_compl).mem_nhds ?_
      rintro ⟨i, hi, hij⟩
      exact hi (hp hij)
    obtain ⟨f, hf1, hf2, hf3, -, hf5⟩ := exists_contDiff_tsupport_subset (n := ⊤) hS
    refine ⟨f, hf2, hf3, hf5, fun i hi => ?_⟩
    by_contra hne
    exact hf1 (subset_tsupport f hne) ⟨i, hi, rfl⟩
  choose f hf1 hf2 hf3 hf4 using h1
  refine ⟨fun x => ∑ j, f j x • y j, ContDiff.sum fun j _ => (hf2 j).smul contDiff_const, ?_,
    fun j => ?_⟩
  · have h2 : IsCompact (⋃ j, tsupport (f j)) := isCompact_iUnion fun j => hf1 j
    refine HasCompactSupport.intro h2 fun x hx => Finset.sum_eq_zero fun j _ => ?_
    have h3 : x ∉ tsupport (f j) := fun h => hx (mem_iUnion.2 ⟨j, h⟩)
    rw [image_eq_zero_of_notMem_tsupport h3, zero_smul]
  · beta_reduce
    rw [Finset.sum_eq_single j (fun i _ hi => by rw [hf4 i j hi.symm, zero_smul])
      (fun h => absurd (Finset.mem_univ j) h), hf3, one_smul]

/-- Finitely many pairs of points have finitely many different points: they are the edges of a
graph. -/
theorem exists_graph {M : Type*} {r : ℕ} (a b : Fin r → M) :
    ∃ (k : ℕ) (pt : Fin k → M) (src tgt : Fin r → Fin k), Function.Injective pt ∧
      (∀ e, pt (src e) = a e) ∧ ∀ e, pt (tgt e) = b e := by
  classical
  let P : Set M := range a ∪ range b
  have hP : P.Finite := (finite_range a).union (finite_range b)
  have : Finite P := hP
  obtain ⟨k, ⟨φ⟩⟩ := Finite.exists_equiv_fin P
  refine ⟨k, fun j => (φ.symm j).1, fun e => φ ⟨a e, Or.inl (mem_range_self e)⟩,
    fun e => φ ⟨b e, Or.inr (mem_range_self e)⟩, fun i j hij => ?_, fun e => ?_, fun e => ?_⟩
  · exact φ.symm.injective (Subtype.ext hij)
  · simp
  · simp

end DistinctAreas
