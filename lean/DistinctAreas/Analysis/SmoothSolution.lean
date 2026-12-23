/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import Mathlib

/-!
# Smooth extensions of solutions of smooth differential equations

A continuous solution of a smooth autonomous differential equation on the unit interval is the
restriction of a smooth curve on the real line.
-/

@[expose] public section

open scoped ContDiff Topology NNReal
open MeasureTheory Set Filter Metric

namespace DistinctAreas

/-- A smooth change of the time with values in a neighbourhood of the unit interval that is the
identity near the unit interval. -/
theorem exists_smooth_clamp {U : Set ℝ} (hU : IsOpen U) (h : Icc (0 : ℝ) 1 ⊆ U) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ t, θ t ∈ U) ∧ ∀ t ∈ Icc (0 : ℝ) 1, θ =ᶠ[𝓝 t] id := by
  obtain ⟨δ, hδ, hδU⟩ := isCompact_Icc.exists_thickening_subset_open hU h
  let β : ContDiffBump (1 / 2 : ℝ) :=
    ⟨1 / 2 + δ / 3, 1 / 2 + 2 * δ / 3, by positivity, by linarith⟩
  have h0 : ∀ t, |β t * (t - 1 / 2)| ≤ 1 / 2 + 2 * δ / 3 := by
    intro t
    rcases lt_or_ge (dist t (1 / 2)) β.rOut with h2 | h2
    · have h3 : |t - 1 / 2| < 1 / 2 + 2 * δ / 3 := h2
      rw [abs_mul, abs_of_nonneg β.nonneg]
      calc β t * |t - 1 / 2| ≤ 1 * |t - 1 / 2| := by gcongr; exact β.le_one
        _ ≤ _ := by rw [one_mul]; exact h3.le
    · rw [β.zero_of_le_dist h2, zero_mul, abs_zero]
      positivity
  refine ⟨fun t => 1 / 2 + β t * (t - 1 / 2), ?_, fun t => hδU (mem_thickening_iff.2 ?_),
    fun t ht => ?_⟩
  · exact contDiff_const.add (β.contDiff.mul (contDiff_id.sub contDiff_const))
  · have h1 := abs_le.1 (h0 t)
    beta_reduce
    generalize β t * (t - 1 / 2) = x at h1
    rcases lt_or_ge (1 / 2 + x) 0 with h2 | h2
    · refine ⟨0, by simp, ?_⟩
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [h1.1, h1.2]
    rcases lt_or_ge 1 (1 / 2 + x) with h3 | h3
    · refine ⟨1, by simp, ?_⟩
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [h1.1, h1.2]
    · exact ⟨1 / 2 + x, ⟨h2, h3⟩, by rwa [dist_self]⟩
  · have h1 : t ∈ ball (1 / 2 : ℝ) β.rIn := by
      change dist t (1 / 2) < 1 / 2 + δ / 3
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [ht.1, ht.2]
    filter_upwards [β.eventuallyEq_one_of_mem_ball h1] with s hs
    rw [hs, Pi.one_apply, id_eq]
    ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A solution of a smooth differential equation on an open set of times is smooth. -/
theorem contDiffOn_of_solution {F : E → E} (hF : ContDiff ℝ ∞ F) {X : ℝ → E} {s : Set ℝ}
    (hs : IsOpen s) (hX : ∀ t ∈ s, HasDerivAt X (F (X t)) t) : ContDiffOn ℝ ∞ X s := by
  rw [contDiffOn_infty]
  intro k
  induction k with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun t ht => (hX t ht).continuousAt.continuousWithinAt
  | succ k ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen hs]
    refine ⟨fun t ht => (hX t ht).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    exact ((hF.of_le (by exact_mod_cast le_top)).comp_contDiffOn ih).congr
      fun t ht => (hX t ht).deriv

variable [FiniteDimensional ℝ E]

/-- A smooth vector field with compact support has a solution on a time interval that contains the
unit interval in its interior. -/
theorem exists_solution_of_hasCompactSupport {F : E → E} (hF : ContDiff ℝ ∞ F)
    (hc : HasCompactSupport F) (x₀ : E) :
    ∃ X : ℝ → E, X 0 = x₀ ∧ ∀ t ∈ Ioo (-1 : ℝ) 2, HasDerivAt X (F (X t)) t := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hF (by simp)
  obtain ⟨L, hL⟩ := hc.exists_bound_of_continuous hF.continuous
  have hP : IsPicardLindelof (fun _ : ℝ => F) (tmin := -1) (tmax := 2) ⟨0, by norm_num⟩ x₀
      (L.toNNReal * 2) 0 L.toNNReal K :=
    { lipschitzOnWith := fun _ _ => hK.lipschitzOnWith
      continuousOn := fun _ _ => continuousOn_const
      norm_le := fun _ _ x _ => (hL x).trans (Real.le_coe_toNNReal L)
      mul_max_le := by norm_num }
  obtain ⟨X, h0, hX⟩ := hP.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨X, h0, fun t ht => (hX t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)⟩

/-- **Smooth extension.** A continuous solution of a smooth differential equation on the unit
interval is the restriction of a smooth curve that solves the equation near the unit interval. -/
theorem exists_smooth_ode_extension {F : E → E} (hF : ContDiff ℝ ∞ F) {x : ℝ → E}
    (hx : ContinuousOn x (Icc 0 1))
    (hint : ∀ t ∈ Icc (0 : ℝ) 1, x t = x 0 + ∫ s in (0 : ℝ)..t, F (x s)) :
    ∃ X : ℝ → E, ContDiff ℝ ∞ X ∧ (∀ t ∈ Icc (0 : ℝ) 1, X t = x t) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ᶠ s in 𝓝 t, HasDerivAt X (F (X s)) s := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  let x' : ℝ → E := fun t => x (projIcc 0 1 zero_le_one t)
  have hx' : Continuous x' := hx.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
    fun t => (projIcc (0 : ℝ) 1 zero_le_one t).2
  have hxx : ∀ t ∈ Icc (0 : ℝ) 1, x' t = x t := fun t ht => by
    simp only [x', projIcc_of_mem _ ht]
  let y : ℝ → E := fun t => x 0 + ∫ s in (0 : ℝ)..t, F (x' s)
  have hy : ∀ t, HasDerivAt y (F (x' t)) t := fun t =>
    ((hF.continuous.comp hx').integral_hasStrictDerivAt 0 t).hasDerivAt.const_add (x 0)
  have hyx : ∀ t ∈ Icc (0 : ℝ) 1, y t = x t := by
    intro t ht
    rw [hint t ht]
    refine congrArg (x 0 + ·) (intervalIntegral.integral_congr fun s hs => ?_)
    rw [uIcc_of_le ht.1] at hs
    exact congrArg F (hxx s ⟨hs.1, hs.2.trans ht.2⟩)
  obtain ⟨R, hR⟩ := (isCompact_Icc.image_of_continuousOn hx).isBounded.exists_norm_le
  let β : ContDiffBump (0 : E) := ⟨|R| + 1, |R| + 2, by positivity, by linarith⟩
  let F' : E → E := fun z => β z • F z
  have hF' : ContDiff ℝ ∞ F' := β.contDiff.smul hF
  have hcF' : HasCompactSupport F' := β.hasCompactSupport.smul_right
  have hFF : ∀ z ∈ ball (0 : E) (|R| + 1), F' z = F z := fun z hz => by
    simp only [F', β.one_of_mem_closedBall (ball_subset_closedBall hz), one_smul]
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, x t ∈ ball (0 : E) (|R| + 1) := fun t ht => by
    rw [mem_ball_zero_iff]
    exact lt_of_le_of_lt ((hR _ (mem_image_of_mem x ht)).trans (le_abs_self R)) (lt_add_one _)
  obtain ⟨X, hX0, hX⟩ := exists_solution_of_hasCompactSupport hF' hcF' (x 0)
  obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hcF' hF' (by simp)
  have hI : ∀ t ∈ Icc (0 : ℝ) 1, t ∈ Ioo (-1 : ℝ) 2 := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hEq : EqOn y X (Icc 0 1) := by
    refine ODE_solution_unique_of_mem_Icc_right (v := fun _ => F') (s := fun _ => univ) (K := K)
      (fun _ _ => hK.lipschitzOnWith) (fun t _ => (hy t).continuousAt.continuousWithinAt)
      (fun t ht => ?_) (fun _ _ => mem_univ _)
      (fun t ht => (hX t (hI t ht)).continuousAt.continuousWithinAt)
      (fun t ht => (hX t (hI t (Ico_subset_Icc_self ht))).hasDerivWithinAt)
      (fun _ _ => mem_univ _) ?_
    · have ht' := Ico_subset_Icc_self ht
      rw [hyx t ht', hFF _ (hmem t ht'), ← hxx t ht']
      exact (hy t).hasDerivWithinAt
    · rw [hX0, hyx 0 (by simp)]
  have hXx : ∀ t ∈ Icc (0 : ℝ) 1, X t = x t := fun t ht => (hEq ht).symm.trans (hyx t ht)
  obtain ⟨θ, hθ, hθU, hθ1⟩ := exists_smooth_clamp (U := Ioo (-1) 2) isOpen_Ioo hI
  refine ⟨X ∘ θ, (contDiffOn_of_solution hF' isOpen_Ioo hX).comp_contDiff hθ hθU,
    fun t ht => ?_, fun t ht => ?_⟩
  · have h1 : θ t = t := (hθ1 t ht).eq_of_nhds
    rw [Function.comp_apply, h1, hXx t ht]
  · have h3 : ∀ᶠ s in 𝓝 t, X s ∈ ball (0 : E) (|R| + 1) :=
      (hX t (hI t ht)).continuousAt.eventually_mem
        (isOpen_ball.mem_nhds (by rw [hXx t ht]; exact hmem t ht))
    filter_upwards [(hθ1 t ht).eventually_nhds, isOpen_Ioo.mem_nhds (hI t ht), h3] with s h1 h2 h3
    have h4 : X ∘ θ =ᶠ[𝓝 s] X := EventuallyEq.fun_comp h1 X
    have h5 := hX s h2
    rw [hFF _ h3] at h5
    rw [h4.eq_of_nhds]
    exact h5.congr_of_eventuallyEq h4

end DistinctAreas
