/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import Mathlib

/-!
# The lemma of du Bois-Reymond

If a square integrable function `p` and an integrable function `q` on the unit interval satisfy
`∫ ⟪p, ζ⟫ + ⟪q, ∫_0^t ζ⟫ = 0` for all square integrable `ζ` with the integral zero, then `p` is a
constant plus the primitive of `q`.
-/

@[expose] public section

open scoped Topology ENNReal InnerProductSpace
open MeasureTheory Set Filter

namespace DistinctAreas

/-- Integration by parts for the primitives of two integrable functions. -/
theorem integral_mul_primitive {f g : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1)
    (hg : IntervalIntegrable g volume 0 1) :
    ∫ t in (0 : ℝ)..1, (f t * (∫ s in (0 : ℝ)..t, g s) + (∫ s in (0 : ℝ)..t, f s) * g t) =
      (∫ t in (0 : ℝ)..1, f t) * ∫ t in (0 : ℝ)..1, g t := by
  have h := (hf.absolutelyContinuousOnInterval_intervalIntegral (c := 0)
    (by simp)).integral_deriv_mul_eq_sub
      (hg.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp))
  simp only [intervalIntegral.integral_same, zero_mul, sub_zero] at h
  rw [← h]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hf.ae_hasDerivAt_integral, hg.ae_hasDerivAt_integral] with t h1 h2 ht
  have ht' : t ∈ uIcc (0 : ℝ) 1 := uIoc_subset_uIcc ht
  rw [(h1 ht' 0 (by simp)).deriv, (h2 ht' 0 (by simp)).deriv]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Integration by parts for the primitives of two integrable vector valued functions. -/
theorem integral_inner_primitive {f g : ℝ → V} (hf : IntervalIntegrable f volume 0 1)
    (hg : IntervalIntegrable g volume 0 1) :
    ∫ t in (0 : ℝ)..1, (⟪f t, ∫ s in (0 : ℝ)..t, g s⟫_ℝ + ⟪∫ s in (0 : ℝ)..t, f s, g t⟫_ℝ) =
      ⟪∫ t in (0 : ℝ)..1, f t, ∫ t in (0 : ℝ)..1, g t⟫_ℝ := by
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  let b := stdOrthonormalBasis ℝ V
  have hcoord : ∀ {h : ℝ → V}, IntervalIntegrable h volume 0 1 → ∀ i,
      IntervalIntegrable (fun t => ⟪b i, h t⟫_ℝ) volume 0 1 := fun hh i =>
    ⟨(innerSL ℝ (b i)).integrable_comp hh.1, (innerSL ℝ (b i)).integrable_comp hh.2⟩
  have hsub : ∀ {h : ℝ → V}, IntervalIntegrable h volume 0 1 → ∀ i, ∀ t ∈ uIcc (0 : ℝ) 1,
      ⟪b i, ∫ s in (0 : ℝ)..t, h s⟫_ℝ = ∫ s in (0 : ℝ)..t, ⟪b i, h s⟫_ℝ := fun hh i t ht =>
    ((innerSL ℝ (b i)).intervalIntegral_comp_comm
      (hh.mono_set (uIcc_subset_uIcc left_mem_uIcc ht))).symm
  have hsum : ∀ x y : V, ⟪x, y⟫_ℝ = ∑ i, ⟪b i, x⟫_ℝ * ⟪b i, y⟫_ℝ := fun x y => by
    rw [← b.sum_inner_mul_inner x y]
    exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm]
  have h1 : ∀ t ∈ uIcc (0 : ℝ) 1,
      ⟪f t, ∫ s in (0 : ℝ)..t, g s⟫_ℝ + ⟪∫ s in (0 : ℝ)..t, f s, g t⟫_ℝ =
        ∑ i, (⟪b i, f t⟫_ℝ * (∫ s in (0 : ℝ)..t, ⟪b i, g s⟫_ℝ) +
          (∫ s in (0 : ℝ)..t, ⟪b i, f s⟫_ℝ) * ⟪b i, g t⟫_ℝ) := by
    intro t ht
    rw [hsum, hsum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [hsub hf i t ht, hsub hg i t ht]
  have h2 : ∀ i, IntervalIntegrable (fun t => ⟪b i, f t⟫_ℝ * (∫ s in (0 : ℝ)..t, ⟪b i, g s⟫_ℝ) +
      (∫ s in (0 : ℝ)..t, ⟪b i, f s⟫_ℝ) * ⟪b i, g t⟫_ℝ) volume 0 1 := fun i =>
    ((hcoord hf i).mul_continuousOn
      (intervalIntegral.continuousOn_primitive_interval' (hcoord hg i) left_mem_uIcc)).add
    ((hcoord hg i).continuousOn_mul
      (intervalIntegral.continuousOn_primitive_interval' (hcoord hf i) left_mem_uIcc))
  rw [intervalIntegral.integral_congr h1, intervalIntegral.integral_finsetSum fun i _ => h2 i, hsum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_mul_primitive (hcoord hf i) (hcoord hg i), hsub hf i 1 (by simp),
    hsub hg i 1 (by simp)]

omit [FiniteDimensional ℝ V] in
/-- The scalar product of two square integrable functions is integrable. -/
theorem integrable_inner_of_memLp {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : X → V}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) : Integrable (fun x => ⟪f x, g x⟫_ℝ) μ :=
  (hf.norm.integrable_mul hg.norm).mono' (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable)
    (ae_of_all _ fun x => norm_inner_le_norm (𝕜 := ℝ) (f x) (g x))

/-- An integrable function on the unit interval as a set is interval integrable. -/
theorem intervalIntegrable_unit {W : Type*} [NormedAddCommGroup W] {f : ℝ → W}
    (hf : Integrable f (volume.restrict (Ioc (0 : ℝ) 1))) : IntervalIntegrable f volume 0 1 :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 hf

/-- **The lemma of du Bois-Reymond** on the unit interval. Let `p` be square integrable and `q`
integrable, and let `∫ ⟪p, ζ⟫ + ⟪q, ∫_0^t ζ⟫ = 0` for all square integrable `ζ` with the integral
zero. Then `p` is almost everywhere a constant plus the primitive of `q`. -/
theorem exists_eq_const_add_primitive {p q : ℝ → V}
    (hp : MemLp p 2 (volume.restrict (Ioc (0 : ℝ) 1))) (hq : IntervalIntegrable q volume 0 1)
    (h : ∀ ζ : ℝ → V, MemLp ζ 2 (volume.restrict (Ioc (0 : ℝ) 1)) → ∫ t in (0 : ℝ)..1, ζ t = 0 →
      ∫ t in (0 : ℝ)..1, (⟪p t, ζ t⟫_ℝ + ⟪q t, ∫ s in (0 : ℝ)..t, ζ s⟫_ℝ) = 0) :
    ∃ c, ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) 1)), p t = c + ∫ s in (0 : ℝ)..t, q s := by
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  have hprim : ∀ {f : ℝ → V}, IntervalIntegrable f volume 0 1 →
      ContinuousOn (fun t => ∫ s in (0 : ℝ)..t, f s) (Icc 0 1) := fun hf => by
    have h1 := intervalIntegral.continuousOn_primitive_interval' hf left_mem_uIcc
    rwa [uIcc_of_le zero_le_one] at h1
  let Q : ℝ → V := fun t => ∫ s in (0 : ℝ)..t, q s
  have hprimL : ∀ {f : ℝ → V}, IntervalIntegrable f volume 0 1 →
      MemLp (fun t => ∫ s in (0 : ℝ)..t, f s) 2 μ := fun hf => by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hprim hf)
    exact MemLp.of_bound (((hprim hf).mono Ioc_subset_Icc_self).aestronglyMeasurable
      measurableSet_Ioc) C ((ae_restrict_iff' measurableSet_Ioc).2
        (ae_of_all _ fun t ht => hC t (Ioc_subset_Icc_self ht)))
  have hQ : MemLp Q 2 μ := hprimL hq
  have hR : MemLp (fun t => p t - Q t) 2 μ := hp.sub hQ
  let c : V := ∫ t in (0 : ℝ)..1, (p t - Q t)
  let ζ : ℝ → V := fun t => p t - Q t - c
  have hζ : MemLp ζ 2 μ := hR.sub (memLp_const c)
  have hζi : IntervalIntegrable ζ volume 0 1 :=
    intervalIntegrable_unit (hζ.integrable (by norm_num))
  have hζ0 : ∫ t in (0 : ℝ)..1, ζ t = 0 := by
    rw [intervalIntegral.integral_sub (intervalIntegrable_unit (hR.integrable (by norm_num)))
      intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, one_smul, sub_self]
  have h1 := h ζ hζ hζ0
  have h2 := integral_inner_primitive hq hζi
  rw [hζ0, inner_zero_right] at h2
  have hpζ := intervalIntegrable_unit (integrable_inner_of_memLp hp hζ)
  have hQζ := intervalIntegrable_unit (integrable_inner_of_memLp hQ hζ)
  have hqZ : IntervalIntegrable (fun t => ⟪q t, ∫ s in (0 : ℝ)..t, ζ s⟫_ℝ) volume 0 1 := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hprim hζi)
    have h3 : Integrable q μ := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 hq
    refine intervalIntegrable_unit ((h3.norm.mul_const C).mono'
      (h3.aestronglyMeasurable.inner (hprimL hζi).aestronglyMeasurable) ?_)
    refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun t ht => ?_)
    refine (norm_inner_le_norm (𝕜 := ℝ) _ _).trans ?_
    gcongr
    exact hC t (Ioc_subset_Icc_self ht)
  rw [intervalIntegral.integral_add hpζ hqZ] at h1
  rw [intervalIntegral.integral_add hqZ hQζ] at h2
  have hcζ : ∫ t in (0 : ℝ)..1, ⟪c, ζ t⟫_ℝ = 0 := by
    have h3 := (innerSL ℝ c).intervalIntegral_comp_comm hζi
    simp only [innerSL_apply_apply, hζ0, inner_zero_right] at h3
    exact h3
  have hci : IntervalIntegrable (fun t => ⟪c, ζ t⟫_ℝ) volume 0 1 :=
    intervalIntegrable_unit (integrable_inner_of_memLp (memLp_const c) hζ)
  have h4 : ∫ t in (0 : ℝ)..1, ⟪ζ t, ζ t⟫_ℝ = 0 := by
    have h5 : ∀ t, ⟪ζ t, ζ t⟫_ℝ = ⟪p t, ζ t⟫_ℝ - ⟪Q t, ζ t⟫_ℝ - ⟪c, ζ t⟫_ℝ := fun t => by
      rw [← inner_sub_left, ← inner_sub_left]
    simp only [h5]
    rw [intervalIntegral.integral_sub (hpζ.sub hQζ) hci, intervalIntegral.integral_sub hpζ hQζ, hcζ]
    linarith
  rw [intervalIntegral.integral_of_le zero_le_one, integral_eq_zero_iff_of_nonneg
    (fun t => real_inner_self_nonneg) (integrable_inner_of_memLp hζ hζ)] at h4
  refine ⟨c, ?_⟩
  filter_upwards [h4] with t ht
  have h6 : ζ t = 0 := inner_self_eq_zero.1 ht
  have h7 : p t - Q t = c := sub_eq_zero.1 h6
  rw [← h7]
  exact (sub_add_cancel _ _).symm

end DistinctAreas
