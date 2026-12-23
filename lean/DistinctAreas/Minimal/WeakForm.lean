/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Surface.VolChart
public import DistinctAreas.Surface.Divergence
public import DistinctAreas.Surface.GramLemmas

/-!
# Tools for the first variation of the area

Integration by parts for functions that are smooth on an open set, the derivative of a determinant
along a curve of matrices, the derivative of an integral over a compact set, and the fact that the
area of a set depends only on the map near this set.
-/

@[expose] public section

open scoped Manifold ContDiff Topology
open MeasureTheory Set Filter

namespace DistinctAreas

section Divergence

variable {m : ℕ}

/-- The product of a cut-off function and a function that is smooth near its support is smooth. -/
private theorem contDiff_cutoff_mul {V : Set (Eu m)} (hV : IsOpen V) {χ h : Eu m → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχV : tsupport χ ⊆ V) (hh : ContDiffOn ℝ ∞ h V) :
    ContDiff ℝ ∞ fun y => χ y * h y := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ V
  · exact hχ.contDiffAt.mul (hh.contDiffAt (hV.mem_nhds hy))
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 fun h => hy (hχV h)] with z hz
    rw [hz]
    exact zero_mul _

/-- **A weak divergence is the divergence.** If `∫ (∑ (∂_j χ) a_j + χ β) = 0` for all smooth
functions `χ` with compact support in `V`, then `∑ ∂_j a_j = β` in `V`. -/
theorem divergence_eq_of_weak {V : Set (Eu m)} (hV : IsOpen V) {a : Fin m → Eu m → ℝ}
    {β : Eu m → ℝ} (ha : ∀ j, ContDiffOn ℝ ∞ (a j) V) (hβ : ContDiffOn ℝ ∞ β V)
    (hw : ∀ χ : Eu m → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ V →
      ∫ y, (∑ j, fderiv ℝ χ y (stdE j) * a j y + χ y * β y) = 0) :
    ∀ y ∈ V, ∑ j, fderiv ℝ (a j) y (stdE j) = β y := by
  let d : Eu m → ℝ := fun y => β y - ∑ j, fderiv ℝ (a j) y (stdE j)
  have hd : ContDiffOn ℝ ∞ d V := hβ.sub (ContDiffOn.sum fun j _ =>
    ((ha j).fderiv_of_isOpen hV (by simp)).clm_apply contDiffOn_const)
  have h1 : ∀ χ : Eu m → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ V →
      ∫ y, χ y • d y = 0 := by
    intro χ hχ hχc hχV
    have h2 : ∀ j y, fderiv ℝ (fun y => χ y * a j y) y (stdE j) =
        χ y * fderiv ℝ (a j) y (stdE j) + fderiv ℝ χ y (stdE j) * a j y := by
      intro j y
      by_cases hy : y ∈ V
      · rw [fderiv_fun_mul (hχ.differentiable (by simp) y)
          (((ha j).contDiffAt (hV.mem_nhds hy)).differentiableAt (by simp))]
        simp only [add_apply, smul_apply, smul_eq_mul]
        ring
      · have h3 : χ =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.1 fun h => hy (hχV h)
        have h4 : (fun y => χ y * a j y) =ᶠ[𝓝 y] fun _ => 0 := by
          filter_upwards [h3] with z hz
          rw [hz]
          exact zero_mul _
        rw [h4.fderiv_eq, h3.fderiv_eq, h3.eq_of_nhds]
        simp
    have h5 : ∀ j, ContDiff ℝ ∞ fun y => χ y * a j y := fun j =>
      contDiff_cutoff_mul hV hχ hχV (ha j)
    have h6 : ∀ j, HasCompactSupport fun y => χ y * a j y := fun j => hχc.mul_right
    have h7 : Integrable fun y => χ y * d y :=
      (contDiff_cutoff_mul hV hχ hχV hd).continuous.integrable_of_hasCompactSupport hχc.mul_right
    have h8 : ∀ j ∈ Finset.univ, Integrable fun y => fderiv ℝ (fun y => χ y * a j y) y (stdE j) :=
      fun j _ => (((h5 j).continuous_fderiv (by simp)).clm_apply
        continuous_const).integrable_of_hasCompactSupport ((h6 j).fderiv_apply ℝ _)
    have h9 : ∫ y, (χ y * d y + ∑ j, fderiv ℝ (fun y => χ y * a j y) y (stdE j)) = 0 := by
      rw [← hw χ hχ hχc hχV]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only [h2, d, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    rw [integral_add h7 (integrable_finsetSum _ h8), integral_finsetSum _ h8,
      Finset.sum_eq_zero fun j _ => integral_fderiv_eq_zero (h5 j) (h6 j) _, add_zero] at h9
    exact h9
  have h2 := hV.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hd.continuousOn.locallyIntegrableOn hV.measurableSet) h1
  have h3 : d =ᵐ[volume.restrict V] fun _ => 0 := (ae_restrict_iff' hV.measurableSet).2 h2
  intro y hy
  have h4 := Measure.eqOn_open_of_ae_eq h3 hV hd.continuousOn continuousOn_const hy
  exact (sub_eq_zero.1 h4).symm

end Divergence

section Determinant

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The derivative of the determinant along a curve of matrices. -/
theorem hasDerivAt_det_curve {G : ℝ → Matrix ι ι ℝ} {K : Matrix ι ι ℝ} {t : ℝ}
    (hG : ∀ i j, HasDerivAt (fun s => G s i j) (K i j) t) (h0 : (G t).det ≠ 0) :
    HasDerivAt (fun s => (G s).det) ((G t).det * ((G t)⁻¹ * K).trace) t := by
  let D : (ι → ι → ℝ) → ℝ := fun A => (Matrix.of A).det
  have hD : Differentiable ℝ D := by
    simp only [D, Matrix.det_apply', Matrix.of_apply]
    fun_prop
  let G' : ℝ → ι → ι → ℝ := fun s i j => G s i j
  let K' : ι → ι → ℝ := fun i j => K i j
  have h1 : HasDerivAt G' K' t := hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => hG i j
  have h2 : HasDerivAt (fun s => D (G' s)) (fderiv ℝ D (G' t) K') t :=
    (hD (G' t)).hasFDerivAt.comp_hasDerivAt t h1
  have h3 : HasDerivAt (fun s : ℝ => G' t + s • K') K' 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const K').const_add (G' t)
  have h4 : HasDerivAt (fun s : ℝ => D (G' t + s • K')) (fderiv ℝ D (G' t) K') 0 := by
    have h5 : HasFDerivAt D (fderiv ℝ D (G' t)) (G' t + (0 : ℝ) • K') := by
      rw [zero_smul, add_zero]
      exact (hD (G' t)).hasFDerivAt
    exact h5.comp_hasDerivAt (0 : ℝ) h3
  rw [← (h4.unique (hasDerivAt_det_line h0 K) : _)]
  exact h2

end Determinant

section Integral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The derivative in the time of a function of the time and of a point. -/
theorem hasDerivAt_time_slice {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {P : ℝ × F → ℝ}
    {s : ℝ} {y : F} (hP : DifferentiableAt ℝ P (s, y)) :
    HasDerivAt (fun s => P (s, y)) (fderiv ℝ P (s, y) (1, 0)) s := by
  have h1 : HasDerivAt (fun s : ℝ => (s, y)) ((1 : ℝ), (0 : F)) s :=
    (hasDerivAt_id s).prodMk (hasDerivAt_const s y)
  exact hP.hasFDerivAt.comp_hasDerivAt s h1

/-- **The derivative of an integral over a compact set**, for a function that is smooth near this
set at the time zero. -/
theorem hasDerivAt_setIntegral_of_contDiffOn {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
    {P : ℝ × E → ℝ} {U : Set (ℝ × E)} (hU : IsOpen U) (hP : ContDiffOn ℝ ∞ P U) {K : Set E}
    (hK : IsCompact K) (hKU : ({0} : Set ℝ) ×ˢ K ⊆ U) :
    HasDerivAt (fun s => ∫ y in K, P (s, y) ∂μ) (∫ y in K, fderiv ℝ P (0, y) (1, 0) ∂μ) 0 := by
  obtain ⟨u, w, hu, -, h0u, hKw, huw⟩ := generalized_tube_lemma isCompact_singleton hK hU hKU
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hu 0 (h0u rfl)
  have hI : Metric.closedBall (0 : ℝ) (δ / 2) ⊆ u :=
    (Metric.closedBall_subset_ball (half_lt_self hδ)).trans hball
  have hsub : Metric.closedBall (0 : ℝ) (δ / 2) ×ˢ K ⊆ U := (prod_mono hI hKw).trans huw
  have hP' : ContinuousOn (fun x => fderiv ℝ P x (1, 0)) U :=
    (hP.continuousOn_fderiv_of_isOpen hU (by simp)).clm_apply continuousOn_const
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : ℝ) (δ / 2)).prod hK).exists_bound_of_continuousOn
    (hP'.mono hsub)
  have hint : ∀ {h : ℝ × E → ℝ}, ContinuousOn h U → ∀ s ∈ Metric.closedBall (0 : ℝ) (δ / 2),
      Integrable (fun y => h (s, y)) (μ.restrict K) := fun {h} hh s hs => by
    have h1 : ContinuousOn (fun y => h (s, y)) K :=
      hh.comp (by fun_prop) fun y hy => hsub ⟨hs, hy⟩
    exact h1.integrableOn_compact hK
  have h0 : (0 : ℝ) ∈ Metric.closedBall (0 : ℝ) (δ / 2) :=
    Metric.mem_closedBall_self (by positivity)
  have hnhds : Metric.closedBall (0 : ℝ) (δ / 2) ∈ 𝓝 (0 : ℝ) :=
    Metric.closedBall_mem_nhds 0 (half_pos hδ)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun s y => P (s, y))
    (F' := fun s y => fderiv ℝ P (s, y) (1, 0)) (bound := fun _ => C) hnhds ?_
    (hint hP.continuousOn 0 h0) (hint hP' 0 h0).1 ?_ ?_ ?_).2
  · filter_upwards [hnhds] with s hs using (hint hP.continuousOn s hs).1
  · exact (ae_restrict_mem hK.measurableSet).mono fun y hy s hs => hC (s, y) ⟨hs, hy⟩
  · exact integrableOn_const hK.measure_lt_top.ne
  · exact (ae_restrict_mem hK.measurableSet).mono fun y hy s hs => hasDerivAt_time_slice
      ((hP.contDiffAt (hU.mem_nhds (hsub ⟨hs, hy⟩))).differentiableAt (by simp))

end Integral

section Area

variable {m n : ℕ} {M : ClosedManifold n}

/-- The area density of a smooth map depends only on the map near the point. -/
theorem areaDensity_congr_germ (g : SymTensor n M) {F G : Eu m → M} {y : Eu m}
    (hF : ContMDiffAt (𝓡 m) (𝓡 n) ∞ F y) (h : F =ᶠ[𝓝 y] G) :
    areaDensity g F y = areaDensity g G y := by
  have hG : ContMDiffAt (𝓡 m) (𝓡 n) ∞ G y := hF.congr_of_eventuallyEq h.symm
  have h0 : F y = G y := h.eq_of_nhds
  have h1 : (chartAt (Eu n) (G y) ∘ F) =ᶠ[𝓝 y] (chartAt (Eu n) (G y) ∘ G) := h.fun_comp _
  rw [areaDensity_eq_coord g (G y) hF (by rw [h0]; exact mem_chart_source _ _),
    areaDensity_eq_coord g (G y) hG (mem_chart_source _ _), h1.fderiv_eq, h0]

/-- **The area of a set depends only on the map near this set.** -/
theorem areaMeasure_congr_of_eqOn (g : SymTensor n M) (S : ClosedManifold m) {f₁ f₂ : S → M}
    (h₁ : ContMDiff (𝓡 m) (𝓡 n) ∞ f₁) (h₂ : ContMDiff (𝓡 m) (𝓡 n) ∞ f₂) {U : Set S}
    (hU : IsOpen U) (h : EqOn f₁ f₂ U) {A : Set S} (hA : MeasurableSet A) (hAU : A ⊆ U) :
    areaMeasure g S f₁ A = areaMeasure g S f₂ A := by
  have h1 : (areaMeasure g S f₁).restrict U = (areaMeasure g S f₂).restrict U := by
    refine measure_ext_of_local S (fun p => (chartAt (Eu m) p).source)
      (fun p => (chartAt (Eu m) p).open_source.mem_nhds (mem_chart_source _ p))
      (fun p => (chartAt (Eu m) p).open_source.measurableSet) fun p B hB hBp => ?_
    have hBU : MeasurableSet (B ∩ U) := hB.inter hU.measurableSet
    have hs : B ∩ U ⊆ (chartAt (Eu m) p).source := inter_subset_left.trans hBp
    rw [Measure.restrict_apply hB, Measure.restrict_apply hB,
      isAreaMeasure_areaMeasure g S h₁ p _ hBU hs, isAreaMeasure_areaMeasure g S h₂ p _ hBU hs]
    refine setLIntegral_congr_fun (measurableSet_chart_image S p _ hBU hs) ?_
    rintro _ ⟨x, hx, rfl⟩
    have ht : chartAt (Eu m) p x ∈ (chartAt (Eu m) p).target :=
      (chartAt (Eu m) p).map_source (hs hx)
    have h2 := contMDiffAt_chart_symm S p ht
    have h3 : U ∈ 𝓝 ((chartAt (Eu m) p).symm (chartAt (Eu m) p x)) := by
      rw [(chartAt (Eu m) p).left_inv (hs hx)]
      exact hU.mem_nhds hx.2
    refine congrArg ENNReal.ofReal (areaDensity_congr_germ g (h₁.contMDiffAt.comp _ h2) ?_)
    filter_upwards [h2.continuousAt.preimage_mem_nhds h3] with z hz using h hz
  have h2 := congrArg (fun μ : Measure S => μ A) h1
  simp only [Measure.restrict_apply hA, inter_eq_left.2 hAU] at h2
  exact h2

end Area

end DistinctAreas
