/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Analysis.ParamIntegral
public import DistinctAreas.Network.Regularity

/-!
# The first variation of the energy of a curve

The derivative of the energy of a family of curves in a Euclidean space depends only on the first
curve and on the variation field along it.
-/

@[expose] public section

open scoped ContDiff Topology
open MeasureTheory Set Filter

namespace DistinctAreas

/-- A smooth function of two variables is differentiable in the first one. -/
theorem hasDerivAt_fst {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : ℝ × ℝ → W}
    (hf : ContDiff ℝ ∞ f) (s t : ℝ) :
    HasDerivAt (fun s => f (s, t)) (fderiv ℝ f (s, t) (1, 0)) s := by
  have h : HasFDerivAt (fun s : ℝ => f (s, t))
      (fderiv ℝ f (s, t) ∘L ContinuousLinearMap.inl ℝ ℝ ℝ) s :=
    (hf.differentiable (by simp) (s, t)).hasFDerivAt.comp s (hasFDerivAt_prodMk_left s t)
  exact h.hasDerivAt

/-- The derivative of the integral over the unit interval of a smooth function of the parameter and
the variable is the integral of the derivative. -/
theorem hasDerivAt_integral_param {H : ℝ × ℝ → ℝ} (hH : ContDiff ℝ ∞ H) (s₀ : ℝ) :
    HasDerivAt (fun s => ∫ t in (0 : ℝ)..1, H (s, t))
      (∫ t in (0 : ℝ)..1, fderiv ℝ H (s₀, t) (1, 0)) s₀ := by
  let H' : ℝ × ℝ → ℝ := fun x => fderiv ℝ H x (1, 0)
  have hH' : Continuous H' := (hH.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc (s₀ - 1) (s₀ + 1) ×ˢ Icc (0 : ℝ) 1)).exists_bound_of_continuousOn
      hH'.continuousOn
  have hslice : ∀ {h : ℝ × ℝ → ℝ}, Continuous h → ∀ s, Continuous fun t => h (s, t) :=
    fun hh s => hh.comp (by fun_prop)
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s t => H (s, t)) (F' := fun s t => H' (s, t)) (bound := fun _ => C)
    (Icc_mem_nhds (by linarith) (by linarith) : Icc (s₀ - 1) (s₀ + 1) ∈ 𝓝 s₀)
    (Eventually.of_forall fun s => (hslice hH.continuous s).aestronglyMeasurable)
    ((hslice hH.continuous s₀).intervalIntegrable _ _)
    (hslice hH' s₀).aestronglyMeasurable
    (Eventually.of_forall fun t ht s hs => ?_) intervalIntegrable_const
    (Eventually.of_forall fun t _ s _ => hasDerivAt_fst hH s t)).2
  rw [uIoc_of_le zero_le_one] at ht
  exact hC (s, t) ⟨hs, ht.1.le, ht.2⟩

/-- The mixed derivative of a family of curves is the derivative of the variation field. -/
theorem hasDerivAt_velocity {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : ℝ × ℝ → W}
    (hf : ContDiff ℝ ∞ f) (s t : ℝ) : HasDerivAt (fun s => fderiv ℝ f (s, t) (0, 1))
      (deriv (fun r => deriv (fun s => f (s, r)) s) t) s := by
  have h1 : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  have h2 : HasDerivAt (fun s => fderiv ℝ f (s, t) (0, 1))
      (fderiv ℝ (fderiv ℝ f) (s, t) (1, 0) (0, 1)) s := by
    simpa using (hasDerivAt_fst h1 s t).clm_apply (hasDerivAt_const s ((0 : ℝ), (1 : ℝ)))
  have h3 : HasDerivAt (fun r => fderiv ℝ f (s, r) (1, 0))
      (fderiv ℝ (fderiv ℝ f) (s, t) (0, 1) (1, 0)) t := by
    simpa using (hasDerivAt_snd h1 s t).clm_apply (hasDerivAt_const t ((1 : ℝ), (0 : ℝ)))
  have h4 : (fun r => deriv (fun s => f (s, r)) s) = fun r => fderiv ℝ f (s, r) (1, 0) :=
    funext fun r => (hasDerivAt_fst hf s r).deriv
  have h5 : IsSymmSndFDerivAt ℝ f (s, t) :=
    hf.contDiffAt.isSymmSndFDerivAt (by simp)
  rw [h4, h3.deriv, h5 (0, 1) (1, 0)]
  exact h2

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
/-- **The first variation of the energy** depends only on the first curve and on the variation
field. -/
theorem hasDerivAt_energy_congr {K : V → BForm V} (hK : ContDiff ℝ ∞ K) {E₁ E₂ : ℝ × ℝ → V}
    (h₁ : ContDiff ℝ ∞ E₁) (h₂ : ContDiff ℝ ∞ E₂) (h0 : ∀ t, E₁ (0, t) = E₂ (0, t))
    (h' : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᶠ r in 𝓝 t,
      deriv (fun s => E₁ (s, r)) 0 = deriv (fun s => E₂ (s, r)) 0) {D : ℝ}
    (hD : HasDerivAt (fun s => ∫ t in (0 : ℝ)..1, BForm.bil (K (E₁ (s, t)))
      (deriv (fun t => E₁ (s, t)) t) (deriv (fun t => E₁ (s, t)) t)) D 0) :
    HasDerivAt (fun s => ∫ t in (0 : ℝ)..1, BForm.bil (K (E₂ (s, t)))
      (deriv (fun t => E₂ (s, t)) t) (deriv (fun t => E₂ (s, t)) t)) D 0 := by
  let H : (ℝ × ℝ → V) → ℝ × ℝ → ℝ := fun E x =>
    BForm.bil (K (E x)) (fderiv ℝ E x (0, 1)) (fderiv ℝ E x (0, 1))
  have hH : ∀ {E : ℝ × ℝ → V}, ContDiff ℝ ∞ E → ContDiff ℝ ∞ (H E) := fun {E} hE => by
    have h3 : ContDiff ℝ ∞ fun x => fderiv ℝ E x (0, 1) :=
      (hE.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    exact ((contDiff_bil_comp (hK.comp hE)).clm_apply h3).clm_apply h3
  have hHE : ∀ {E : ℝ × ℝ → V}, ContDiff ℝ ∞ E → ∀ s t, BForm.bil (K (E (s, t)))
      (deriv (fun t => E (s, t)) t) (deriv (fun t => E (s, t)) t) = H E (s, t) := fun hE s t => by
    rw [(hasDerivAt_snd hE s t).deriv]
  have hHd : ∀ {E : ℝ × ℝ → V}, ContDiff ℝ ∞ E → ∀ t, fderiv ℝ (H E) (0, t) (1, 0) =
      BForm.bil (fderiv ℝ K (E (0, t)) (deriv (fun s => E (s, t)) 0)) (deriv (fun t => E (0, t)) t)
        (deriv (fun t => E (0, t)) t) +
      BForm.bil (K (E (0, t))) (deriv (fun r => deriv (fun s => E (s, r)) 0) t)
        (deriv (fun t => E (0, t)) t) +
      BForm.bil (K (E (0, t))) (deriv (fun t => E (0, t)) t)
        (deriv (fun r => deriv (fun s => E (s, r)) 0) t) := fun {E} hE t => by
    have h3 := hasDerivAt_bil_curve hK (hasDerivAt_fst hE 0 t) (hasDerivAt_velocity hE 0 t)
      (hasDerivAt_velocity hE 0 t)
    rw [(hasDerivAt_fst (hH hE) 0 t).unique h3, (hasDerivAt_fst hE 0 t).deriv,
      (hasDerivAt_snd hE 0 t).deriv]
  simp only [hHE h₁] at hD
  simp only [hHE h₂]
  have h5 : D = ∫ t in (0 : ℝ)..1, fderiv ℝ (H E₂) (0, t) (1, 0) := by
    rw [hD.unique (hasDerivAt_integral_param (hH h₁) 0)]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    rw [hHd h₁, hHd h₂, (h' t ht).self_of_nhds, h0 t, funext h0,
      EventuallyEq.deriv_eq (h' t ht)]
  rw [h5]
  exact hasDerivAt_integral_param (hH h₂) 0

end DistinctAreas
