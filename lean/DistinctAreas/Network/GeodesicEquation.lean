/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Network.EnergyVariation
public import DistinctAreas.Network.Variation
public import DistinctAreas.Paper.ClosedGeodesics

/-!
# The differential equation of a closed geodesic

A closed geodesic, seen in the Euclidean space, solves a differential equation of second order. The
equation does not change under affine changes of the time, and a solution is determined by its
position and its velocity at one time.
-/

@[expose] public section

open scoped Manifold ContDiff Topology InnerProductSpace
open MeasureTheory Set Filter Metric

namespace DistinctAreas

/-- Two solutions on the real line of the same smooth differential equation that agree at the time
`0` are equal. -/
theorem eq_of_smooth_ode {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {F : E → E} (hF : ContDiff ℝ ∞ F) {X Y : ℝ → E}
    (hX : ∀ t, HasDerivAt X (F (X t)) t) (hY : ∀ t, HasDerivAt Y (F (Y t)) t)
    (h0 : X 0 = Y 0) : X = Y := by
  funext t
  have hXc : Continuous X := continuous_iff_continuousAt.2 fun t => (hX t).continuousAt
  have hYc : Continuous Y := continuous_iff_continuousAt.2 fun t => (hY t).continuousAt
  let T : ℝ := |t| + 1
  have hT : 0 < T := by positivity
  obtain ⟨R, hR⟩ := (((isCompact_Icc (a := -T) (b := T)).image hXc).union
    ((isCompact_Icc (a := -T) (b := T)).image hYc)).isBounded.exists_norm_le
  -- the vector field with a cut-off is Lipschitz
  let β : ContDiffBump (0 : E) := ⟨|R| + 1, |R| + 2, by positivity, by linarith⟩
  let F' : E → E := fun z => β z • F z
  have hF' : ContDiff ℝ ∞ F' := β.contDiff.smul hF
  have hcF' : HasCompactSupport F' := β.hasCompactSupport.smul_right
  obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hcF' hF' (by simp)
  have hFF : ∀ z, ‖z‖ ≤ R → F' z = F z := fun z hz => by
    have h1 : z ∈ closedBall (0 : E) β.rIn := by
      rw [mem_closedBall_zero_iff]
      exact hz.trans ((le_abs_self R).trans (le_add_of_nonneg_right zero_le_one))
    simp only [F', β.one_of_mem_closedBall h1, one_smul]
  have ht : t ∈ Icc (-T) T := by
    constructor <;> simp only [T] <;> linarith [neg_abs_le t, le_abs_self t]
  refine ODE_solution_unique_of_mem_Icc (v := fun _ => F') (s := fun _ => univ) (K := K) (t₀ := 0)
    (fun _ _ => hK.lipschitzOnWith) ⟨by linarith, hT⟩ hXc.continuousOn (fun s hs => ?_)
    (fun _ _ => mem_univ _) hYc.continuousOn (fun s hs => ?_) (fun _ _ => mem_univ _) h0 ht
  · change HasDerivAt X (F' (X s)) s
    rw [hFF _ (hR _ (Or.inl (mem_image_of_mem X (Ioo_subset_Icc_self hs))))]
    exact hX s
  · change HasDerivAt Y (F' (Y s)) s
    rw [hFF _ (hR _ (Or.inr (mem_image_of_mem Y (Ioo_subset_Icc_self hs))))]
    exact hY s

/-- The derivative of a function with period `1` has period `1`. -/
theorem deriv_eq_of_periodic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}
    (hf : ∀ t, f (t + 1) = f t) (t : ℝ) : deriv f (t + 1) = deriv f t :=
  (deriv_comp_add_const f 1 t).symm.trans
    (congrArg (fun f : ℝ → E => deriv f t) (funext hf))

section Euclidean

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- `W` is a smooth curve on the real line that solves the equation of the critical curves of the
energy `∫ K (W) (W', W')`: the derivative of the momentum is the force. -/
structure IsExtremalCurve (K : V → BForm V) (W : ℝ → V) : Prop where
  smooth : ContDiff ℝ ∞ W
  equation : ∀ t, HasDerivAt (fun t => momentumMap K (W t) (deriv W t))
    (forceVec K (W t) (deriv W t)) t

/-- The force is quadratic in the velocity. -/
theorem forceVec_smul (K : V → BForm V) (z a : V) (μ : ℝ) :
    forceVec K z (μ • a) = μ • μ • forceVec K z a := by
  refine ext_inner_right ℝ fun x => ?_
  rw [inner_forceVec, real_inner_smul_left, real_inner_smul_left, inner_forceVec]
  simp only [map_smul, smul_apply, smul_eq_mul]
  ring

/-- **An affine change of the time** maps solutions to solutions. -/
theorem IsExtremalCurve.rescale {K : V → BForm V} {W : ℝ → V} (h : IsExtremalCurve K W)
    (s μ : ℝ) : IsExtremalCurve K (fun r => W (s + μ * r)) ∧
      ∀ r, deriv (fun r => W (s + μ * r)) r = μ • deriv W (s + μ * r) := by
  have h1 : ∀ r : ℝ, HasDerivAt (fun r : ℝ => s + μ * r) μ r := fun r => by
    simpa using ((hasDerivAt_id r).const_mul μ).const_add s
  have h2 : ∀ r, deriv (fun r => W (s + μ * r)) r = μ • deriv W (s + μ * r) := fun r =>
    (((h.smooth.differentiable (by simp) (s + μ * r)).hasDerivAt).scomp r (h1 r)).deriv
  refine ⟨⟨h.smooth.comp (by fun_prop), fun r => ?_⟩, h2⟩
  have h3 := ((h.equation (s + μ * r)).scomp r (h1 r)).const_smul μ
  simp only [h2, map_smul, forceVec_smul]
  exact h3

/-- **Uniqueness.** A solution is determined by its position and its velocity at the time `0`. -/
theorem IsExtremalCurve.eq_of_initial {K : V → BForm V} (hK : ContDiff ℝ ∞ K) {c : ℝ} (hc : 0 < c)
    (hpos : ∀ z a, c * ‖a‖ ^ 2 ≤ BForm.bil (K z) a a) {W₁ W₂ : ℝ → V} (h₁ : IsExtremalCurve K W₁)
    (h₂ : IsExtremalCurve K W₂) (h0 : W₁ 0 = W₂ 0) (h0' : deriv W₁ 0 = deriv W₂ 0) : W₁ = W₂ := by
  have hsol : ∀ {W : ℝ → V}, IsExtremalCurve K W → ∀ t,
      HasDerivAt (fun t => (W t, momentumMap K (W t) (deriv W t)))
        (hamiltonField K (W t, momentumMap K (W t) (deriv W t))) t := by
    intro W hW t
    have h1 : HasDerivAt W (deriv W t) t := (hW.smooth.differentiable (by simp) t).hasDerivAt
    simp only [hamiltonField, (velocityMap_momentumMap hc hpos (W t) (deriv W t)).1]
    exact h1.prodMk (hW.equation t)
  have h1 := eq_of_smooth_ode (contDiff_hamiltonField hK hc hpos) (hsol h₁) (hsol h₂)
    (by simp only [h0, h0'])
  funext t
  exact congrArg Prod.fst (congrFun h1 t)

omit [FiniteDimensional ℝ V] in
/-- The first variation of the energy of a curve in the direction of a vector field along it. -/
theorem hasDerivAt_energy_add_smul {K : V → BForm V} (hK : ContDiff ℝ ∞ K) {W ζ : ℝ → V}
    (hW : ContDiff ℝ ∞ W) (hζ : ContDiff ℝ ∞ ζ) {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (hθ0 : θ 0 = 0)
    (hθ1 : HasDerivAt θ 1 0) :
    HasDerivAt (fun s => ∫ t in (0 : ℝ)..1, BForm.bil (K (W t + θ s • ζ t))
        (deriv (fun t => W t + θ s • ζ t) t) (deriv (fun t => W t + θ s • ζ t) t))
      (∫ t in (0 : ℝ)..1, (BForm.bil (fderiv ℝ K (W t) (ζ t)) (deriv W t) (deriv W t) +
        BForm.bil (K (W t)) (deriv ζ t) (deriv W t) +
        BForm.bil (K (W t)) (deriv W t) (deriv ζ t))) 0 := by
  have hW' : ContDiff ℝ ∞ (deriv W) := (contDiff_infty_iff_deriv.1 hW).2
  have hζ' : ContDiff ℝ ∞ (deriv ζ) := (contDiff_infty_iff_deriv.1 hζ).2
  have hE : ContDiff ℝ ∞ fun x : ℝ × ℝ => W x.2 + θ x.1 • ζ x.2 :=
    (hW.comp contDiff_snd).add ((hθ.comp contDiff_fst).smul (hζ.comp contDiff_snd))
  have hE' : ContDiff ℝ ∞ fun x : ℝ × ℝ => deriv W x.2 + θ x.1 • deriv ζ x.2 :=
    (hW'.comp contDiff_snd).add ((hθ.comp contDiff_fst).smul (hζ'.comp contDiff_snd))
  have hd : ∀ s t, deriv (fun t => W t + θ s • ζ t) t = deriv W t + θ s • deriv ζ t := fun s t =>
    (((hW.differentiable (by simp) t).hasDerivAt).add
      (((hζ.differentiable (by simp) t).hasDerivAt).const_smul (θ s))).deriv
  let H : ℝ × ℝ → ℝ := fun x => BForm.bil (K (W x.2 + θ x.1 • ζ x.2))
    (deriv W x.2 + θ x.1 • deriv ζ x.2) (deriv W x.2 + θ x.1 • deriv ζ x.2)
  have hH : ContDiff ℝ ∞ H := ((contDiff_bil_comp (hK.comp hE)).clm_apply hE').clm_apply hE'
  have hs : ∀ (a b : ℝ → V) (t : ℝ), HasDerivAt (fun s => a t + θ s • b t) (b t) 0 :=
    fun a b t => by simpa using (hθ1.smul_const (b t)).const_add (a t)
  have h1 : ∀ t, fderiv ℝ H (0, t) (1, 0) =
      BForm.bil (fderiv ℝ K (W t) (ζ t)) (deriv W t) (deriv W t) +
        BForm.bil (K (W t)) (deriv ζ t) (deriv W t) +
        BForm.bil (K (W t)) (deriv W t) (deriv ζ t) := fun t => by
    have h2 := hasDerivAt_bil_curve hK (hs W ζ t) (hs (deriv W) (deriv ζ) t)
      (hs (deriv W) (deriv ζ) t)
    simp only [hθ0, zero_smul, add_zero] at h2
    exact (hasDerivAt_fst hH 0 t).unique h2
  have h2 := hasDerivAt_integral_param hH 0
  simp only [h1] at h2
  simp only [hd]
  exact h2

omit [FiniteDimensional ℝ V] in
/-- If `P` and `Q` have period `1` and `∫ (⟨Q, ζ⟩ + ⟨P, ζ'⟩) = 0` for all smooth `ζ` with the
period `1`, then `P' = Q`. The test function is `Q - P'`. -/
theorem hasDerivAt_of_periodic_weak {P Q : ℝ → V} (hP : ContDiff ℝ ∞ P) (hQ : ContDiff ℝ ∞ Q)
    (hPper : ∀ t, P (t + 1) = P t) (hQper : ∀ t, Q (t + 1) = Q t)
    (hweak : ∀ ζ : ℝ → V, ContDiff ℝ ∞ ζ → (∀ t, ζ (t + 1) = ζ t) →
      ∫ t in (0 : ℝ)..1, (⟪Q t, ζ t⟫_ℝ + ⟪P t, deriv ζ t⟫_ℝ) = 0) (t : ℝ) :
    HasDerivAt P (Q t) t := by
  have hP' : ContDiff ℝ ∞ (deriv P) := (contDiff_infty_iff_deriv.1 hP).2
  let ζ : ℝ → V := fun t => Q t - deriv P t
  have hζ : ContDiff ℝ ∞ ζ := hQ.sub hP'
  have hζ' : ContDiff ℝ ∞ (deriv ζ) := (contDiff_infty_iff_deriv.1 hζ).2
  have hζper : ∀ t, ζ (t + 1) = ζ t := fun t => by
    simp only [ζ, hQper, deriv_eq_of_periodic hPper]
  have hPd : ∀ t, HasDerivAt P (deriv P t) t := fun t =>
    (hP.differentiable (by simp) t).hasDerivAt
  have h1 := hweak ζ hζ hζper
  have hc1 : Continuous fun t => ⟪Q t, ζ t⟫_ℝ + ⟪P t, deriv ζ t⟫_ℝ :=
    (hQ.continuous.inner hζ.continuous).add (hP.continuous.inner hζ'.continuous)
  have hc2 : Continuous fun t => ⟪P t, deriv ζ t⟫_ℝ + ⟪deriv P t, ζ t⟫_ℝ :=
    (hP.continuous.inner hζ'.continuous).add (hP'.continuous.inner hζ.continuous)
  have h2 : ∫ t in (0 : ℝ)..1, (⟪P t, deriv ζ t⟫_ℝ + ⟪deriv P t, ζ t⟫_ℝ) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => ⟪P t, ζ t⟫_ℝ)
      (fun t _ => (hPd t).inner ℝ (hζ.differentiable (by simp) t).hasDerivAt)
      (hc2.intervalIntegrable _ _)]
    have h3 := hPper 0
    have h4 := hζper 0
    rw [zero_add] at h3 h4
    rw [h3, h4, sub_self]
  have h3 : ∫ t in (0 : ℝ)..1, ‖ζ t‖ ^ 2 = 0 := by
    have h4 : ∀ t, ‖ζ t‖ ^ 2 = (⟪Q t, ζ t⟫_ℝ + ⟪P t, deriv ζ t⟫_ℝ) -
        (⟪P t, deriv ζ t⟫_ℝ + ⟪deriv P t, ζ t⟫_ℝ) := fun t => by
      have h5 : ⟪ζ t, ζ t⟫_ℝ = ⟪Q t, ζ t⟫_ℝ - ⟪deriv P t, ζ t⟫_ℝ := inner_sub_left _ _ _
      rw [← real_inner_self_eq_norm_sq, h5]
      ring
    simp only [h4]
    rw [intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
      h1, h2, sub_zero]
  have h4 : ∀ t ∈ Icc (0 : ℝ) 1, ζ t = 0 := by
    intro t ht
    by_contra h5
    have h6 := intervalIntegral.integral_pos (f := fun t => ‖ζ t‖ ^ 2) zero_lt_one
      (hζ.continuous.norm.pow 2).continuousOn (fun t _ => by positivity)
      ⟨t, ht, by positivity⟩
    exact h6.ne' h3
  have h5 : ζ t = 0 := by
    obtain ⟨r, hr, hrt⟩ := Function.Periodic.exists_mem_Ico₀ (f := ζ) hζper zero_lt_one t
    rw [hrt]
    exact h4 r (Ico_subset_Icc_self hr)
  have h6 : deriv P t = Q t := (sub_eq_zero.1 h5).symm
  exact h6 ▸ hPd t

/-- The first variation of the energy density in terms of the force and the momentum. -/
theorem energy_variation_eq {K : V → BForm V}
    (hsymm : ∀ z a b, BForm.bil (K z) a b = BForm.bil (K z) b a) (z v x y : V) :
    BForm.bil (fderiv ℝ K z x) v v + BForm.bil (K z) y v + BForm.bil (K z) v y =
      2 * (⟪forceVec K z v, x⟫_ℝ + ⟪momentumMap K z v, y⟫_ℝ) := by
  rw [inner_forceVec, inner_momentumMap, hsymm z y v]
  ring

/-- A periodic curve that is critical for the energy under periodic variations solves the
differential equation. -/
theorem isExtremalCurve_of_periodic {K : V → BForm V} (hK : ContDiff ℝ ∞ K)
    (hsymm : ∀ z a b, BForm.bil (K z) a b = BForm.bil (K z) b a) {W : ℝ → V}
    (hW : ContDiff ℝ ∞ W) (hper : ∀ t, W (t + 1) = W t)
    (hcrit : ∀ ζ : ℝ → V, ContDiff ℝ ∞ ζ → (∀ t, ζ (t + 1) = ζ t) →
      ∫ t in (0 : ℝ)..1, (BForm.bil (fderiv ℝ K (W t) (ζ t)) (deriv W t) (deriv W t) +
        BForm.bil (K (W t)) (deriv ζ t) (deriv W t) +
        BForm.bil (K (W t)) (deriv W t) (deriv ζ t)) = 0) : IsExtremalCurve K W := by
  have hW' : ContDiff ℝ ∞ (deriv W) := (contDiff_infty_iff_deriv.1 hW).2
  have hper' := deriv_eq_of_periodic hper
  have hM : ContDiff ℝ ∞ fun x : V × V => momentumMap K x.1 x.2 :=
    contDiff_apply_pair (contDiff_momentumMap hK)
  have hP : ContDiff ℝ ∞ fun t => momentumMap K (W t) (deriv W t) := hM.comp (hW.prodMk hW')
  have hQ : ContDiff ℝ ∞ fun t => forceVec K (W t) (deriv W t) :=
    ContDiff.comp (g := fun x : V × V => forceVec K x.1 x.2) (f := fun t => (W t, deriv W t))
      (contDiff_forceVec hK) (hW.prodMk hW')
  refine ⟨hW, hasDerivAt_of_periodic_weak hP hQ (fun t => by rw [hper, hper'])
    (fun t => by rw [hper, hper']) fun ζ hζ hζper => ?_⟩
  have h2 := hcrit ζ hζ hζper
  simp only [energy_variation_eq hsymm] at h2
  rw [intervalIntegral.integral_const_mul] at h2
  exact (mul_eq_zero.1 h2).resolve_left two_ne_zero

end Euclidean

variable {n : ℕ} {M : ClosedManifold n} {g : SymTensor n M}

/-- **The geodesic equation.** A closed geodesic, seen in the Euclidean space, solves the
differential equation of the critical curves of the energy. -/
theorem IsClosedGeodesic.isExtremalCurve (A : Ambient M) {γ : ℝ → M}
    (hγ : IsClosedGeodesic g γ) : IsExtremalCurve (A.metric g) fun t => A.e.1 (γ t) := by
  have hW : ContDiff ℝ ∞ fun t => A.e.1 (γ t) := A.contDiff_embedding_comp hγ.smooth
  refine isExtremalCurve_of_periodic (contDiff_metric_const A g) (A.bil_metric_symm g) hW
    (fun t => by rw [hγ.periodic]) fun ζ hζ hζper => ?_
  obtain ⟨C, hC⟩ := (Function.Periodic.isBounded_of_continuous (f := ζ) hζper one_ne_zero
    hζ.continuous).exists_norm_le
  obtain ⟨δ, hδ, hmem⟩ := A.exists_radius
  obtain ⟨θ, hθ, hθ0, hθ1, hθC⟩ := exists_bounded_time hδ (le_max_right C 0) (Eu A.N)
  have hmem' : ∀ s t, A.e.1 (γ t) + θ s • ζ t ∈ A.O₁ := fun s t =>
    hmem _ _ (hθC s _ ((hC _ (mem_range_self t)).trans (le_max_left _ _)))
  have hE : ContDiff ℝ ∞ fun x : ℝ × ℝ => A.e.1 (γ x.2) + θ x.1 • ζ x.2 :=
    (hW.comp contDiff_snd).add ((hθ.comp contDiff_fst).smul (hζ.comp contDiff_snd))
  obtain ⟨D, hD₁, hD₂⟩ := A.exists_energy_variation g hE (fun x => hmem' x.1 x.2)
    fun t => by simp only [hθ0, zero_smul, add_zero, A.q_embedding]
  have h1 := hγ.critical (fun x => A.ρ (A.e.1 (γ x.2) + θ x.1 • ζ x.2))
    (A.contMDiff_ρ_comp hE fun x => hmem' x.1 x.2)
    (fun t => by simp only [hθ0, zero_smul, add_zero, A.retract])
    fun s t => by simp only [hγ.periodic, hζper]
  rw [hD₁.unique h1] at hD₂
  exact (hasDerivAt_energy_add_smul (contDiff_metric_const A g) hW hζ hθ hθ0 hθ1).unique hD₂

end DistinctAreas
