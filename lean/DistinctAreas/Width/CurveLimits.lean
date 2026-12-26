/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Inputs.Widths
public import DistinctAreas.Main.Geodesics

/-!
# Closed geodesics from the differential equation, and limits of varifolds of curves

A periodic curve of constant speed that solves the geodesic equation is a closed geodesic. If curves
of constant speed converge together with their velocities, seen in the Euclidean space, then their
tangent lines and their varifolds converge.
-/

@[expose] public section

open scoped Manifold ContDiff Topology InnerProductSpace BoundedContinuousFunction
open MeasureTheory Set Filter

namespace DistinctAreas.Geodesics

/-! ### The equation implies that the curve is critical -/

section Critical

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The first variation of the energy of a periodic solution of the equation vanishes for all
periodic variations. -/
theorem integral_variation_eq_zero {K : V → BForm V} (hK : ContDiff ℝ ∞ K)
    (hsymm : ∀ z a b, BForm.bil (K z) a b = BForm.bil (K z) b a) {W : ℝ → V}
    (hW : IsExtremalCurve K W) (hper : ∀ t, W (t + 1) = W t) {ζ : ℝ → V} (hζ : ContDiff ℝ ∞ ζ)
    (hζper : ∀ t, ζ (t + 1) = ζ t) :
    ∫ t in (0 : ℝ)..1, (BForm.bil (fderiv ℝ K (W t) (ζ t)) (deriv W t) (deriv W t) +
      BForm.bil (K (W t)) (deriv ζ t) (deriv W t) +
      BForm.bil (K (W t)) (deriv W t) (deriv ζ t)) = 0 := by
  have hW' : ContDiff ℝ ∞ (deriv W) := (contDiff_infty_iff_deriv.1 hW.smooth).2
  have hζ' : ContDiff ℝ ∞ (deriv ζ) := (contDiff_infty_iff_deriv.1 hζ).2
  have hP : Continuous fun t => momentumMap K (W t) (deriv W t) :=
    continuous_iff_continuousAt.2 fun t => (hW.equation t).continuousAt
  have hQ : Continuous fun t => forceVec K (W t) (deriv W t) :=
    Continuous.comp (g := fun x : V × V => forceVec K x.1 x.2) (f := fun t => (W t, deriv W t))
      (contDiff_forceVec hK).continuous (hW.smooth.continuous.prodMk hW'.continuous)
  have h1 : ∀ t, HasDerivAt (fun t => ⟪momentumMap K (W t) (deriv W t), ζ t⟫_ℝ)
      (⟪momentumMap K (W t) (deriv W t), deriv ζ t⟫_ℝ +
        ⟪forceVec K (W t) (deriv W t), ζ t⟫_ℝ) t := fun t =>
    (hW.equation t).inner ℝ (hζ.differentiable (by simp) t).hasDerivAt
  have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun t _ => h1 t)
    (((hP.inner hζ'.continuous).add (hQ.inner hζ.continuous)).intervalIntegrable _ _)
  have h3 := hper 0
  have h4 := deriv_eq_of_periodic hper 0
  have h5 := hζper 0
  rw [zero_add] at h3 h4 h5
  rw [h3, h4, h5, sub_self] at h2
  simp only [energy_variation_eq hsymm]
  rw [intervalIntegral.integral_const_mul]
  simp only [add_comm (⟪forceVec K _ _, _⟫_ℝ)]
  rw [h2, mul_zero]

end Critical

variable {n : ℕ} {M : ClosedManifold n} {g : SymTensor n M}

/-- **The converse of the geodesic equation.** A smooth curve of period `1` with constant positive
speed that solves the equation in the Euclidean space is a closed geodesic. -/
theorem isClosedGeodesic_of_extremal (A : Ambient M) {σ : ℝ → M}
    (hσ : ContMDiff 𝓘(ℝ) (𝓡 n) ∞ σ) (hper : ∀ t, σ (t + 1) = σ t) {l : ℝ} (hl : 0 < l)
    (hspeed : ∀ t, curveForm g σ t = l ^ 2)
    (hE : IsExtremalCurve (A.metric g) fun t => A.e.1 (σ t)) : IsClosedGeodesic g σ := by
  refine ⟨hσ, hper, ⟨l, hl, hspeed⟩, fun Ψ hΨ hΨ0 hΨper => ?_⟩
  have hK := contDiff_metric_const A g
  let E : ℝ × ℝ → Eu A.N := fun x => A.e.1 (Ψ x)
  have hEs : ContDiff ℝ ∞ E := (A.e.2.1.comp hΨ).contDiff
  let ζ : ℝ → Eu A.N := fun t => deriv (fun s => E (s, t)) 0
  have hζ : ContDiff ℝ ∞ ζ := by
    have h1 : ζ = fun t => fderiv ℝ E (0, t) (1, 0) :=
      funext fun t => (hasDerivAt_fst hEs 0 t).deriv
    rw [h1]
    exact ((hEs.fderiv_right (m := ∞) (by simp)).comp
      (contDiff_const.prodMk contDiff_id)).clm_apply contDiff_const
  have hζper : ∀ t, ζ (t + 1) = ζ t := fun t => by simp only [ζ, E, hΨper]
  have h1 := hasDerivAt_energy_add_smul hK hE.smooth hζ (θ := fun s => s) contDiff_id rfl
    (hasDerivAt_id 0)
  rw [integral_variation_eq_zero hK (A.bil_metric_symm g) hE (fun t => by rw [hper]) hζ
    hζper] at h1
  have hE₁ : ContDiff ℝ ∞ fun x : ℝ × ℝ => A.e.1 (σ x.2) + x.1 • ζ x.2 :=
    (hE.smooth.comp contDiff_snd).add (contDiff_fst.smul (hζ.comp contDiff_snd))
  have h2 := hasDerivAt_energy_congr (E₁ := fun x : ℝ × ℝ => A.e.1 (σ x.2) + x.1 • ζ x.2) hK hE₁ hEs
    (fun t => by simp only [E, hΨ0, zero_smul, add_zero])
    (fun t _ => Eventually.of_forall fun r => by
      have h3 : HasDerivAt (fun s : ℝ => A.e.1 (σ r) + s • ζ r) (ζ r) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (ζ r)).const_add (A.e.1 (σ r))
      exact h3.deriv) h1
  refine h2.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  refine intervalIntegral.integral_congr fun t _ => ?_
  have h4 : ContMDiff 𝓘(ℝ) (𝓡 n) ∞ fun t => Ψ (s, t) :=
    hΨ.comp (contDiff_const.prodMk contDiff_id).contMDiff
  exact (A.bil_metric_embedding g h4 t).symm

/-! ### Convergence of tangent lines -/

/-- The image of the tangent line of a curve is spanned by the velocity in the Euclidean space. -/
theorem image_curvePlane {N : ℕ} (e : EuclideanEmbedding n M N) {γ : ℝ → M}
    (hγ : ContMDiff 𝓘(ℝ) (𝓡 n) ∞ γ) (t : ℝ) :
    e.image (curvePlane γ t) = ℝ ∙ deriv (fun t => e.1 (γ t)) t := by
  have h1 : ∀ r : ℝ, mfderiv (𝓡 n) (𝓡 N) e.1 (γ t) (mfderiv 𝓘(ℝ) (𝓡 n) γ t r) =
      r • deriv (fun t => e.1 (γ t)) t := fun r => by
    rw [deriv_embedding_curve e hγ t]
    exact (congrArg (mfderiv (𝓡 n) (𝓡 N) e.1 (γ t)) (mfderiv_curve_eq_smul γ t r)).trans
      ((mfderiv (𝓡 n) (𝓡 N) e.1 (γ t)).map_smul r _)
  ext w
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨_, ⟨r, rfl⟩, rfl⟩
    exact ⟨r, (h1 r).symm⟩
  · rintro ⟨r, rfl⟩
    exact ⟨_, ⟨r, rfl⟩, h1 r⟩

/-- The orthogonal projection onto the line spanned by a vector `v ≠ 0` depends continuously
on `v`. -/
theorem continuousAt_starProjection_span {N : ℕ} {v : Eu N} (hv : v ≠ 0) :
    ContinuousAt (fun v : Eu N => (ℝ ∙ v).starProjection) v := by
  have h1 : (fun v : Eu N => (ℝ ∙ v).starProjection) =
      fun v => (‖v‖ ^ 2)⁻¹ • InnerProductSpace.rankOne ℝ v v := by
    funext v
    ext1 w
    rw [Submodule.starProjection_singleton, smul_apply, InnerProductSpace.rankOne_apply, smul_smul,
      div_eq_inv_mul]
    rfl
  have h2 : Continuous fun v : Eu N => InnerProductSpace.rankOne ℝ v v :=
    (InnerProductSpace.rankOne ℝ).continuous.clm_apply continuous_id
  rw [h1]
  have h3 : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hv)
  exact (((continuous_norm.pow 2).continuousAt).inv₀ h3).smul h2.continuousAt

/-- The velocities of converging curves converge in every Euclidean space if they converge in
one. -/
theorem tendsto_velocity (A : Ambient M) {N : ℕ} (e : EuclideanEmbedding n M N) {ι : Type*}
    {𝓕 : Filter ι} {γ : ι → ℝ → M} {σ : ℝ → M} (hγ : ∀ i, ContMDiff 𝓘(ℝ) (𝓡 n) ∞ (γ i))
    (hσ : ContMDiff 𝓘(ℝ) (𝓡 n) ∞ σ) {t : ι → ℝ} {t₀ : ℝ}
    (h0 : Tendsto (fun i => A.e.1 (γ i (t i))) 𝓕 (𝓝 (A.e.1 (σ t₀))))
    (h1 : Tendsto (fun i => deriv (fun t => A.e.1 (γ i t)) (t i)) 𝓕
      (𝓝 (deriv (fun t => A.e.1 (σ t)) t₀))) :
    Tendsto (fun i => e.1 (γ i (t i))) 𝓕 (𝓝 (e.1 (σ t₀))) ∧
      Tendsto (fun i => deriv (fun t => e.1 (γ i t)) (t i)) 𝓕
        (𝓝 (deriv (fun t => e.1 (σ t)) t₀)) := by
  let h : Eu A.N → Eu N := fun z => e.1 (A.ρ z)
  have hh : ∀ p : M, ContDiffAt ℝ ∞ h (A.e.1 p) := fun p =>
    (e.2.1.contMDiffAt.comp _ (A.contMDiffAt_ρ (A.embedding_mem p))).contDiffAt
  have hhe : ∀ p : M, h (A.e.1 p) = e.1 p := fun p => by simp only [h, A.retract]
  have hd : ∀ {c : ℝ → M}, ContMDiff 𝓘(ℝ) (𝓡 n) ∞ c → ∀ r, deriv (fun t => e.1 (c t)) r =
      fderiv ℝ h (A.e.1 (c r)) (deriv (fun t => A.e.1 (c t)) r) := fun {c} hc r => by
    have h2 := fderiv_comp_deriv (l := h) (f := fun t => A.e.1 (c t)) r
      ((hh (c r)).differentiableAt (by simp))
      ((A.contDiff_embedding_comp hc).differentiable (by simp) r)
    rw [← h2]
    exact congrArg (fun f : ℝ → Eu N => deriv f r) (funext fun t => (hhe (c t)).symm)
  constructor
  · have h2 := (hh (σ t₀)).continuousAt.tendsto.comp h0
    rw [hhe] at h2
    exact h2.congr fun i => hhe _
  · have h2 : Tendsto (fun i => fderiv ℝ h (A.e.1 (γ i (t i)))) 𝓕
        (𝓝 (fderiv ℝ h (A.e.1 (σ t₀)))) :=
      ((hh (σ t₀)).continuousAt_fderiv (by simp)).tendsto.comp h0
    rw [hd hσ]
    have h3 : Continuous fun x : (Eu A.N →L[ℝ] Eu N) × Eu A.N => x.1 x.2 :=
      continuous_fst.clm_apply continuous_snd
    exact ((h3.tendsto _).comp (h2.prodMk_nhds h1)).congr fun i => (hd (hγ i) (t i)).symm

/-- **Convergence of tangent lines.** If the positions and the velocities of curves converge, and
the limit of the velocities is not zero, then the tangent lines converge. -/
theorem tendsto_curvePlane (A : Ambient M) {ι : Type*} {𝓕 : Filter ι} {γ : ι → ℝ → M} {σ : ℝ → M}
    (hγ : ∀ i, ContMDiff 𝓘(ℝ) (𝓡 n) ∞ (γ i)) (hσ : ContMDiff 𝓘(ℝ) (𝓡 n) ∞ σ) {t : ι → ℝ} {t₀ : ℝ}
    (hne : mfderiv 𝓘(ℝ) (𝓡 n) σ t₀ (1 : ℝ) ≠ 0)
    (h0 : Tendsto (fun i => A.e.1 (γ i (t i))) 𝓕 (𝓝 (A.e.1 (σ t₀))))
    (h1 : Tendsto (fun i => deriv (fun t => A.e.1 (γ i t)) (t i)) 𝓕
      (𝓝 (deriv (fun t => A.e.1 (σ t)) t₀))) :
    Tendsto (fun i => curvePlane (γ i) (t i)) 𝓕 (𝓝 (curvePlane σ t₀)) := by
  have hnhds : 𝓝 (curvePlane σ t₀) = ⨅ (N : ℕ) (e : EuclideanEmbedding n M N),
      comap (fun P : Plane n M => (e.1 P.pt, (e.image P).starProjection))
        (𝓝 (e.1 (curvePlane σ t₀).pt, (e.image (curvePlane σ t₀)).starProjection)) := by
    refine nhds_iInf.trans (iInf_congr fun N => nhds_iInf.trans (iInf_congr fun e => ?_))
    exact nhds_induced _ _
  rw [hnhds]
  refine tendsto_iInf.2 fun N => tendsto_iInf.2 fun e => tendsto_comap_iff.2 ?_
  obtain ⟨h2, h3⟩ := tendsto_velocity A e hγ hσ h0 h1
  have h4 : deriv (fun t => e.1 (σ t)) t₀ ≠ 0 := by
    rw [deriv_embedding_curve e hσ t₀]
    exact fun h5 => hne (e.2.2.2 _ (h5.trans (map_zero _).symm))
  refine h2.prodMk_nhds ?_
  rw [image_curvePlane e hσ]
  exact ((continuousAt_starProjection_span h4).tendsto.comp h3).congr fun i =>
    congrArg (fun S : Submodule ℝ (Eu N) => S.starProjection) (image_curvePlane e (hγ i) (t i)).symm

/-- The tangent line of an immersed curve depends continuously on the time. -/
theorem continuous_curvePlane {σ : ℝ → M} (hσ : ContMDiff 𝓘(ℝ) (𝓡 n) ∞ σ)
    (hne : ∀ t, mfderiv 𝓘(ℝ) (𝓡 n) σ t (1 : ℝ) ≠ 0) : Continuous (curvePlane σ) := by
  obtain ⟨A⟩ := nonempty_ambient M
  have h1 : ContDiff ℝ ∞ fun t => A.e.1 (σ t) := A.contDiff_embedding_comp hσ
  exact continuous_iff_continuousAt.2 fun t => tendsto_curvePlane A (γ := fun _ => σ)
    (t := fun s => s) (fun _ => hσ) hσ (hne t) (h1.continuous.tendsto t)
    ((contDiff_infty_iff_deriv.1 h1).2.continuous.tendsto t)

/-! ### Convergence of varifolds -/

/-- An integral over the varifold of a curve with constant speed. -/
theorem integral_curveVarifold_of_speed {σ : ℝ → M} (hσ : ContMDiff 𝓘(ℝ) (𝓡 n) ∞ σ) {l : ℝ}
    (hl : 0 < l) (hspeed : ∀ t, curveForm g σ t = l ^ 2) (φ : Plane n M →ᵇ ℝ) :
    ∫ P, φ P ∂(curveVarifold g σ) = l * ∫ t in (0 : ℝ)..1, φ (curvePlane σ t) := by
  have hne : ∀ t, mfderiv 𝓘(ℝ) (𝓡 n) σ t (1 : ℝ) ≠ 0 := fun t =>
    velocity_ne_zero_of_speed hl (hspeed t)
  have h1 := (integral_curveVarifold (g := g) (F := φ) (h := fun t => φ (curvePlane σ t)) hσ
    (fun t _ => hne t) (φ.continuous.comp (continuous_curvePlane hσ hne)).continuousOn
    fun _ _ => rfl).2
  simp only [hspeed, Real.sqrt_sq hl.le] at h1
  rw [h1, intervalIntegral.integral_const_mul]

/-- **Convergence of varifolds of curves.** Curves of constant speeds `l j → l₀ > 0` that converge
together with their velocities have converging varifolds. The metrics only enter through the
speeds. -/
theorem varifoldTendsto_of_tendsto (A : Ambient M) {s : ℕ → SymTensor n M} {γ : ℕ → ℝ → M}
    {σ : ℝ → M} (hγ : ∀ j, ContMDiff 𝓘(ℝ) (𝓡 n) ∞ (γ j)) (hσ : ContMDiff 𝓘(ℝ) (𝓡 n) ∞ σ)
    {l : ℕ → ℝ} {l₀ : ℝ} (hl : ∀ j, 0 < l j) (hl₀ : 0 < l₀)
    (hspeed : ∀ j t, curveForm (s j) (γ j) t = l j ^ 2) (hspeed₀ : ∀ t, curveForm g σ t = l₀ ^ 2)
    (hlim : Tendsto l atTop (𝓝 l₀))
    (h0 : ∀ t, Tendsto (fun j => A.e.1 (γ j t)) atTop (𝓝 (A.e.1 (σ t))))
    (h1 : ∀ t, Tendsto (fun j => deriv (fun t => A.e.1 (γ j t)) t) atTop
      (𝓝 (deriv (fun t => A.e.1 (σ t)) t))) :
    VarifoldTendsto (fun j => curveVarifold (s j) (γ j)) (curveVarifold g σ) := by
  intro φ
  simp only [integral_curveVarifold_of_speed (hγ _) (hl _) (hspeed _),
    integral_curveVarifold_of_speed hσ hl₀ hspeed₀]
  refine hlim.mul ?_
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => ‖φ‖)
    (Eventually.of_forall fun j => ?_)
    (Eventually.of_forall fun j => ae_of_all _ fun t _ => φ.norm_coe_le_norm _)
    intervalIntegrable_const (ae_of_all _ fun t _ => ?_)
  · exact (φ.continuous.comp (continuous_curvePlane (hγ j) fun t =>
      velocity_ne_zero_of_speed (hl j) (hspeed j t))).aestronglyMeasurable
  · exact (φ.continuous.tendsto _).comp (tendsto_curvePlane A (t := fun _ => t) hγ hσ
      (velocity_ne_zero_of_speed hl₀ (hspeed₀ t)) (h0 t) (h1 t))

end DistinctAreas.Geodesics
