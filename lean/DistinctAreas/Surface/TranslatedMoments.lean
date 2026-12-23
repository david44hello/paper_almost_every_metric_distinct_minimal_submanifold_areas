/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Surface.TranslatedEquation

/-!
# Integrals of translated functions

Let `u₀` be the function of an element of the space of jets, and let `g (s, z)` be smooth. The
integral `∫ ⟨u₀ (κ_s x), g (s, e x)⟩ dμ (x)` is a smooth function of `s` near `0`, also if `u₀` is
not smooth. For smooth `u₀` the derivative in `s` is by integration by parts an integral of the same
form, with a new function `g`. This formula remains true for limits of smooth functions, and we
can repeat it.
-/

@[expose] public section

open scoped Manifold ContDiff Topology BoundedContinuousFunction
open MeasureTheory Set Filter Metric

namespace DistinctAreas

namespace Ambient

variable {m N : ℕ} {S : ClosedManifold m} (B : Ambient S)

/-- The integral `∫ ⟨u₀ (κ_s x), g (s, e x)⟩ dμ (x)`. -/
noncomputable def moment (μ : Measure B.Pt) (u : B.JetSpace (Eu N))
    (g : Eu B.N × Eu B.N → Eu N) (s : Eu B.N) : ℝ :=
  ∫ x : B.Pt, inner ℝ (B.jetAt u (B.ρ (B.e.1 x + s))).1 (g (s, B.e.1 x)) ∂μ

theorem integrable_of_continuous (μ : Measure B.Pt) [IsFiniteMeasure μ] {V : Type*}
    [NormedAddCommGroup V] {f : S → V} (hf : Continuous f) :
    Integrable (fun x : B.Pt => f x) μ := by
  have hf' : Continuous fun x : B.Pt => f x := hf
  exact hf'.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- **Integration by parts** for the scalar product of two functions. -/
theorem integral_D_inner (μ : Measure B.Pt) [IsFiniteMeasure μ] {d : Smth S (Fin B.N → ℝ)}
    (hd : B.IsDivergence μ d) (ψ γ : Smth S (Eu N)) (a : Fin B.N) :
    ∫ x : B.Pt, inner ℝ (B.D ψ x a) (γ x) ∂μ =
      ∫ x : B.Pt, inner ℝ (ψ x) (d x a • γ x - B.D γ x a) ∂μ := by
  let f : Smth S ℝ := ⟨fun x => innerSL ℝ (ψ x) (γ x),
    ((innerSL ℝ (E := Eu N)).contDiff.contMDiff.comp ψ.contMDiff).clm_apply γ.contMDiff⟩
  have hDc : ∀ θ : Smth S (Eu N), Continuous fun x : S => B.D θ x a := fun θ =>
    (continuous_apply a).comp (B.DS (W := Eu N) θ).contMDiff.continuous
  have h1 : ∀ x : S, inner ℝ (B.D ψ x a) (γ x) =
      B.D f x a - inner ℝ (ψ x) (B.D γ x a) := by
    intro x
    have h2 := B.D_bilinear (innerSL ℝ (E := Eu N)) ψ γ x a
    have h3 : B.D f x a = inner ℝ (B.D ψ x a) (γ x) + inner ℝ (ψ x) (B.D γ x a) := h2
    rw [h3, add_sub_cancel_right]
  have hi1 := B.integrable_of_continuous μ (f := fun x : S => B.D f x a)
    ((continuous_apply a).comp (B.DS (W := ℝ) f).contMDiff.continuous)
  have hi2 := B.integrable_of_continuous μ (f := fun x : S => inner ℝ (ψ x) (B.D γ x a))
    (ψ.contMDiff.continuous.inner (hDc γ))
  have hi3 := B.integrable_of_continuous μ (f := fun x : S => d x a * f x)
    (((continuous_apply a).comp d.contMDiff.continuous).mul f.contMDiff.continuous)
  calc _ = ∫ x : B.Pt, (B.D f x a - inner ℝ (ψ x) (B.D γ x a)) ∂μ :=
        integral_congr_ae (Eventually.of_forall fun x => h1 x)
    _ = ∫ x : B.Pt, B.D f x a ∂μ - ∫ x : B.Pt, inner ℝ (ψ x) (B.D γ x a) ∂μ := integral_sub hi1 hi2
    _ = ∫ x : B.Pt, d x a * f x ∂μ - ∫ x : B.Pt, inner ℝ (ψ x) (B.D γ x a) ∂μ := by rw [hd f a]
    _ = ∫ x : B.Pt, (d x a * f x - inner ℝ (ψ x) (B.D γ x a)) ∂μ := (integral_sub hi3 hi2).symm
    _ = _ := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        beta_reduce
        rw [inner_sub_right, real_inner_smul_right]
        rfl

/-- The integral over `S` of a smooth function of a parameter and a point has the expected
derivative. -/
theorem hasFDerivAt_integral_point (μ : Measure B.Pt) [IsFiniteMeasure μ]
    {Θ : Eu B.N × Eu B.N → ℝ} (hΘ : ContDiff ℝ ∞ Θ) (s₀ : Eu B.N) :
    HasFDerivAt (fun s => ∫ x : B.Pt, Θ (s, B.e.1 x) ∂μ)
      (∫ x : B.Pt, fderiv ℝ Θ (s₀, B.e.1 x) ∘L .inl ℝ (Eu B.N) (Eu B.N) ∂μ) s₀ := by
  have he : Continuous fun x : S => B.e.1 x := B.e.2.1.continuous
  have hD : Continuous fun p : Eu B.N × Eu B.N => fderiv ℝ Θ p ∘L .inl ℝ (Eu B.N) (Eu B.N) :=
    (hΘ.continuous_fderiv (by simp)).clm_comp continuous_const
  obtain ⟨C, hC⟩ := ((isCompact_closedBall s₀ 1).prod
    (isCompact_range he)).exists_bound_of_continuousOn hD.continuousOn
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (bound := fun _ => C)
    (F := fun s (x : B.Pt) => Θ (s, B.e.1 x))
    (F' := fun s (x : B.Pt) => fderiv ℝ Θ (s, B.e.1 x) ∘L .inl ℝ (Eu B.N) (Eu B.N))
    (ball_mem_nhds s₀ one_pos) (Eventually.of_forall fun s => ?_) ?_ ?_
    (Eventually.of_forall fun x s hs => hC _ ⟨ball_subset_closedBall hs, mem_range_self _⟩)
    (integrable_const _) (Eventually.of_forall fun x s _ => ?_)
  · exact (B.integrable_of_continuous μ
      (hΘ.continuous.comp (continuous_const.prodMk he))).aestronglyMeasurable
  · exact B.integrable_of_continuous μ (hΘ.continuous.comp (continuous_const.prodMk he))
  · exact (B.integrable_of_continuous μ
      (hD.comp (continuous_const.prodMk he))).aestronglyMeasurable
  · exact (hΘ.differentiable (by simp) _).hasFDerivAt.comp s (hasFDerivAt_prodMk_left s _)

/-- The coefficients of the derivatives `X_a` in the derivative of `φ ∘ κ_s` in the direction `e_b`
of the parameter `s`, multiplied with `g`. -/
noncomputable def momentCoef (g : Eu B.N × Eu B.N → Eu N) (b a : Fin B.N) (p : Eu B.N × Eu B.N) :
    Eu N :=
  (B.shiftR p (B.footD (p.2 + p.1) (EuclideanSpace.single b (1 : ℝ)))) a • g p

/-- The function `g` that belongs to the partial derivative of the integral. -/
noncomputable def momentD (d : S → Fin B.N → ℝ) (g : Eu B.N × Eu B.N → Eu N) (b : Fin B.N)
    (p : Eu B.N × Eu B.N) : Eu N :=
  fderiv ℝ g p (EuclideanSpace.single b (1 : ℝ), 0) +
    ∑ a, (B.ext d p.2 a • B.momentCoef g b a p - B.paramD (B.momentCoef g b a) p a)

theorem contDiff_momentCoef {g : Eu B.N × Eu B.N → Eu N} (hg : ContDiff ℝ ∞ g) (b a : Fin B.N) :
    ContDiff ℝ ∞ (B.momentCoef g b a) := by
  have h1 : ContDiff ℝ ∞ fun p : Eu B.N × Eu B.N =>
      B.shiftR p (B.footD (p.2 + p.1) (EuclideanSpace.single b (1 : ℝ))) :=
    B.contDiff_shiftR.clm_apply ((B.contDiff_footD.comp (contDiff_snd.add contDiff_fst)).clm_apply
      contDiff_const)
  exact ((EuclideanSpace.proj (𝕜 := ℝ) a).contDiff.comp h1).smul hg

theorem contDiff_momentD (d : Smth S (Fin B.N → ℝ)) {g : Eu B.N × Eu B.N → Eu N}
    (hg : ContDiff ℝ ∞ g) (b : Fin B.N) : ContDiff ℝ ∞ (B.momentD d g b) := by
  have h1 : ContDiff ℝ ∞ fun p : Eu B.N × Eu B.N =>
      fderiv ℝ g p (EuclideanSpace.single b (1 : ℝ), 0) :=
    (hg.fderiv_right (by simp)).clm_apply contDiff_const
  refine h1.add (ContDiff.sum fun a _ => ?_)
  exact ((contDiff_pi.1 ((B.contDiff_ext d.contMDiff).comp contDiff_snd) a).smul
    (B.contDiff_momentCoef hg b a)).sub
      (contDiff_pi.1 (B.contDiff_paramD (B.contDiff_momentCoef hg b a)) a)

variable {B}

theorem IsShift.continuous {s : Eu B.N} (hs : B.IsShift s) :
    Continuous fun x : S => B.ρ (B.e.1 x + s) :=
  B.smooth.continuousOn.comp_continuous (B.e.2.1.continuous.add continuous_const)
    fun x => B.subset_O (hs x).1

theorem IsShift.continuous_integrand {s : Eu B.N} (hs : B.IsShift s) (u : B.JetSpace (Eu N))
    {g : Eu B.N × Eu B.N → Eu N} (hg : Continuous g) :
    Continuous fun x : S => inner ℝ (B.jetAt u (B.ρ (B.e.1 x + s))).1 (g (s, B.e.1 x)) :=
  ((B.continuous_jetAt u).fst.comp hs.continuous).inner
    (hg.comp (continuous_const.prodMk B.e.2.1.continuous))

/-- The partial derivative of the integrand for a smooth function. -/
private theorem fderiv_integrand {s : Eu B.N} (hs : B.IsShift s) {φ ψ : Smth S (Eu N)}
    (hψ : ∀ x, ψ x = φ (B.ρ (B.e.1 x + s))) {g : Eu B.N × Eu B.N → Eu N} (hg : ContDiff ℝ ∞ g)
    (b : Fin B.N) (x : S) :
    fderiv ℝ (fun p : Eu B.N × Eu B.N => inner ℝ (B.ext φ (p.2 + p.1)) (g p)) (s, B.e.1 x)
        (EuclideanSpace.single b (1 : ℝ), 0) =
      inner ℝ (ψ x) (fderiv ℝ g (s, B.e.1 x) (EuclideanSpace.single b (1 : ℝ), 0)) +
        ∑ a, inner ℝ (B.D ψ x a) (B.momentCoef g b a (s, B.e.1 x)) := by
  have hx := (hs x).1
  have hφ : ContDiff ℝ ∞ (B.ext φ) := B.contDiff_ext φ.contMDiff
  have h1 : HasFDerivAt (fun p : Eu B.N × Eu B.N => B.ext φ (p.2 + p.1))
      (fderiv ℝ (B.ext φ) (B.e.1 x + s) ∘L
        (ContinuousLinearMap.snd ℝ (Eu B.N) (Eu B.N) + ContinuousLinearMap.fst ℝ _ _))
      (s, B.e.1 x) :=
    HasFDerivAt.comp (g := B.ext φ) (s, B.e.1 x) (hφ.differentiable (by simp) _).hasFDerivAt
      (hasFDerivAt_snd.add hasFDerivAt_fst)
  have h2 : fderiv ℝ (B.ext φ) (B.e.1 x + s) = fderiv ℝ (φ ∘ B.ρ) (B.e.1 x + s) := by
    refine Filter.EventuallyEq.fderiv_eq ?_
    filter_upwards [B.isOpen_one.mem_nhds hx] with w hw using B.ext_of_mem _ hw
  have h3 : fderiv ℝ (B.ext φ) (B.e.1 x + s) (EuclideanSpace.single b (1 : ℝ)) =
      ∑ a, (B.shiftR (s, B.e.1 x) (B.footD (B.e.1 x + s) (EuclideanSpace.single b (1 : ℝ)))) a •
        B.D ψ x a := by
    rw [h2, B.fderiv_ρ_of_mem φ hx, (hs.fderiv_eq hψ x).2]
    exact B.fderiv_comp_ρ ψ x _
  rw [fderiv_inner_apply ℝ h1.differentiableAt (hg.differentiable (by simp) _), h1.fderiv]
  beta_reduce
  rw [B.ext_of_mem _ hx, ← hψ]
  congr 1
  have h4 : (fderiv ℝ (B.ext φ) (B.e.1 x + s) ∘L
      (ContinuousLinearMap.snd ℝ (Eu B.N) (Eu B.N) + ContinuousLinearMap.fst ℝ _ _))
        (EuclideanSpace.single b (1 : ℝ), 0) =
      fderiv ℝ (B.ext φ) (B.e.1 x + s) (EuclideanSpace.single b (1 : ℝ)) := by
    simp
  rw [h4, h3, sum_inner]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [real_inner_smul_left, momentCoef, real_inner_smul_right]

/-- **The derivative of the integral** `∫ ⟨u₀ (κ_s x), g (s, e x)⟩ dμ (x)` for a smooth function
`u₀`, by integration by parts. -/
theorem hasFDerivAt_moment_toJet (μ : Measure B.Pt) [IsFiniteMeasure μ]
    {d : Smth S (Fin B.N → ℝ)} (hd : B.IsDivergence μ d) {ε : ℝ}
    (hε : ∀ s ∈ ball (0 : Eu B.N) ε, B.IsShift s) (φ : Smth S (Eu N))
    {g : Eu B.N × Eu B.N → Eu N} (hg : ContDiff ℝ ∞ g) {s : Eu B.N} (hs : s ∈ ball 0 ε) :
    HasFDerivAt (B.moment μ (B.toJet (Eu N) φ) g)
      (∑ b, B.moment μ (B.toJet (Eu N) φ) (B.momentD d g b) s •
        (EuclideanSpace.proj b : Eu B.N →L[ℝ] ℝ)) s := by
  have hjet : ∀ y : S, (B.jetAt (B.toJet (Eu N) φ) y).1 = φ y := fun y =>
    congrArg Prod.fst (B.jetAt_toJet φ y)
  let Θ : Eu B.N × Eu B.N → ℝ := fun p => inner ℝ (B.ext φ (p.2 + p.1)) (g p)
  have hΘ : ContDiff ℝ ∞ Θ :=
    ((B.contDiff_ext φ.contMDiff).comp (contDiff_snd.add contDiff_fst)).inner ℝ hg
  have h1 := B.hasFDerivAt_integral_point μ hΘ s
  have h2 : B.moment μ (B.toJet (Eu N) φ) g =ᶠ[𝓝 s] fun s => ∫ x : B.Pt, Θ (s, B.e.1 x) ∂μ := by
    filter_upwards [isOpen_ball.mem_nhds hs] with t ht
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    beta_reduce
    rw [hjet]
    change _ = inner ℝ (B.ext φ (B.e.1 x + t)) _
    rw [B.ext_of_mem _ (hε t ht x).1]
  refine (h1.congr_of_eventuallyEq h2).congr_fderiv ?_
  obtain ⟨ψ, hψ⟩ := B.exists_shift (hε s hs) φ
  have hint : Integrable (fun x : B.Pt => fderiv ℝ Θ (s, B.e.1 x) ∘L
      ContinuousLinearMap.inl ℝ (Eu B.N) (Eu B.N)) μ :=
    B.integrable_of_continuous μ (((hΘ.continuous_fderiv (by simp)).comp
      (continuous_const.prodMk B.e.2.1.continuous)).clm_comp continuous_const)
  have hge : ∀ {f : Eu B.N × Eu B.N → Eu N}, ContDiff ℝ ∞ f →
      Continuous fun x : S => f (s, B.e.1 x) := fun hf =>
    hf.continuous.comp (continuous_const.prodMk B.e.2.1.continuous)
  -- the partial derivatives
  have key : ∀ b, (∫ x : B.Pt, fderiv ℝ Θ (s, B.e.1 x) ∘L
      ContinuousLinearMap.inl ℝ (Eu B.N) (Eu B.N) ∂μ) (EuclideanSpace.single b (1 : ℝ)) =
      B.moment μ (B.toJet (Eu N) φ) (B.momentD d g b) s := by
    intro b
    let γ : Fin B.N → Smth S (Eu N) := fun a => B.atParam (B.contDiff_momentCoef hg b a) s
    have hψc := ψ.contMDiff.continuous
    have hg' : ContDiff ℝ ∞ fun p : Eu B.N × Eu B.N =>
        fderiv ℝ g p (EuclideanSpace.single b (1 : ℝ), 0) :=
      (hg.fderiv_right (by simp)).clm_apply contDiff_const
    have hi1 := B.integrable_of_continuous μ (f := fun x : S =>
      inner ℝ (ψ x) (fderiv ℝ g (s, B.e.1 x) (EuclideanSpace.single b (1 : ℝ), 0)))
      (hψc.inner (hge hg'))
    have hi2 : ∀ a, Integrable (fun x : B.Pt => inner ℝ (B.D ψ x a) (γ a x)) μ := fun a =>
      B.integrable_of_continuous μ (((continuous_apply a).comp
        (B.DS (W := Eu N) ψ).contMDiff.continuous).inner (γ a).contMDiff.continuous)
    have hi3 : ∀ a, Integrable (fun x : B.Pt => inner ℝ (ψ x) (d x a • γ a x - B.D (γ a) x a)) μ :=
      fun a => B.integrable_of_continuous μ (hψc.inner
        ((((continuous_apply a).comp d.contMDiff.continuous).smul (γ a).contMDiff.continuous).sub
          ((continuous_apply a).comp (B.DS (W := Eu N) (γ a)).contMDiff.continuous)))
    rw [ContinuousLinearMap.integral_apply hint]
    calc _ = ∫ x : B.Pt, (inner ℝ (ψ x)
          (fderiv ℝ g (s, B.e.1 x) (EuclideanSpace.single b (1 : ℝ), 0)) +
            ∑ a, inner ℝ (B.D ψ x a) (γ a x)) ∂μ :=
          integral_congr_ae (Eventually.of_forall fun x => fderiv_integrand (hε s hs) hψ hg b x)
      _ = ∫ x : B.Pt, inner ℝ (ψ x)
          (fderiv ℝ g (s, B.e.1 x) (EuclideanSpace.single b (1 : ℝ), 0)) ∂μ +
            ∑ a, ∫ x : B.Pt, inner ℝ (B.D ψ x a) (γ a x) ∂μ := by
          rw [integral_add hi1 (integrable_finsetSum _ fun a _ => hi2 a),
            integral_finsetSum _ fun a _ => hi2 a]
      _ = ∫ x : B.Pt, inner ℝ (ψ x)
          (fderiv ℝ g (s, B.e.1 x) (EuclideanSpace.single b (1 : ℝ), 0)) ∂μ +
            ∑ a, ∫ x : B.Pt, inner ℝ (ψ x) (d x a • γ a x - B.D (γ a) x a) ∂μ := by
          congr 1
          exact Finset.sum_congr rfl fun a _ => B.integral_D_inner μ hd ψ (γ a) a
      _ = ∫ x : B.Pt, (inner ℝ (ψ x)
          (fderiv ℝ g (s, B.e.1 x) (EuclideanSpace.single b (1 : ℝ), 0)) +
            ∑ a, inner ℝ (ψ x) (d x a • γ a x - B.D (γ a) x a)) ∂μ := by
          rw [integral_add hi1 (integrable_finsetSum _ fun a _ => hi3 a),
            integral_finsetSum _ fun a _ => hi3 a]
      _ = _ := by
          have hp : ∀ x : S, inner ℝ (ψ x)
              (fderiv ℝ g (s, B.e.1 x) (EuclideanSpace.single b (1 : ℝ), 0)) +
                ∑ a, inner ℝ (ψ x) (d x a • γ a x - B.D (γ a) x a) =
              inner ℝ (B.jetAt (B.toJet (Eu N) φ) (B.ρ (B.e.1 x + s))).1
                (B.momentD d g b (s, B.e.1 x)) := by
            intro x
            rw [hjet, ← hψ, momentD, inner_add_right, inner_sum]
            congr 1
            refine Finset.sum_congr rfl fun a _ => ?_
            have h5 : B.ext d (B.e.1 x) = d x := B.ext_apply _ x
            rw [B.D_atParam (B.contDiff_momentCoef hg b a) s x, h5]
            rfl
          exact integral_congr_ae (Eventually.of_forall fun x => hp x)
  ext v
  rw [AreaAux.map_sum_single _ v, _root_.sum_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [key]
  exact mul_comm _ _

private theorem norm_fst_sub_fst_le {V V' : Type*} [NormedAddCommGroup V] [NormedAddCommGroup V']
    (a b : V × V') : ‖a.1 - b.1‖ ≤ ‖a - b‖ := norm_fst_le (a - b)

/-- The integral depends continuously on the function `u₀`, uniformly in `s`. -/
theorem exists_moment_sub_le (μ : Measure B.Pt) [IsFiniteMeasure μ] {ε : ℝ}
    (hε : ∀ s ∈ ball (0 : Eu B.N) ε, B.IsShift s) {g : Eu B.N × Eu B.N → Eu N}
    (hg : Continuous g) : ∃ C : ℝ, 0 ≤ C ∧ ∀ u v : B.JetSpace (Eu N), ∀ s ∈ ball (0 : Eu B.N) ε,
      |B.moment μ u g s - B.moment μ v g s| ≤ C * ‖u - v‖ := by
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : Eu B.N) ε).prod
    (isCompact_range B.e.2.1.continuous)).exists_bound_of_continuousOn hg.continuousOn
  refine ⟨max C 0 * μ.real univ, by positivity, fun u v s hs => ?_⟩
  have h1 := hε s hs
  have h3 : ∀ y : S, ‖(B.jetAt u y).1 - (B.jetAt v y).1‖ ≤ ‖u - v‖ := by
    intro y
    have h4 : ‖(B.jetAt u y).1 - (B.jetAt v y).1‖ ≤ ‖B.jetAt u y - B.jetAt v y‖ :=
      norm_fst_sub_fst_le (B.jetAt u y) (B.jetAt v y)
    exact h4.trans (B.norm_jetAt_sub_le u v y)
  have h2 : B.moment μ u g s - B.moment μ v g s = ∫ x : B.Pt,
      inner ℝ ((B.jetAt u (B.ρ (B.e.1 x + s))).1 - (B.jetAt v (B.ρ (B.e.1 x + s))).1)
        (g (s, B.e.1 x)) ∂μ := by
    refine (integral_sub (B.integrable_of_continuous μ (h1.continuous_integrand u hg))
      (B.integrable_of_continuous μ (h1.continuous_integrand v hg))).symm.trans ?_
    exact integral_congr_ae (Eventually.of_forall fun x => (inner_sub_left _ _ _).symm)
  rw [h2, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := ‖u - v‖ * max C 0)
    (Eventually.of_forall fun x => ?_)).trans (le_of_eq (by ring))
  refine (norm_inner_le_norm _ _).trans (mul_le_mul ?_ ?_ (norm_nonneg _) (norm_nonneg _))
  · exact h3 _
  · exact (hC (s, B.e.1 x) ⟨ball_subset_closedBall hs, mem_range_self (show S from x)⟩).trans
      (le_max_left _ _)

/-- **The derivative of the integral** `∫ ⟨u₀ (κ_s x), g (s, e x)⟩ dμ (x)` for the function `u₀` of
any element of the space of jets. -/
theorem hasFDerivAt_moment (μ : Measure B.Pt) [IsFiniteMeasure μ]
    {d : Smth S (Fin B.N → ℝ)} (hd : B.IsDivergence μ d) {ε : ℝ}
    (hε : ∀ s ∈ ball (0 : Eu B.N) ε, B.IsShift s) (u : B.JetSpace (Eu N))
    {g : Eu B.N × Eu B.N → Eu N} (hg : ContDiff ℝ ∞ g) {s : Eu B.N} (hs : s ∈ ball 0 ε) :
    HasFDerivAt (B.moment μ u g) (∑ b, B.moment μ u (B.momentD d g b) s •
      (EuclideanSpace.proj b : Eu B.N →L[ℝ] ℝ)) s := by
  obtain ⟨w, hw, hlim⟩ := mem_closure_iff_seq_limit.1 (B.denseRange_toJet (W := Eu N) u)
  choose φ hφ using hw
  have hlim' : Tendsto (fun j => ‖w j - u‖) atTop (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.1 hlim
  choose C hC hCb using fun b => exists_moment_sub_le μ hε (B.contDiff_momentD d hg b).continuous
  obtain ⟨C₀, hC₀, hCb₀⟩ := exists_moment_sub_le μ hε hg.continuous
  refine hasFDerivAt_of_tendstoUniformlyOn (l := atTop) (f := fun j => B.moment μ (w j) g)
    (f' := fun j s => ∑ b, B.moment μ (w j) (B.momentD d g b) s •
      (EuclideanSpace.proj b : Eu B.N →L[ℝ] ℝ))
    (g' := fun s => ∑ b, B.moment μ u (B.momentD d g b) s •
      (EuclideanSpace.proj b : Eu B.N →L[ℝ] ℝ)) isOpen_ball ?_ (fun j t ht => ?_)
    (fun t ht => ?_) hs
  · let D : ℝ := ∑ b, C b * ‖(EuclideanSpace.proj b : Eu B.N →L[ℝ] ℝ)‖
    have h1 : Tendsto (fun j => D * ‖w j - u‖) atTop (𝓝 0) := by
      simpa using hlim'.const_mul D
    refine Metric.tendstoUniformlyOn_iff.2 fun δ hδ => ?_
    filter_upwards [h1.eventually (gt_mem_nhds hδ)] with j hj t ht
    refine lt_of_le_of_lt ?_ hj
    rw [dist_comm, dist_eq_norm, ← Finset.sum_sub_distrib, Finset.sum_mul]
    refine norm_sum_le_of_le _ fun b _ => ?_
    rw [← sub_smul, norm_smul, Real.norm_eq_abs]
    calc _ ≤ C b * ‖w j - u‖ * ‖(EuclideanSpace.proj b : Eu B.N →L[ℝ] ℝ)‖ := by
          gcongr
          exact hCb b (w j) u t ht
      _ = _ := by ring
  · have h2 := hasFDerivAt_moment_toJet μ hd hε (φ j) hg ht
    rw [hφ] at h2
    exact h2
  · refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun j => ?_)
      (by simpa using hlim'.const_mul C₀))
    rw [Real.dist_eq]
    exact hCb₀ (w j) u t ht

/-- **The integrals of translated functions are smooth functions of the translation** `s` in a ball
around `0` in which the translations have an inverse derivative, for smooth `g` and every element of
the space of jets. -/
theorem contDiffOn_moment (μ : Measure B.Pt) [IsFiniteMeasure μ]
    {d : Smth S (Fin B.N → ℝ)} (hd : B.IsDivergence μ d) {ε : ℝ}
    (hε : ∀ s ∈ ball (0 : Eu B.N) ε, B.IsShift s) (u : B.JetSpace (Eu N))
    {g : Eu B.N × Eu B.N → Eu N} (hg : ContDiff ℝ ∞ g) :
    ContDiffOn ℝ ∞ (B.moment μ u g) (ball 0 ε) := by
  have key : ∀ (n : ℕ) (g : Eu B.N × Eu B.N → Eu N), ContDiff ℝ ∞ g →
      ContDiffOn ℝ n (B.moment μ u g) (ball 0 ε) := by
    intro n
    induction n with
    | zero =>
      intro g hg
      simp only [Nat.cast_zero, contDiffOn_zero]
      exact fun s hs => (hasFDerivAt_moment μ hd hε u hg hs).continuousAt.continuousWithinAt
    | succ n ih =>
      intro g hg
      have h1 : ContDiffOn ℝ (n + 1) (B.moment μ u g) (ball 0 ε) := by
        rw [contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
        refine ⟨fun s hs => (hasFDerivAt_moment μ hd hε u hg hs).differentiableAt
          |>.differentiableWithinAt, fun h => absurd h (by simp), ?_⟩
        refine ContDiffOn.congr (f := fun s => ∑ b, B.moment μ u (B.momentD d g b) s •
          (EuclideanSpace.proj b : Eu B.N →L[ℝ] ℝ)) ?_
          fun s hs => (hasFDerivAt_moment μ hd hε u hg hs).fderiv
        exact ContDiffOn.sum fun b _ => (ih _ (B.contDiff_momentD d hg b)).smul contDiffOn_const
      exact_mod_cast h1
  exact contDiffOn_infty.2 fun n => key n g hg

end Ambient

end DistinctAreas
