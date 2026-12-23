/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Analysis.CurveOfZeros
public import DistinctAreas.Surface.TranslatedMoments

/-!
# Critical points with a Fredholm derivative are smooth

Let `u` be an element of the space of jets at which the gradient of a functional with a smooth
Lagrangian vanishes, and let the derivative of the gradient at `u` be a Fredholm operator. Then `u`
is the jet of a smooth function. We apply the implicit function theorem to the translated functions
`u ∘ κ_s`, where `κ_s x = ρ (e x + s)`: they depend smoothly on `s`, so `u` is smooth. No theorem
about the regularity of solutions of elliptic equations is used.
-/

@[expose] public section

open scoped Manifold ContDiff Topology BoundedContinuousFunction
open MeasureTheory Set Filter Metric

namespace DistinctAreas

namespace Ambient

variable {m N : ℕ} {S : ClosedManifold m} (B : Ambient S)

/-- An element of the space of jets is zero if its integrals against all smooth functions vanish. -/
theorem jet_eq_zero_of_pairing (μ : Measure B.Pt) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    {v : B.JetSpace (Eu N)}
    (h : ∀ η : Smth S (Eu N), B.pairing μ (B.toGrad (Eu N) η) v = 0) : v = 0 := by
  obtain ⟨L, hL⟩ := B.exists_jetOp (W := Eu N) (ContinuousLinearMap.fst ℝ _ _)
  have h1 : L v = 0 := by
    refine B.gradient_unique μ fun φ => ?_
    rw [map_zero, _root_.zero_apply, ← h φ, B.pairing_apply, B.pairing_apply]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    beta_reduce
    rw [hL, real_inner_comm, B.gradAt_toGrad φ x, B.jet1At_toJet φ x]
    rfl
  have h2 : ∀ x : S, (0 : Smth S (Eu N)) x = B.jetFun v x := by
    intro x
    have h3 := hL v x
    rw [h1] at h3
    exact h3
  rw [B.eq_toJet_of_smooth v h2, map_zero]

/-- The value of the function of a jet at a point, as a continuous linear map. -/
noncomputable def jetEval (x : S) : B.JetSpace (Eu N) →L[ℝ] Eu N :=
  ContinuousLinearMap.fst ℝ _ _ ∘L
    (BoundedContinuousFunction.evalCLM ℝ (β := Jet2 B.N (Eu N)) (show B.Pt from x)) ∘L
      B.holFun _ ∘L B.jetIncl (Eu N)

theorem jetEval_apply (x : S) (u : B.JetSpace (Eu N)) : B.jetEval x u = B.jetFun u x := rfl

/-- If the translated functions `u ∘ κ_s` depend smoothly on `s`, then `u` is smooth. -/
theorem contMDiff_of_shift (u : B.JetSpace (Eu N)) {v : Eu B.N → B.JetSpace (Eu N)}
    (hv : ContDiffAt ℝ ∞ v 0)
    (h : ∀ᶠ s in 𝓝 (0 : Eu B.N), ∀ x : S, B.jetFun (v s) x = B.jetFun u (B.ρ (B.e.1 x + s))) :
    ContMDiff (𝓡 m) 𝓘(ℝ, Eu N) ∞ (B.jetFun u) := by
  intro x
  have h1 : ContMDiffAt (𝓡 m) (𝓡 B.N) ∞ (fun y : S => B.e.1 y - B.e.1 x) x :=
    (B.e.2.1 x).sub contMDiffAt_const
  have h2 : ContDiffAt ℝ ∞ (fun s => B.jetEval x (v s)) (B.e.1 x - B.e.1 x) := by
    rw [sub_self]
    exact (B.jetEval x).contDiff.contDiffAt.comp (0 : Eu B.N) hv
  have h3 := ContMDiffAt.comp x (g := fun s => B.jetEval x (v s)) h2.contMDiffAt h1
  refine h3.congr_of_eventuallyEq ?_
  have h4 : Tendsto (fun y : S => B.e.1 y - B.e.1 x) (𝓝 x) (𝓝 0) := by
    have h5 := h1.continuousAt
    rw [ContinuousAt, sub_self] at h5
    exact h5
  filter_upwards [h4.eventually h] with y hy
  rw [Function.comp_apply, B.jetEval_apply, hy, add_sub_cancel, B.retract]

/-- **Critical points with a Fredholm derivative of the gradient are smooth.** Let `μ` be a finite
measure on `S` that is positive on nonempty open sets and for which the fields `X_a` have a smooth
divergence. Let `G` be the gradient of the functional with the smooth Lagrangian `ℓ`. If `G u = 0`
and the derivative of `G` at `u` is a Fredholm operator, then `u` is the jet of a smooth
function. -/
theorem exists_smooth_of_isFredholm (μ : Measure B.Pt) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    {d : Smth S (Fin B.N → ℝ)} (hd : B.IsDivergence μ d) {ℓ : Eu B.N × Jet1 B.N (Eu N) → ℝ}
    (hℓ : ContDiff ℝ ∞ ℓ) {G : B.JetSpace (Eu N) → B.GradSpace (Eu N)}
    (hG : ∀ u v, fderiv ℝ (B.lagEnergy μ ℓ) u v = B.pairing μ (G u) v) {u : B.JetSpace (Eu N)}
    (hu : G u = 0) (hfred : (fderiv ℝ G u).IsFredholm) :
    ∃ φ : Smth S (Eu N), u = B.toJet (Eu N) φ := by
  obtain ⟨b, hb, hbG⟩ := B.exists_lagGrad_pointwise μ hd hℓ
  have hGb : ∀ w (x : S), B.gradAt (G w) x = b (B.e.1 x, B.jetAt w x) := hbG G hG
  obtain ⟨H, hH, hHv⟩ := B.exists_shifted_equation hb
  have hH0 : ∀ w, H (0, w) = G w := by
    intro w
    have h1 : ∀ x : S, B.gradAt (H (0, w)) x = B.gradAt (G w) x := by
      intro x
      rw [hHv 0 w x, hGb, add_zero, B.foot_e, (B.shiftJet_zero w x).2]
    exact B.grad_ext h1
  obtain ⟨v, hv0, hvc, hvs⟩ := B.exists_shift_family u
  -- the translated functions are zeros
  have hz : ∀ᶠ s in 𝓝 (0 : Eu B.N), H (s, v s) = 0 := by
    filter_upwards [hvs] with s hs
    have h1 : ∀ x : S, B.gradAt (H (s, v s)) x = B.gradAt (0 : B.GradSpace (Eu N)) x := by
      intro x
      rw [hHv s (v s) x, hs.2 x, hs.1.shiftJetInv_shiftJet u x, B.foot_of_mem (hs.1 x).1, ← hGb, hu]
      rfl
    exact B.grad_ext h1
  have hJ : fderiv ℝ H (0, u) ∘L .inr ℝ (Eu B.N) (B.JetSpace (Eu N)) = fderiv ℝ G u := by
    have h1 : HasFDerivAt (fun w => H (0, w))
        (fderiv ℝ H (0, u) ∘L .inr ℝ (Eu B.N) (B.JetSpace (Eu N))) u :=
      (hH.differentiable (by simp) _).hasFDerivAt.comp u (hasFDerivAt_prodMk_right 0 u)
    rw [funext hH0] at h1
    exact h1.fderiv.symm
  -- the projection onto the kernel
  have : FiniteDimensional ℝ (fderiv ℝ G u).ker := hfred.finite_ker
  let f : Smth S (Eu N) → B.JetSpace (Eu N) →L[ℝ] ℝ := fun η => B.pairing μ (B.toGrad (Eu N) η)
  obtain ⟨J, w, hw⟩ := exists_projection_of_separating (fderiv ℝ G u).ker f
    fun v _ hv => B.jet_eq_zero_of_pairing μ hv
  let Q : B.JetSpace (Eu N) →L[ℝ] (fderiv ℝ G u).ker := ∑ j : J, (f j).smulRight (w j)
  have hQ : ∀ v, Q v = ∑ j : J, f j v • w j := fun v => by simp [Q, _root_.sum_apply]
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hvs
  have hq : ContDiffOn ℝ ∞ (fun s => Q (v s)) (ball 0 ε) := by
    simp only [hQ]
    refine ContDiffOn.sum fun j _ => ?_
    suffices h : ContDiffOn ℝ ∞ (fun s => f j (v s)) (ball 0 ε) from h.smul contDiffOn_const
    have hg : ContDiff ℝ ∞ fun p : Eu B.N × Eu B.N => B.ext (j : Smth S (Eu N)) p.2 :=
      (B.contDiff_ext (j : Smth S (Eu N)).contMDiff).comp contDiff_snd
    refine (contDiffOn_moment μ hd (fun s hs => (hball s hs).1) u hg).congr fun s hs => ?_
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have h1 : (B.jet1At (v s) x).1 = (B.jetAt u (B.ρ (B.e.1 x + s))).1 :=
      congrArg Prod.fst ((hball s hs).2 x)
    have h2 : B.ext (j : Smth S (Eu N)) (B.e.1 x) = (j : Smth S (Eu N)) x := B.ext_apply _ x
    beta_reduce
    rw [h1, h2, B.gradAt_toGrad (j : Smth S (Eu N)) x, real_inner_comm]
  have hsm : ContDiffAt ℝ ∞ v 0 := contDiffAt_of_zeros hH ((hH0 u).trans hu) hJ hfred Q
    (fun k => (hQ k).trans (hw k)) hv0 hvc hz isOpen_ball (mem_ball_self hε) hq
  have h1 := B.contMDiff_of_shift u hsm
    (hvs.mono fun s hs x => (congrArg Prod.fst (hs.2 x)).trans rfl)
  exact ⟨⟨B.jetFun u, h1⟩, B.eq_toJet_of_smooth u fun _ => rfl⟩

end Ambient

end DistinctAreas
