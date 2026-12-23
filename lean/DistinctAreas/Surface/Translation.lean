/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Surface.ChartJet
public import DistinctAreas.Surface.AreaLagrangian

/-!
# Translations of a closed manifold in a Euclidean space

For small `s ∈ ℝ^K` the map `κ_s x = ρ (e x + s)` moves the points of `S`. The second jet of
`φ ∘ κ_s` at `x` is a linear function of the second jet of `φ` at `κ_s x`, and the other way round,
and both linear functions depend smoothly on `s` and `x`. All coefficients are smooth functions on
`ℝ^K × ℝ^K`. The inverse of `κ_s` is not used.
-/

@[expose] public section

open scoped Manifold ContDiff Topology
open Set Filter Metric

namespace DistinctAreas

section Mix

variable {K : ℕ}

/-- The change of the derivatives of a function under a linear map `A` of the directions: the new
derivative in the direction `e_b` is `∑ (A e_b)_a • q_a`. -/
noncomputable def mixL (K : ℕ) (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] :
    (Eu K →L[ℝ] Eu K) →L[ℝ] (Fin K → W) →L[ℝ] (Fin K → W) :=
  ∑ a : Fin K, ∑ b : Fin K,
    ((EuclideanSpace.proj a : Eu K →L[ℝ] ℝ) ∘L
      ContinuousLinearMap.apply ℝ (Eu K) (EuclideanSpace.single b (1 : ℝ) : Eu K)).smulRight
      ((ContinuousLinearMap.single ℝ (fun _ : Fin K => W) b) ∘L
        (ContinuousLinearMap.proj a : (Fin K → W) →L[ℝ] W))

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The formula for the change of the derivatives. -/
theorem mixL_apply (A : Eu K →L[ℝ] Eu K) (q : Fin K → W) (b : Fin K) :
    mixL K W A q b = ∑ a, (A (EuclideanSpace.single b (1 : ℝ))) a • q a := by
  simp only [mixL, _root_.sum_apply, ContinuousLinearMap.smulRight_apply, _root_.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, Finset.sum_apply,
    Pi.smul_apply, ContinuousLinearMap.single_apply, ContinuousLinearMap.proj_apply,
    Pi.single_apply, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rfl

/-- The change of the derivatives depends smoothly on the linear map and on the derivatives. -/
theorem contDiff_mixL {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E → Eu K →L[ℝ] Eu K} {q : E → Fin K → W} (hA : ContDiff ℝ ∞ A) (hq : ContDiff ℝ ∞ q) :
    ContDiff ℝ ∞ fun x => mixL K W (A x) (q x) :=
  ((mixL K W).contDiff.comp hA).clm_apply hq

/-- The change of the second jet of a function: `α` changes the derivatives, and `β` contains the
derivatives of `α`. -/
noncomputable def jetMix (α : Eu K →L[ℝ] Eu K) (β : Fin K → Eu K →L[ℝ] Eu K) :
    Jet2 K W →L[ℝ] Jet2 K W :=
  let p₁ : Jet2 K W →L[ℝ] (Fin K → W) :=
    ContinuousLinearMap.fst ℝ _ _ ∘L ContinuousLinearMap.snd ℝ _ _
  let p₂ : Jet2 K W →L[ℝ] (Fin K → Fin K → W) :=
    ContinuousLinearMap.snd ℝ _ _ ∘L ContinuousLinearMap.snd ℝ _ _
  (ContinuousLinearMap.fst ℝ _ _).prod ((mixL K W α ∘L p₁).prod
    (ContinuousLinearMap.pi fun a => mixL K W (β a) ∘L p₁ + mixL K W α ∘L
      (ContinuousLinearMap.proj a : (Fin K → Fin K → W) →L[ℝ] (Fin K → W)) ∘L
        mixL K (Fin K → W) α ∘L p₂))

/-- The formula for the change of the second jet. -/
theorem jetMix_apply (α : Eu K →L[ℝ] Eu K) (β : Fin K → Eu K →L[ℝ] Eu K) (ξ : Jet2 K W) :
    jetMix α β ξ = (ξ.1, mixL K W α ξ.2.1, fun a => mixL K W (β a) ξ.2.1 +
      mixL K W α (mixL K (Fin K → W) α ξ.2.2 a)) := rfl

/-- The change of the second jet depends smoothly on its coefficients. -/
theorem contDiff_jetMix [FiniteDimensional ℝ W] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : E → Eu K →L[ℝ] Eu K} {β : E → Fin K → Eu K →L[ℝ] Eu K} (hα : ContDiff ℝ ∞ α)
    (hβ : ContDiff ℝ ∞ β) : ContDiff ℝ ∞ fun x => jetMix (W := W) (α x) (β x) := by
  rw [contDiff_clm_apply_iff]
  intro ξ
  simp only [jetMix_apply]
  have h1 : ContDiff ℝ ∞ fun x => mixL K W (α x) := (mixL K W).contDiff.comp hα
  have h2 : ContDiff ℝ ∞ fun x => mixL K (Fin K → W) (α x) ξ.2.2 :=
    ((mixL K (Fin K → W)).contDiff.comp hα).clm_apply contDiff_const
  refine contDiff_const.prodMk ((h1.clm_apply contDiff_const).prodMk (contDiff_pi.2 fun a => ?_))
  exact (((mixL K W).contDiff.comp (contDiff_pi.1 hβ a)).clm_apply contDiff_const).add
    (h1.clm_apply (contDiff_pi.1 h2 a))

/-- Two changes of the derivatives in different places of a matrix commute. -/
theorem mixL_mixL (A : Eu K →L[ℝ] Eu K) (B : Fin K → Eu K →L[ℝ] Eu K) (q : Fin K → W)
    (r : Fin K → Fin K → W) (b : Fin K) :
    mixL K (Fin K → W) A (fun a => mixL K W (B a) q + mixL K W A (r a)) b =
      mixL K W (mixL K (Eu K →L[ℝ] Eu K) A B b) q +
        mixL K W A (mixL K (Fin K → W) A r b) := by
  rw [mixL_apply, mixL_apply, mixL_apply A r]
  simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, smul_add,
    Finset.sum_add_distrib]

private theorem exists_smooth_clm_inverse_ring (R : Type*) [NormedRing R] [NormedAlgebra ℝ R]
    [CompleteSpace R] [FiniteDimensional ℝ R] :
    ∃ J : R → R, ContDiff ℝ ∞ J ∧ ∀ᶠ A in 𝓝 (1 : R), A * J A = 1 := by
  have h1 : {A : R | IsUnit A} ∈ 𝓝 (1 : R) := Units.isOpen.mem_nhds isUnit_one
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 h1
  let χ : ContDiffBump (1 : R) := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  refine ⟨fun A => χ A • Ring.inverse A, ?_, ?_⟩
  · refine contDiff_cutoff Units.isOpen χ.contDiff ?_ fun A hA => ?_
    · rw [χ.tsupport_eq]
      exact (closedBall_subset_ball (by change ε / 2 < ε; linarith)).trans hball
    · obtain ⟨a, rfl⟩ := hA
      exact (contDiffAt_ringInverse ℝ a).contDiffWithinAt
  · filter_upwards [χ.eventuallyEq_one, h1] with A hA hu
    rw [hA, Pi.one_apply, one_smul, Ring.mul_inverse_cancel A hu]

/-- There is a smooth map on the linear maps of `ℝ^K` that is the inverse near the identity. -/
theorem exists_smooth_clm_inverse (K : ℕ) : ∃ J : (Eu K →L[ℝ] Eu K) → (Eu K →L[ℝ] Eu K),
    ContDiff ℝ ∞ J ∧ ∀ᶠ A in 𝓝 (1 : Eu K →L[ℝ] Eu K), A * J A = 1 := by
  have h1 : FiniteDimensional ℝ (Eu K →L[ℝ] Eu K) := inferInstance
  have h2 : CompleteSpace (Eu K →L[ℝ] Eu K) := FiniteDimensional.complete ℝ _
  exact exists_smooth_clm_inverse_ring _

end Mix

namespace Ambient

variable {m : ℕ} {S : ClosedManifold m} (B : Ambient S) {W : Type} [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-! ### The retraction as a smooth map of the Euclidean space -/

theorem ext_of_mem (φ : S → W) {z : Eu B.N} (hz : z ∈ B.O₁) : B.ext φ z = φ (B.ρ z) := by
  rw [ext, B.cutoff_one _ hz, one_smul]

theorem mem_O₁ (x : S) : B.e.1 x ∈ B.O₁ := B.range_subset (mem_range_self x)

/-- The map `e ∘ ρ`, multiplied with the cut-off function. -/
noncomputable def foot : Eu B.N → Eu B.N := B.ext B.e.1

theorem contDiff_foot : ContDiff ℝ ∞ B.foot := B.contDiff_ext B.e.2.1

theorem foot_of_mem {z : Eu B.N} (hz : z ∈ B.O₁) : B.foot z = B.e.1 (B.ρ z) := B.ext_of_mem _ hz

theorem foot_e (x : S) : B.foot (B.e.1 x) = B.e.1 x := B.ext_apply _ x

/-- The derivative of `e ∘ ρ`. -/
noncomputable def footD (z : Eu B.N) : Eu B.N →L[ℝ] Eu B.N := fderiv ℝ B.foot z

theorem contDiff_footD : ContDiff ℝ ∞ B.footD := B.contDiff_foot.fderiv_right (by simp)

/-- The derivative of `φ ∘ ρ` at `z` is the derivative at the point of `S` below `z`, composed with
the derivative of the retraction. -/
theorem fderiv_ρ_of_mem (φ : Smth S W) {z : Eu B.N} (hz : z ∈ B.O₁) :
    fderiv ℝ (φ ∘ B.ρ) z = fderiv ℝ (φ ∘ B.ρ) (B.e.1 (B.ρ z)) ∘L B.footD z := by
  have h1 : φ ∘ B.ρ =ᶠ[𝓝 z] (φ ∘ B.ρ) ∘ B.foot := by
    filter_upwards [B.isOpen_one.mem_nhds hz] with w hw
    simp [B.foot_of_mem hw, B.retract]
  have h2 : DifferentiableAt ℝ (φ ∘ B.ρ) (B.foot z) := by
    rw [B.foot_of_mem hz]
    exact B.differentiableAt_comp_ρ φ (B.mem_O _)
  rw [h1.fderiv_eq, fderiv_comp z h2 (B.contDiff_foot.differentiable (by simp) z),
    B.foot_of_mem hz]
  rfl

theorem fderiv_ρ_footD (φ : Smth S W) (x : S) :
    fderiv ℝ (φ ∘ B.ρ) (B.e.1 x) ∘L B.footD (B.e.1 x) = fderiv ℝ (φ ∘ B.ρ) (B.e.1 x) := by
  have h1 := B.fderiv_ρ_of_mem φ (B.mem_O₁ x)
  rw [B.retract] at h1
  exact h1.symm

/-- At the points of `S` the derivative of the retraction is a projection. -/
theorem footD_mul_footD (x : S) :
    B.footD (B.e.1 x) * B.footD (B.e.1 x) = B.footD (B.e.1 x) := by
  have h1 := B.fderiv_ρ_footD (W := Eu B.N) ⟨B.e.1, B.e.2.1⟩ x
  have h2 : (B.e.1 ∘ B.ρ) =ᶠ[𝓝 (B.e.1 x)] B.foot := by
    filter_upwards [B.isOpen_one.mem_nhds (B.mem_O₁ x)] with w hw
    exact (B.foot_of_mem hw).symm
  have h3 : fderiv ℝ (B.e.1 ∘ B.ρ) (B.e.1 x) = B.footD (B.e.1 x) := h2.fderiv_eq
  change fderiv ℝ (B.e.1 ∘ B.ρ) (B.e.1 x) ∘L B.footD (B.e.1 x) =
    fderiv ℝ (B.e.1 ∘ B.ρ) (B.e.1 x) at h1
  rw [h3] at h1
  exact h1

/-! ### Functions of a parameter and a point -/

/-- The derivatives `X_a` of a function of a parameter `s` and a point of `ℝ^K`. -/
noncomputable def paramD {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (g : E × Eu B.N → V) (p : E × Eu B.N)
    (a : Fin B.N) : V := fderiv ℝ g p (0, B.footD p.2 (EuclideanSpace.single a (1 : ℝ)))

theorem contDiff_paramD {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {g : E × Eu B.N → V} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (B.paramD g) :=
  contDiff_pi.2 fun _ => (hg.fderiv_right (by simp)).clm_apply (contDiff_const.prodMk
    ((B.contDiff_footD.comp contDiff_snd).clm_apply contDiff_const))

/-- A smooth function of a parameter and a point of `ℝ^K` as a smooth function on `S`. -/
noncomputable def atParam {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : E × Eu B.N → W}
    (hg : ContDiff ℝ ∞ g) (s : E) : Smth S W :=
  ⟨fun x => g (s, B.e.1 x), (hg.comp (contDiff_const.prodMk contDiff_id)).contMDiff.comp B.e.2.1⟩

theorem atParam_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : E × Eu B.N → W}
    (hg : ContDiff ℝ ∞ g) (s : E) (x : S) : B.atParam hg s x = g (s, B.e.1 x) := rfl

/-- The derivatives of such a function. -/
theorem D_atParam {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : E × Eu B.N → W}
    (hg : ContDiff ℝ ∞ g) (s : E) (x : S) :
    B.D (B.atParam hg s) x = B.paramD g (s, B.e.1 x) := by
  funext a
  have h1 : (B.atParam hg s ∘ B.ρ) =ᶠ[𝓝 (B.e.1 x)] fun z => g (s, B.foot z) := by
    filter_upwards [B.isOpen_one.mem_nhds (B.mem_O₁ x)] with w hw
    rw [B.foot_of_mem hw]
    rfl
  have h2 : HasFDerivAt (fun z => (s, B.foot z))
      ((0 : Eu B.N →L[ℝ] E).prod (B.footD (B.e.1 x))) (B.e.1 x) :=
    (hasFDerivAt_const s _).prodMk (B.contDiff_foot.differentiable (by simp) _).hasFDerivAt
  have h3 : HasFDerivAt g (fderiv ℝ g (s, B.e.1 x)) (s, B.foot (B.e.1 x)) := by
    rw [B.foot_e]
    exact (hg.differentiable (by simp) _).hasFDerivAt
  have h4 := (h3.comp (B.e.1 x) h2).congr_of_eventuallyEq h1
  change fderiv ℝ (B.atParam hg s ∘ B.ρ) (B.e.1 x) _ = _
  rw [h4.fderiv]
  rfl

/-! ### The translations -/

/-- The derivatives of the translation `κ_s` in the ambient space. -/
noncomputable def shiftM (p : Eu B.N × Eu B.N) : Eu B.N →L[ℝ] Eu B.N :=
  B.footD (p.2 + p.1) * B.footD p.2

/-- An isomorphism of `ℝ^K` that has the same effect as the derivative of `κ_s`. -/
noncomputable def shiftN (p : Eu B.N × Eu B.N) : Eu B.N →L[ℝ] Eu B.N :=
  B.shiftM p + (1 - B.footD (B.foot (p.2 + p.1))) * (1 - B.footD p.2)

/-- The inverse of the derivative of the translation. -/
noncomputable def shiftR (p : Eu B.N × Eu B.N) : Eu B.N →L[ℝ] Eu B.N :=
  (exists_smooth_clm_inverse B.N).choose (B.shiftN p)

/-- The derivative of the translation is smooth in `s` and the point. -/
theorem contDiff_shiftM : ContDiff ℝ ∞ B.shiftM :=
  (B.contDiff_footD.comp (contDiff_snd.add contDiff_fst)).clm_comp
    (B.contDiff_footD.comp contDiff_snd)

theorem contDiff_shiftN : ContDiff ℝ ∞ B.shiftN :=
  B.contDiff_shiftM.add ((contDiff_const.sub (B.contDiff_footD.comp (B.contDiff_foot.comp
    (contDiff_snd.add contDiff_fst)))).clm_comp
      (contDiff_const.sub (B.contDiff_footD.comp contDiff_snd)))

/-- The inverse of the derivative of the translation is smooth in `s` and the point. -/
theorem contDiff_shiftR : ContDiff ℝ ∞ B.shiftR :=
  (exists_smooth_clm_inverse B.N).choose_spec.1.comp B.contDiff_shiftN

/-- For `s = 0` the isomorphism is the identity at the points of `S`. -/
theorem shiftN_zero (x : S) : B.shiftN (0, B.e.1 x) = 1 := by
  have h1 := B.footD_mul_footD x
  simp only [shiftN, shiftM, add_zero, B.foot_e, mul_sub, sub_mul, one_mul, mul_one, h1]
  abel

/-- The vectors `s` for which the translation by `s` is defined and has an inverse derivative. -/
def IsShift (s : Eu B.N) : Prop :=
  ∀ x : S, B.e.1 x + s ∈ B.O₁ ∧ B.shiftN (s, B.e.1 x) * B.shiftR (s, B.e.1 x) = 1

/-- All small vectors have this property. -/
theorem eventually_isShift : ∀ᶠ s in 𝓝 (0 : Eu B.N), B.IsShift s := by
  have h1 : ∀ᶠ s in 𝓝 (0 : Eu B.N), ∀ x ∈ (univ : Set S),
      B.e.1 x + s ∈ B.O₁ ∧ B.shiftN (s, B.e.1 x) * B.shiftR (s, B.e.1 x) = 1 := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun x _ => ?_
    have hc : Continuous fun z : Eu B.N × S => (z.1, B.e.1 z.2) :=
      continuous_fst.prodMk (B.e.2.1.continuous.comp continuous_snd)
    have h2 : Continuous fun z : Eu B.N × S => B.e.1 z.2 + z.1 :=
      (B.e.2.1.continuous.comp continuous_snd).add continuous_fst
    refine (h2.continuousAt.eventually (B.isOpen_one.mem_nhds ?_)).and ?_
    · simpa using B.mem_O₁ x
    · refine (B.contDiff_shiftN.continuous.comp hc).continuousAt.eventually
        (p := fun A => A * (exists_smooth_clm_inverse B.N).choose A = 1) ?_
      rw [Function.comp_apply, B.shiftN_zero]
      exact (exists_smooth_clm_inverse B.N).choose_spec.2
  exact h1.mono fun s hs x => hs x (mem_univ x)

/-- The function `φ ∘ κ_s`. -/
theorem exists_shift {s : Eu B.N} (hs : B.IsShift s) (φ : Smth S W) :
    ∃ ψ : Smth S W, ∀ x, ψ x = φ (B.ρ (B.e.1 x + s)) := by
  refine ⟨⟨fun x => φ (B.ρ (B.e.1 x + s)), fun x => ?_⟩, fun x => rfl⟩
  have h1 : ContDiffAt ℝ ∞ (φ ∘ B.ρ) (B.e.1 x + s) :=
    (B.contDiffOn_comp_ρ φ).contDiffAt (B.isOpen.mem_nhds (B.subset_O (hs x).1))
  have h2 : ContDiffAt ℝ ∞ (fun z => (φ ∘ B.ρ) (z + s)) (B.e.1 x) :=
    ContDiffAt.comp (g := φ ∘ B.ρ) (B.e.1 x) h1 (contDiffAt_id.add contDiffAt_const)
  exact ContMDiffAt.comp x (I' := 𝓡 B.N) (g := fun z => (φ ∘ B.ρ) (z + s)) h2.contMDiffAt
    (B.e.2.1 x)

variable {B}

/-- **The chain rule for the translations**, in both directions. -/
theorem IsShift.fderiv_eq {s : Eu B.N} (hs : B.IsShift s) {φ ψ : Smth S W}
    (h : ∀ x, ψ x = φ (B.ρ (B.e.1 x + s))) (x : S) :
    fderiv ℝ (ψ ∘ B.ρ) (B.e.1 x) =
        fderiv ℝ (φ ∘ B.ρ) (B.e.1 (B.ρ (B.e.1 x + s))) ∘L B.shiftM (s, B.e.1 x) ∧
      fderiv ℝ (φ ∘ B.ρ) (B.e.1 (B.ρ (B.e.1 x + s))) =
        fderiv ℝ (ψ ∘ B.ρ) (B.e.1 x) ∘L B.shiftR (s, B.e.1 x) := by
  set T := fderiv ℝ (φ ∘ B.ρ) (B.e.1 (B.ρ (B.e.1 x + s))) with hT
  have hx := (hs x).1
  have h1 : fderiv ℝ (ψ ∘ B.ρ) (B.e.1 x) = T ∘L B.shiftM (s, B.e.1 x) := by
    have h2 : ψ ∘ B.ρ =ᶠ[𝓝 (B.e.1 x)] fun z => (φ ∘ B.ρ) (B.foot z + s) := by
      filter_upwards [B.isOpen_one.mem_nhds (B.mem_O₁ x)] with w hw
      rw [B.foot_of_mem hw, Function.comp_apply, h]
      rfl
    have h3 : HasFDerivAt (fun z => B.foot z + s) (B.footD (B.e.1 x)) (B.e.1 x) :=
      (B.contDiff_foot.differentiable (by simp) _).hasFDerivAt.add_const s
    have h4 : HasFDerivAt (φ ∘ B.ρ) (fderiv ℝ (φ ∘ B.ρ) (B.e.1 x + s))
        (B.foot (B.e.1 x) + s) := by
      rw [B.foot_e]
      exact (B.differentiableAt_comp_ρ φ (B.subset_O hx)).hasFDerivAt
    rw [((h4.comp (B.e.1 x) h3).congr_of_eventuallyEq h2).fderiv, B.fderiv_ρ_of_mem φ hx]
    rfl
  refine ⟨h1, ?_⟩
  have h5 : T ∘L (1 - B.footD (B.foot (B.e.1 x + s))) = 0 := by
    have h6 := B.fderiv_ρ_footD φ (B.ρ (B.e.1 x + s))
    rw [B.foot_of_mem hx, ContinuousLinearMap.comp_sub, h6]
    exact sub_self _
  have h7 : T ∘L B.shiftN (s, B.e.1 x) = fderiv ℝ (ψ ∘ B.ρ) (B.e.1 x) := by
    rw [shiftN, ContinuousLinearMap.comp_add, ← h1]
    change _ + (T ∘L (1 - B.footD (B.foot (B.e.1 x + s)))) ∘L _ = _
    rw [h5, ContinuousLinearMap.zero_comp, add_zero]
  rw [← h7, ContinuousLinearMap.comp_assoc]
  change T = T ∘L (B.shiftN (s, B.e.1 x) * B.shiftR (s, B.e.1 x))
  rw [(hs x).2]
  rfl

/-- The derivatives `X_a` under the translations. -/
theorem IsShift.D_eq {s : Eu B.N} (hs : B.IsShift s) {φ ψ : Smth S W}
    (h : ∀ x, ψ x = φ (B.ρ (B.e.1 x + s))) (x : S) :
    B.D ψ x = mixL B.N W (B.shiftM (s, B.e.1 x)) (B.D φ (B.ρ (B.e.1 x + s))) ∧
      B.D φ (B.ρ (B.e.1 x + s)) = mixL B.N W (B.shiftR (s, B.e.1 x)) (B.D ψ x) := by
  obtain ⟨h1, h2⟩ := hs.fderiv_eq h x
  refine ⟨funext fun b => ?_, funext fun b => ?_⟩
  · rw [mixL_apply]
    change fderiv ℝ (ψ ∘ B.ρ) (B.e.1 x) _ = _
    rw [h1]
    exact AreaAux.map_sum_single (fderiv ℝ (φ ∘ B.ρ) (B.e.1 (B.ρ (B.e.1 x + s))))
      (B.shiftM (s, B.e.1 x) (EuclideanSpace.single b (1 : ℝ)))
  · rw [mixL_apply]
    change fderiv ℝ (φ ∘ B.ρ) (B.e.1 (B.ρ (B.e.1 x + s))) _ = _
    rw [h2]
    exact AreaAux.map_sum_single (fderiv ℝ (ψ ∘ B.ρ) (B.e.1 x))
      (B.shiftR (s, B.e.1 x) (EuclideanSpace.single b (1 : ℝ)))

variable (B)

/-- The linear map that gives the jet of `φ ∘ κ_s` at `x`. -/
noncomputable def shiftJet (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W]
    (p : Eu B.N × Eu B.N) : Jet2 B.N W →L[ℝ] Jet2 B.N W :=
  jetMix (B.shiftM p) (B.paramD B.shiftM p)

/-- The linear map that gives the jet of `φ` at `κ_s x`. -/
noncomputable def shiftJetInv (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W]
    (p : Eu B.N × Eu B.N) : Jet2 B.N W →L[ℝ] Jet2 B.N W :=
  jetMix (B.shiftR p) (mixL B.N (Eu B.N →L[ℝ] Eu B.N) (B.shiftR p) (B.paramD B.shiftR p))

theorem contDiff_shiftJet [FiniteDimensional ℝ W] : ContDiff ℝ ∞ (B.shiftJet W) :=
  contDiff_jetMix B.contDiff_shiftM (B.contDiff_paramD B.contDiff_shiftM)

theorem contDiff_shiftJetInv [FiniteDimensional ℝ W] : ContDiff ℝ ∞ (B.shiftJetInv W) :=
  contDiff_jetMix B.contDiff_shiftR
    (contDiff_mixL B.contDiff_shiftR (B.contDiff_paramD B.contDiff_shiftR))

variable {B}

/-- **The second jets under the translations.** -/
theorem IsShift.jet2_eq {s : Eu B.N} (hs : B.IsShift s) {φ ψ : Smth S W}
    (h : ∀ x, ψ x = φ (B.ρ (B.e.1 x + s))) (x : S) :
    B.jet2 ψ x = B.shiftJet W (s, B.e.1 x) (B.jet2 φ (B.ρ (B.e.1 x + s))) ∧
      B.jet2 φ (B.ρ (B.e.1 x + s)) = B.shiftJetInv W (s, B.e.1 x) (B.jet2 ψ x) := by
  obtain ⟨θ, hθ⟩ := B.exists_shift hs (B.DS (W := W) φ)
  have h1 : B.D ψ = fun x => mixL B.N W (B.atParam B.contDiff_shiftM s x) (θ x) :=
    funext fun x => (hs.D_eq h x).1.trans (by rw [hθ]; rfl)
  have h2 : (θ : S → Fin B.N → W) =
      fun x => mixL B.N W (B.atParam B.contDiff_shiftR s x) (B.DS (W := W) ψ x) :=
    funext fun x => (hθ x).trans (hs.D_eq h x).2
  obtain ⟨h3, h4⟩ := hs.D_eq hθ x
  have h5 : B.D (B.D ψ) x = fun a =>
      mixL B.N W (B.paramD B.shiftM (s, B.e.1 x) a) (θ x) +
        mixL B.N W (B.shiftM (s, B.e.1 x)) (B.D θ x a) := by
    funext a
    rw [h1, B.D_bilinear (mixL B.N W) (B.atParam B.contDiff_shiftM s) θ x a, B.D_atParam]
    rfl
  have h6 : B.D θ x = fun a =>
      mixL B.N W (B.paramD B.shiftR (s, B.e.1 x) a) (B.D ψ x) +
        mixL B.N W (B.shiftR (s, B.e.1 x)) (B.D (B.D ψ) x a) := by
    funext a
    conv_lhs => rw [h2]
    rw [B.D_bilinear (mixL B.N W) (B.atParam B.contDiff_shiftR s) (B.DS (W := W) ψ) x a,
      B.D_atParam]
    rfl
  constructor
  · refine Prod.ext (h x) (Prod.ext (hs.D_eq h x).1 ?_)
    change B.D (B.D ψ) x = _
    rw [h5, h3, hθ]
    rfl
  · refine Prod.ext (h x).symm (Prod.ext (hs.D_eq h x).2 ?_)
    change B.D (B.DS (W := W) φ) (B.ρ (B.e.1 x + s)) = _
    rw [h4, h6]
    exact funext fun b => mixL_mixL (B.shiftR (s, B.e.1 x)) (B.paramD B.shiftR (s, B.e.1 x))
      (B.D ψ x) (B.D (B.D ψ) x) b

end Ambient

end DistinctAreas
