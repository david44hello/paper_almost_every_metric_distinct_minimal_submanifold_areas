/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Surface.NormalZero

/-!
# Scalar products adapted to a graph

Let `G = F₀ + φ` with a small function `φ`. The normal spaces of `F₀` are complements of the tangent
spaces of `G`. We construct a smooth field of scalar products such that they are the orthogonal
complements of the tangent spaces of `G`. So the theorem on normal graphs over `G` gives graphs in
the directions of the normal spaces of `F₀`.
-/

@[expose] public section

open scoped Manifold ContDiff Topology
open MeasureTheory Set Filter Metric

namespace DistinctAreas

section Operator

variable {K N : ℕ}

/-- The operator `w ↦ ∑ g a a' b (T a, w) T' a'`. -/
noncomputable def liftOp (q : BForm (Eu N) × (Fin K → Eu N) × (Fin K → Eu N) ×
    (Fin K → Fin K → ℝ)) : Eu N →L[ℝ] Eu N :=
  ∑ a, ∑ a', q.2.2.2 a a' • (BForm.bil q.1 (q.2.1 a)).smulRight (q.2.2.1 a')

theorem liftOp_apply (q : BForm (Eu N) × (Fin K → Eu N) × (Fin K → Eu N) × (Fin K → Fin K → ℝ))
    (w : Eu N) :
    liftOp q w = ∑ a, ∑ a', q.2.2.2 a a' • BForm.bil q.1 (q.2.1 a) w • q.2.2.1 a' := by
  simp [liftOp, _root_.sum_apply]

theorem contDiff_liftOp : ContDiff ℝ ∞ (liftOp (N := N) (K := K)) := by
  rw [contDiff_clm_apply_iff]
  intro w
  simp only [liftOp_apply]
  refine ContDiff.sum fun a _ => ContDiff.sum fun a' _ => ?_
  have h1 : ContDiff ℝ ∞ fun q : BForm (Eu N) × (Fin K → Eu N) × (Fin K → Eu N) ×
      (Fin K → Fin K → ℝ) => q.2.1 a := contDiff_pi.1 contDiff_snd.fst a
  have h2 : ContDiff ℝ ∞ fun q : BForm (Eu N) × (Fin K → Eu N) × (Fin K → Eu N) ×
      (Fin K → Fin K → ℝ) => q.2.2.1 a' := contDiff_pi.1 contDiff_snd.snd.fst a'
  have h3 : ContDiff ℝ ∞ fun q : BForm (Eu N) × (Fin K → Eu N) × (Fin K → Eu N) ×
      (Fin K → Fin K → ℝ) => q.2.2.2 a a' :=
    contDiff_pi.1 (contDiff_pi.1 contDiff_snd.snd.snd a) a'
  have h4 : ContDiff ℝ ∞ fun q : BForm (Eu N) × (Fin K → Eu N) × (Fin K → Eu N) ×
      (Fin K → Fin K → ℝ) => BForm.bil q.1 := (BForm.bil (V := Eu N)).contDiff.comp contDiff_fst
  exact h3.smul (((h4.clm_apply h1).clm_apply contDiff_const).smul h2)

/-- The scalar product `b (T v, T w)`. -/
noncomputable def movedForm (q : (Eu N →L[ℝ] Eu N) × BForm (Eu N)) : Eu N →L[ℝ] Eu N →L[ℝ] ℝ :=
  pairing q.1 (BForm.bil q.2) ∘L q.1

theorem movedForm_apply (q : (Eu N →L[ℝ] Eu N) × BForm (Eu N)) (v w : Eu N) :
    movedForm q v w = BForm.bil q.2 (q.1 v) (q.1 w) := rfl

theorem contDiff_movedForm : ContDiff ℝ ∞ (movedForm (N := N)) := by
  rw [contDiff_iff_contDiffAt]
  intro q
  have h1 : ContDiffAt ℝ ∞ (fun q : (Eu N →L[ℝ] Eu N) × BForm (Eu N) => BForm.bil q.2) q :=
    ((BForm.bil (V := Eu N)).contDiff.comp contDiff_snd).contDiffAt
  exact (contDiffAt_pairing contDiffAt_fst h1).clm_comp contDiffAt_fst

end Operator

section Inverse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The linear maps near the identity are invertible. -/
theorem eventually_isUnit_clm : ∀ᶠ T : E →L[ℝ] E in 𝓝 1, IsUnit T :=
  Units.isOpen.mem_nhds isUnit_one

/-- The inverse is a smooth function of an invertible linear map. -/
theorem contDiffAt_inverse_clm {T : E →L[ℝ] E} (hT : IsUnit T) :
    ContDiffAt ℝ ∞ (Ring.inverse : (E →L[ℝ] E) → E →L[ℝ] E) T := by
  obtain ⟨u, rfl⟩ := hT
  exact contDiffAt_ringInverse ℝ u

end Inverse

namespace Base

variable {m n : ℕ} {M : ClosedManifold n} {S : ClosedManifold m} (𝓑 : Base M S)

/-- The coefficients of the inverse metric in the global frame. -/
noncomputable def invG (x : S) (a a' : Fin 𝓑.B.N) : ℝ :=
  (AreaAux.matG 𝓑.B 𝓑.pull (AreaAux.emb 𝓑.B x))⁻¹ a a'

/-- The coefficients of the inverse metric are smooth. -/
theorem contMDiff_invG : ContMDiff (𝓡 m) 𝓘(ℝ, Fin 𝓑.B.N → Fin 𝓑.B.N → ℝ) ∞ 𝓑.invG := by
  have h2 : ContDiff ℝ ∞ fun z : Eu 𝓑.B.N => fun a a' => (AreaAux.matG 𝓑.B 𝓑.pull z)⁻¹ a a' :=
    contDiff_pi.2 fun a => contDiff_pi.2 fun a' => AreaAux.contDiff_inv 𝓑.contDiff_matG
      (AreaAux.matG_det_ne_zero 𝓑.B 𝓑.pull_mem_Met) a a'
  exact h2.comp_contMDiff 𝓑.B.e.2.1

/-- The operator that maps a tangent vector `dF₀ v` to `dφ v`, if `C` are the derivatives of `φ`. -/
noncomputable def tilt (x : S) (C : Fin 𝓑.B.N → Eu 𝓑.A.N) : Eu 𝓑.A.N →L[ℝ] Eu 𝓑.A.N :=
  liftOp (𝓑.scal x, 𝓑.B.D 𝓑.F₀ x, C, 𝓑.invG x)

theorem tilt_apply (x : S) (C : Fin 𝓑.B.N → Eu 𝓑.A.N) (w : Eu 𝓑.A.N) : 𝓑.tilt x C w =
    ∑ a, ∑ a', 𝓑.invG x a a' • BForm.bil (𝓑.scal x) (𝓑.B.D 𝓑.F₀ x a) w • C a' := liftOp_apply _ w

theorem tilt_zero (x : S) : 𝓑.tilt x 0 = 0 := by
  ext1 w
  rw [tilt_apply]
  simp

/-- The operator vanishes on the normal vectors. -/
theorem tilt_normal (x : S) (C : Fin 𝓑.B.N → Eu 𝓑.A.N) {w : Eu 𝓑.A.N} (hw : 𝓑.P x w = w) :
    𝓑.tilt x C w = 0 := by
  rw [tilt_apply]
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun a' _ => ?_
  have h1 : BForm.bil (𝓑.scal x) (𝓑.B.D 𝓑.F₀ x a) w = 0 := by
    rw [AreaAux.D_eq 𝓑.B 𝓑.F₀.contMDiff, ← hw]
    exact (𝓑.isNormalProj_P x).2.1 _ w
  rw [h1, zero_smul, smul_zero]

/-- The operator maps `dF₀ v` to `dφ v`. -/
theorem tilt_tangent (φ : Smth S (Eu 𝓑.A.N)) (x : S) (v : Eu m) :
    𝓑.tilt x (𝓑.B.D φ x) (AreaAux.dS 𝓑.F₀ x v) = AreaAux.dS φ x v := by
  have hdet : IsUnit (AreaAux.matH 𝓑.pull x).det :=
    (posDef_form 𝓑.pull_mem_Met x).det_pos.ne'.isUnit
  have key : ∀ k : Fin m, 𝓑.tilt x (𝓑.B.D φ x)
      (AreaAux.dS 𝓑.F₀ x (EuclideanSpace.single k (1 : ℝ))) =
        AreaAux.dS φ x (EuclideanSpace.single k (1 : ℝ)) := by
    intro k
    set w := AreaAux.dS 𝓑.F₀ x (EuclideanSpace.single k (1 : ℝ)) with hw
    rw [tilt_apply]
    have h1 := AreaAux.sum_frame 𝓑.B 𝓑.pull_mem_Met
      ((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] Eu 𝓑.A.N →L[ℝ] Eu 𝓑.A.N) ∘L
        (BForm.bil (𝓑.scal x)).flip w) 𝓑.F₀.contMDiff φ.contMDiff x
    refine Eq.trans h1 ?_
    have h2 : ∀ i j : Fin m, (AreaAux.matH 𝓑.pull x)⁻¹ i j •
        ((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] Eu 𝓑.A.N →L[ℝ] Eu 𝓑.A.N) ∘L
          (BForm.bil (𝓑.scal x)).flip w) (AreaAux.dS 𝓑.F₀ x (EuclideanSpace.single i (1 : ℝ)))
            (AreaAux.dS φ x (EuclideanSpace.single j (1 : ℝ))) =
        (AreaAux.matH 𝓑.pull x k i * (AreaAux.matH 𝓑.pull x)⁻¹ i j) •
          AreaAux.dS φ x (EuclideanSpace.single j (1 : ℝ)) := by
      intro i j
      have h3 : BForm.bil (𝓑.scal x) (AreaAux.dS 𝓑.F₀ x (EuclideanSpace.single i (1 : ℝ))) w =
          AreaAux.matH 𝓑.pull x k i := by
        rw [hw, 𝓑.scal_symm, ← 𝓑.form_pull_scal]
        rfl
      change (AreaAux.matH 𝓑.pull x)⁻¹ i j •
        BForm.bil (𝓑.scal x) (AreaAux.dS 𝓑.F₀ x (EuclideanSpace.single i (1 : ℝ))) w •
          AreaAux.dS φ x (EuclideanSpace.single j (1 : ℝ)) = _
      rw [h3, smul_smul, mul_comm]
    simp only [h2]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, ← Matrix.mul_apply, Matrix.mul_nonsing_inv _ hdet]
    simp [Matrix.one_apply]
  rw [AreaAux.map_sum_single (AreaAux.dS 𝓑.F₀ x) v, map_sum, AreaAux.map_sum_single
    (AreaAux.dS φ x) v]
  exact Finset.sum_congr rfl fun k _ => by rw [map_smul, key]

/-- For small derivatives the operator `1 + tilt` is invertible at every point. -/
theorem eventually_isUnit_tilt : ∀ᶠ C : Fin 𝓑.B.N → Eu 𝓑.A.N in 𝓝 0, ∀ x ∈ (univ : Set S),
    IsUnit (1 + 𝓑.tilt x C) := by
  refine isCompact_univ.eventually_forall_of_forall_eventually fun x _ => ?_
  have h1 : Continuous fun z : (Fin 𝓑.B.N → Eu 𝓑.A.N) × S => 1 + 𝓑.tilt z.2 z.1 := by
    refine continuous_const.add (contDiff_liftOp.continuous.comp ?_)
    exact (𝓑.scal.contMDiff.continuous.comp continuous_snd).prodMk
      (((𝓑.B.contMDiff_D 𝓑.F₀.contMDiff).continuous.comp continuous_snd).prodMk
        (continuous_fst.prodMk (𝓑.contMDiff_invG.continuous.comp continuous_snd)))
  have h2 : Tendsto (fun z : (Fin 𝓑.B.N → Eu 𝓑.A.N) × S => 1 + 𝓑.tilt z.2 z.1) (𝓝 (0, x))
      (𝓝 1) := by
    have h3 := h1.tendsto (0, x)
    rw [tilt_zero, add_zero] at h3
    exact h3
  exact h2.eventually eventually_isUnit_clm

/-- **Scalar products adapted to a graph.** For a small function `φ` there is a smooth field of
scalar products for which every vector orthogonal to the tangent space of `F₀ + φ` is normal to
`F₀`. -/
theorem exists_adapted_form : ∃ r > (0 : ℝ), ∀ φ : Smth S (Eu 𝓑.A.N),
    ‖𝓑.B.toJet (Eu 𝓑.A.N) φ‖ < r → ∃ A' : S → Eu 𝓑.A.N →L[ℝ] Eu 𝓑.A.N →L[ℝ] ℝ,
      ContMDiff (𝓡 m) 𝓘(ℝ, Eu 𝓑.A.N →L[ℝ] Eu 𝓑.A.N →L[ℝ] ℝ) ∞ A' ∧
      (∀ x v w, A' x v w = A' x w v) ∧ (∀ x v, v ≠ 0 → 0 < A' x v v) ∧
      ∀ x w, (∀ v : Eu m, A' x (AreaAux.dS 𝓑.F₀ x v + AreaAux.dS φ x v) w = 0) → 𝓑.P x w = w := by
  obtain ⟨r, hr, hunit⟩ := Metric.eventually_nhds_iff.1 𝓑.eventually_isUnit_tilt
  refine ⟨r, hr, fun φ hφ => ?_⟩
  let T : S → Eu 𝓑.A.N →L[ℝ] Eu 𝓑.A.N := fun x => 1 + 𝓑.tilt x (𝓑.B.D φ x)
  have hT : ContMDiff (𝓡 m) 𝓘(ℝ, Eu 𝓑.A.N →L[ℝ] Eu 𝓑.A.N) ∞ T := by
    refine contMDiff_const.add (contDiff_liftOp.comp_contMDiff ?_)
    exact 𝓑.scal.contMDiff.prodMk_space ((𝓑.B.contMDiff_D 𝓑.F₀.contMDiff).prodMk_space
      ((𝓑.B.contMDiff_D φ.contMDiff).prodMk_space 𝓑.contMDiff_invG))
  have hU : ∀ x, IsUnit (T x) := by
    intro x
    refine hunit ?_ x (mem_univ x)
    rw [dist_zero_right]
    exact ((norm_snd_le (𝓑.B.jet1 φ x)).trans (𝓑.B.norm_jet1_le φ x)).trans_lt hφ
  let R : S → Eu 𝓑.A.N →L[ℝ] Eu 𝓑.A.N := fun x => Ring.inverse (T x)
  have hR : ContMDiff (𝓡 m) 𝓘(ℝ, Eu 𝓑.A.N →L[ℝ] Eu 𝓑.A.N) ∞ R := by
    intro x
    exact (contDiffAt_inverse_clm (hU x)).contMDiffAt.comp x (hT x)
  have hTR : ∀ x v, T x (R x v) = v := fun x v =>
    DFunLike.congr_fun (Ring.mul_inverse_cancel _ (hU x)) v
  have hRT : ∀ x v, R x (T x v) = v := fun x v =>
    DFunLike.congr_fun (Ring.inverse_mul_cancel _ (hU x)) v
  refine ⟨fun x => movedForm (R x, 𝓑.scal x),
    contDiff_movedForm.comp_contMDiff (hR.prodMk_space 𝓑.scal.contMDiff),
    fun x v w => 𝓑.scal_symm x _ _, fun x v hv => ?_, fun x w hw => ?_⟩
  · refine 𝓑.scal_symm_pos.2 x _ fun h0 => hv ?_
    have h1 := hTR x v
    have h2 : R x v = 0 := h0
    rw [h2, map_zero] at h1
    exact h1.symm
  · have h1 : ∀ v : Eu m, T x (AreaAux.dS 𝓑.F₀ x v) =
        AreaAux.dS 𝓑.F₀ x v + AreaAux.dS φ x v := fun v =>
      congrArg (AreaAux.dS 𝓑.F₀ x v + ·) (𝓑.tilt_tangent φ x v)
    have h2 : 𝓑.P x (R x w) = R x w := by
      refine (𝓑.isNormalProj_P x).2.2 _ fun v => ?_
      have h3 := hw v
      rw [movedForm_apply, ← h1, hRT] at h3
      exact h3
    have h3 : T x (R x w) = R x w := by
      change R x w + 𝓑.tilt x (𝓑.B.D φ x) (R x w) = R x w
      rw [𝓑.tilt_normal x _ h2, add_zero]
    rw [hTR] at h3
    rw [h3]
    exact h2

end Base

end DistinctAreas
