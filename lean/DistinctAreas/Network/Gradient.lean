/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Network.Functional

/-!
# Gradients of quadratic functionals along a compact map

Let `U` be a Hilbert space, `ι : U → X` a compact linear map and `ν : U → H` a bounded linear map.
The functional `A (t, u) = T (f (t, ι u)) (ν u, ν u) + g (t, ι u)` is smooth, its gradient in `u` is
bounded and Lipschitz on bounded sets, and the derivative of the gradient is a Fredholm operator if
the form `T (f (t, ι u))` is coercive up to finitely many dimensions.
-/

@[expose] public section

open scoped ContDiff Topology
open Set Metric ContinuousLinearMap

namespace DistinctAreas

section Gradient

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- The gradient in the second variable of a function of the time and of a vector. -/
noncomputable def uGrad (A : ℝ × U → ℝ) (p : ℝ × U) : U →L[ℝ] ℝ := fderiv ℝ A p ∘L inr ℝ ℝ U

theorem uGrad_apply (A : ℝ × U → ℝ) (p : ℝ × U) (v : U) : uGrad A p v = fderiv ℝ A p (0, v) := rfl

/-- The gradient of a smooth function is smooth. -/
theorem contDiff_uGrad {A : ℝ × U → ℝ} (hA : ContDiff ℝ ∞ A) : ContDiff ℝ ∞ (uGrad A) := by
  have h1 : ContDiff ℝ ∞ (fderiv ℝ A) := hA.fderiv_right (by simp)
  exact h1.clm_comp contDiff_const

/-- The gradient at a fixed time is the derivative of the function at this time. -/
theorem uGrad_eq {A : ℝ × U → ℝ} (hA : ContDiff ℝ ∞ A) (t : ℝ) (u : U) :
    uGrad A (t, u) = fderiv ℝ (fun w => A (t, w)) u := by
  have h1 : HasFDerivAt (fun w => A (t, w)) (fderiv ℝ A (t, u) ∘L inr ℝ ℝ U) u :=
    (hA.differentiable (by simp) (t, u)).hasFDerivAt.comp u (hasFDerivAt_prodMk_right t u)
  exact h1.fderiv.symm

/-- The gradient is bounded and Lipschitz if the derivative of the function is. -/
theorem blip_uGrad {A : ℝ × U → ℝ} {s : Set (ℝ × U)} (hA : C1Lip A s) : BLip (uGrad A) s := by
  obtain ⟨C, hC, h1, h2⟩ := hA.2.1
  have h3 : ‖inr ℝ ℝ U‖ ≤ 1 := by
    refine opNorm_le_bound _ zero_le_one fun v => ?_
    simp [Prod.norm_def]
  refine ⟨C, hC, fun x hx => ?_, fun x hx y hy => ?_⟩
  · calc ‖uGrad A x‖ ≤ ‖fderiv ℝ A x‖ * ‖inr ℝ ℝ U‖ := opNorm_comp_le _ _
      _ ≤ C * 1 := mul_le_mul (h1 x hx) h3 (norm_nonneg _) hC
      _ = C := mul_one C
  · have h4 : uGrad A x - uGrad A y = (fderiv ℝ A x - fderiv ℝ A y) ∘L inr ℝ ℝ U := by
      ext v; simp [uGrad]
    rw [h4]
    calc ‖(fderiv ℝ A x - fderiv ℝ A y) ∘L inr ℝ ℝ U‖
        ≤ ‖fderiv ℝ A x - fderiv ℝ A y‖ * ‖inr ℝ ℝ U‖ := opNorm_comp_le _ _
      _ ≤ C * ‖x - y‖ * 1 := mul_le_mul (h2 x hx y hy) h3 (norm_nonneg _) (by positivity)
      _ = C * ‖x - y‖ := mul_one _

end Gradient

section Path

variable {X B H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup B]
  [NormedSpace ℝ B] [NormedAddCommGroup H] [NormedSpace ℝ H]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  (T : B →L[ℝ] H →L[ℝ] H →L[ℝ] ℝ) {f : ℝ × X → B} {g : ℝ × X → ℝ} (ι : U →L[ℝ] X) (ν : U →L[ℝ] H)

/-- The linear map `(t, u) ↦ ((t, ι u), ν u)`. -/
noncomputable def pathMap : ℝ × U →L[ℝ] (ℝ × X) × H :=
  ((fst ℝ ℝ U).prod (ι ∘L snd ℝ ℝ U)).prod (ν ∘L snd ℝ ℝ U)

@[simp] theorem pathMap_apply (p : ℝ × U) : pathMap ι ν p = ((p.1, ι p.2), ν p.2) := rfl

/-- The functional `A (t, u) = T (f (t, ι u)) (ν u, ν u) + g (t, ι u)`. -/
noncomputable def pathEnergy (f : ℝ × X → B) (g : ℝ × X → ℝ) (p : ℝ × U) : ℝ :=
  quadEnergy T f g (pathMap ι ν p)

/-- The functional along a path is smooth. -/
theorem contDiff_pathEnergy (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (pathEnergy T ι ν f g) :=
  (contDiff_quadEnergy T hf hg).comp (pathMap ι ν).contDiff

/-- The functional along a path is bounded and Lipschitz on balls, together with its derivative. -/
theorem c1lip_pathEnergy (hf : ∀ R, C1Lip f (closedBall 0 R)) (hg : ∀ R, C1Lip g (closedBall 0 R))
    (R : ℝ) : C1Lip (pathEnergy T ι ν f g) (closedBall 0 R) := by
  refine (c1lip_quadEnergy T (hf (‖pathMap ι ν‖ * R)) (hg _)).comp
    (c1lip_clm (pathMap ι ν) isBounded_closedBall) fun p hp => ?_
  have hp' : ‖p‖ ≤ R := by simpa using hp
  simpa using (pathMap ι ν).le_opNorm_of_le hp'

/-- The derivative of the gradient in `u` as a bilinear form. -/
theorem fderiv_uGrad_pathEnergy (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (p : ℝ × U) (w w' : U) :
    fderiv ℝ (uGrad (pathEnergy T ι ν f g)) p (0, w) w' =
      fderiv ℝ (fderiv ℝ (quadEnergy T f g)) (pathMap ι ν p) ((0, ι w), ν w) ((0, ι w'), ν w') := by
  have hE := contDiff_quadEnergy T hf hg
  have hdE : ContDiff ℝ ∞ (fderiv ℝ (quadEnergy T f g)) := hE.fderiv_right (by simp)
  let e : U →L[ℝ] (ℝ × X) × H := pathMap ι ν ∘L inr ℝ ℝ U
  have h1 : ∀ q, uGrad (pathEnergy T ι ν f g) q =
      (fderiv ℝ (quadEnergy T f g) (pathMap ι ν q)) ∘L e := by
    intro q
    have h2 : HasFDerivAt (pathEnergy T ι ν f g)
        (fderiv ℝ (quadEnergy T f g) (pathMap ι ν q) ∘L pathMap ι ν) q :=
      (hE.differentiable (by simp) _).hasFDerivAt.comp q (pathMap ι ν).hasFDerivAt
    rw [uGrad, h2.fderiv]
    rfl
  have h3 : HasFDerivAt (fun q => fderiv ℝ (quadEnergy T f g) (pathMap ι ν q))
      (fderiv ℝ (fderiv ℝ (quadEnergy T f g)) (pathMap ι ν p) ∘L pathMap ι ν) p :=
    (hdE.differentiable (by simp) _).hasFDerivAt.comp p (pathMap ι ν).hasFDerivAt
  have h4 : HasFDerivAt (uGrad (pathEnergy T ι ν f g))
      (((compL ℝ U ((ℝ × X) × H) ℝ).flip e) ∘L
        (fderiv ℝ (fderiv ℝ (quadEnergy T f g)) (pathMap ι ν p) ∘L pathMap ι ν)) p := by
    have h5 := ((compL ℝ U ((ℝ × X) × H) ℝ).flip e).hasFDerivAt.comp p h3
    refine h5.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => ?_)
    rw [h1 q]
    rfl
  rw [h4.fderiv]
  rfl

/-- The value of a quadratic form as a linear function of the coefficient. -/
noncomputable def evalQuad (v : H) : B →L[ℝ] ℝ :=
  (ContinuousLinearMap.apply ℝ ℝ v) ∘L (ContinuousLinearMap.apply ℝ (H →L[ℝ] ℝ) v) ∘L T

theorem evalQuad_apply (v : H) (b : B) : evalQuad T v b = T b v v := rfl

variable [CompleteSpace U] {Φ : Type*} [NormedAddCommGroup Φ] [InnerProductSpace ℝ Φ]
  [FiniteDimensional ℝ Φ]

/-- **The gradient is a Fredholm map** where the quadratic part is coercive up to the finitely many
parameters `φ u`. -/
theorem isFredholm_pathEnergy (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hsymm : ∀ x a b, T (f x) a b = T (f x) b a) (hι : IsCompactOperator ι) (φ : U →L[ℝ] Φ)
    (p : ℝ × U) {c : ℝ} (hc : 0 < c)
    (hcoer : ∀ u, c * ‖u‖ ^ 2 ≤ 2 * T (f (p.1, ι p.2)) (ν u) (ν u) + ‖φ u‖ ^ 2) :
    (fderiv ℝ (uGrad (pathEnergy T ι ν f g)) p ∘L inr ℝ ℝ U).IsFredholm := by
  have hE := contDiff_quadEnergy T hf hg
  let D := fderiv ℝ (fderiv ℝ (quadEnergy T f g)) (pathMap ι ν p)
  have hD : ∀ a b, D a b = D b a :=
    (hE.contDiffAt (x := pathMap ι ν p)).isSymmSndFDerivAt (by simp)
  let e : (ℝ × X) × U →L[ℝ] (ℝ × X) × H := (fst ℝ (ℝ × X) U).prod (ν ∘L snd ℝ (ℝ × X) U)
  let S : (ℝ × X) × U →L[ℝ] (ℝ × X) × U →L[ℝ] ℝ := D.bilinearComp e e
  let ι' : U →L[ℝ] ℝ × X := (inr ℝ ℝ X) ∘L ι
  let b₁ : U →L[ℝ] U →L[ℝ] ℝ := ((2 : ℝ) • T (f (p.1, ι p.2))).bilinearComp ν ν
  let b₂ : U →L[ℝ] U →L[ℝ] ℝ := (innerSL ℝ (E := Φ)).bilinearComp φ φ
  have hb₂ : IsCompactOperator b₂ := by
    have : ProperSpace Φ := FiniteDimensional.proper ℝ Φ
    have h1 : IsCompactOperator φ := isCompactOperator_of_locallyCompactSpace_dom φ
    exact h1.clm_comp (((compL ℝ U Φ ℝ).flip φ) ∘L (innerSL ℝ (E := Φ)))
  refine isFredholm_of_compact_part (X := ℝ × X) S (fun a b => hD _ _) (ι := ι')
    (hι.clm_comp (inr ℝ ℝ X)) (r := b₁ + b₂) (k := -b₂) ?_ hb₂.neg ?_ ?_
  · refine ⟨c, hc, fun u => ?_⟩
    have h1 := hcoer u
    have h2 : (b₁ + b₂) u u = 2 * T (f (p.1, ι p.2)) (ν u) (ν u) + ‖φ u‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]; rfl
    rw [h2]
    calc c * ‖u‖ * ‖u‖ = c * ‖u‖ ^ 2 := by ring
      _ ≤ _ := h1
  · intro w w'
    have h1 : S (0, w) (0, w') = 2 * T (f (p.1, ι p.2)) (ν w) (ν w') :=
      fderiv_fderiv_quadEnergy_snd T hf hg hsymm (p.1, ι p.2) (ν p.2) (ν w) (ν w')
    have h2 : (b₁ + b₂) w w' + (-b₂) w w' = b₁ w w' := by simp
    rw [h1, h2]
    rfl
  · intro w w'
    exact fderiv_uGrad_pathEnergy T ι ν hf hg p w w'

end Path

end DistinctAreas
