/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Minimal.Equation

/-!
# The minimal surface equation does not depend on the parametrization

If `F` solves the minimal surface equation at the point `κ y` and `κ` is a change of the parameter,
then `F ∘ κ` solves the equation at `y`. The second derivatives of `κ` give only tangential terms,
and a trace does not depend on the basis.
-/

@[expose] public section

open scoped ContDiff Topology
open Set Filter

namespace DistinctAreas

variable {m n : ℕ}

/-- The trace of a bilinear form for a scalar product does not depend on the basis. -/
theorem trace_invariance (b : Bil m) (B : Eu m →ₗ[ℝ] Eu m →ₗ[ℝ] ℝ) (T : Eu m →L[ℝ] Eu m)
    (hT : Function.Injective T) :
    ∑ i, ∑ j, (Matrix.of fun i j => b (T (stdE i)) (T (stdE j)))⁻¹ i j *
        B (T (stdE i)) (T (stdE j)) =
      ∑ i, ∑ j, (Matrix.of fun i j => b (stdE i) (stdE j))⁻¹ i j * B (stdE i) (stdE j) := by
  have hB : ∀ v w : Eu m, B v w = ∑ k, ∑ l, v k * w l * B (stdE k) (stdE l) := by
    intro v w
    conv_lhs => rw [eq_sum_stdE v, eq_sum_stdE w]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  have h1 : ∀ (u : Fin m → Eu m) (A : Matrix (Fin m) (Fin m) ℝ),
      ∑ i, ∑ j, A i j * B (u i) (u j) =
        ∑ k, ∑ l, (∑ i, ∑ j, A i j * u i k * u j l) * B (stdE k) (stdE l) := by
    intro u A
    rw [sum_form_comm A (fun i k => u i k) (fun i k => u i k) fun k l => B (stdE k) (stdE l)]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hB (u i) (u j)]
  rw [h1 (fun i => T (stdE i)), h1 fun i => stdE i]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  congr 1
  exact dual_invariance b T hT (EuclideanSpace.proj k) (EuclideanSpace.proj l)

/-- The second derivative of a composition of two maps of class `C²`. -/
theorem fderiv_fderiv_comp {F : Eu m → Eu n} {κ : Eu m → Eu m} {y : Eu m}
    (hF : ContDiffAt ℝ 2 F (κ y)) (hκ : ContDiffAt ℝ 2 κ y) (v w : Eu m) :
    fderiv ℝ (fderiv ℝ (F ∘ κ)) y v w =
      fderiv ℝ (fderiv ℝ F) (κ y) (fderiv ℝ κ y v) (fderiv ℝ κ y w) +
        fderiv ℝ F (κ y) (fderiv ℝ (fderiv ℝ κ) y v w) := by
  have e1 : fderiv ℝ (F ∘ κ) =ᶠ[𝓝 y] fun z => (fderiv ℝ F (κ z)).comp (fderiv ℝ κ z) := by
    filter_upwards [hκ.continuousAt.eventually (hF.eventually (by simp)), hκ.eventually (by simp)]
      with z h1 h2
    exact fderiv_comp z (h1.differentiableAt (by simp)) (h2.differentiableAt (by simp))
  have h1 : DifferentiableAt ℝ (fderiv ℝ F) (κ y) :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have h2 : DifferentiableAt ℝ (fderiv ℝ κ) y :=
    (hκ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have h3 := (h1.hasFDerivAt.comp y (hκ.differentiableAt (by simp)).hasFDerivAt).clm_comp
    h2.hasFDerivAt
  rw [e1.fderiv_eq]
  have h4 := h3.fderiv
  refine (congrArg (fun L : Eu m →L[ℝ] Eu m →L[ℝ] Eu n => L v w) h4).trans ?_
  simp [add_comm]

/-- **The minimal surface equation does not depend on the parametrization.** The map `F` is of class
`C²` at `κ y`, the change of the parameter `κ` is of class `C²` at `y`, and its derivative at `y` is
injective. -/
theorem IsMinimalAt.comp {b : Eu n → Bil n} {F : Eu m → Eu n} {κ : Eu m → Eu m} {y : Eu m}
    (h : IsMinimalAt b F (κ y)) (hF : ContDiffAt ℝ 2 F (κ y)) (hκ : ContDiffAt ℝ 2 κ y)
    (hi : Function.Injective (fderiv ℝ κ y)) : IsMinimalAt b (F ∘ κ) y := by
  intro ν hν
  set K : Eu m →L[ℝ] Eu m := fderiv ℝ κ y with hK
  set D : Eu m →L[ℝ] Eu n := fderiv ℝ F (κ y) with hD
  have hpd : ∀ i, pd (F ∘ κ) y i = D (K (stdE i)) := fun i => by
    unfold pd
    rw [fderiv_comp y (hF.differentiableAt (by simp)) (hκ.differentiableAt (by simp))]
    rfl
  have hsurj : Function.Surjective K := LinearMap.injective_iff_surjective.1
    (show Function.Injective K.toLinearMap from hi)
  -- `ν` is normal to the image of `dF`
  have hν' : ∀ w, b (F (κ y)) (D w) ν = 0 := by
    intro w
    obtain ⟨u, rfl⟩ := hsurj w
    rw [eq_sum_stdE u]
    simp only [map_sum, map_smul, sum_apply, smul_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h1 := hν i
    rw [hpd i] at h1
    rw [show b (F (κ y)) (D (K (stdE i))) ν = 0 from h1, smul_zero]
  let B : Eu m →ₗ[ℝ] Eu m →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ
    (fun v w => b (F (κ y)) (fderiv ℝ (fderiv ℝ F) (κ y) v w) ν +
      ((fderiv ℝ b (F (κ y)) (D v) : Bil n) (D w) ν -
        1 / 2 * (fderiv ℝ b (F (κ y)) ν : Bil n) (D v) (D w)))
    (fun v v' w => by simp only [map_add, add_apply]; ring)
    (fun c v w => by simp only [map_smul, smul_apply, smul_eq_mul]; ring)
    (fun v w w' => by simp only [map_add, add_apply]; ring)
    (fun c v w => by simp only [map_smul, smul_apply, smul_eq_mul]; ring)
  have h1 := h ν fun j => hν' (stdE j)
  have h2 := trace_invariance ((b (F (κ y))).bilinearComp D D) B K hi
  have e1 : ∑ i, ∑ j, (gramB (b (F (κ y))) (pd F (κ y)))⁻¹ i j *
      (b (F (κ y)) (fderiv ℝ (fderiv ℝ F) (κ y) (stdE i) (stdE j)) ν +
        lowerTerm (fderiv ℝ b (F (κ y))) (pd F (κ y)) i j ν) =
      ∑ i, ∑ j, (Matrix.of fun i j => (b (F (κ y))).bilinearComp D D (stdE i) (stdE j))⁻¹ i j *
        B (stdE i) (stdE j) := rfl
  rw [← h1, e1, ← h2]
  have e2 : gramB (b ((F ∘ κ) y)) (pd (F ∘ κ) y) =
      Matrix.of fun i j => (b (F (κ y))).bilinearComp D D (K (stdE i)) (K (stdE j)) := by
    ext i j
    simp only [gramB, Matrix.of_apply, hpd]
    rfl
  rw [e2]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  congr 1
  have h5 : b ((F ∘ κ) y) (fderiv ℝ F (κ y) (fderiv ℝ (fderiv ℝ κ) y (stdE i) (stdE j))) ν = 0 :=
    hν' _
  rw [fderiv_fderiv_comp hF hκ, map_add, add_apply, h5, add_zero]
  simp only [lowerTerm, hpd]
  rfl

end DistinctAreas
