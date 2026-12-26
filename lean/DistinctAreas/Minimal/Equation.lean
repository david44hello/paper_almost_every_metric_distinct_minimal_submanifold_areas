/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Surface.VolChart
public import DistinctAreas.Surface.GraphEnergy
public import DistinctAreas.Minimal.WeakForm
public import DistinctAreas.Analysis.ParamIntegral

/-!
# The minimal surface equation in coordinates

A map `F : ℝ^m → ℝ^n` and a field `b` of scalar products on `ℝ^n`. The equation says that the mean
curvature vector vanishes: its scalar product with every normal vector is zero. A closed minimal
immersion satisfies it in all charts.
-/

@[expose] public section

open scoped Manifold ContDiff Topology
open MeasureTheory Set Filter

namespace DistinctAreas

variable {m n : ℕ}

/-- The partial derivatives of a map on `ℝ^m`. -/
noncomputable def pd (F : Eu m → Eu n) (y : Eu m) (i : Fin m) : Eu n := fderiv ℝ F y (stdE i)

/-- The Gram matrix of `m` vectors for a bilinear form. -/
def gramB (b : Bil n) (p : Fin m → Eu n) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => b (p i) (p j)

/-- The terms of first order in the minimal surface equation, for the first derivatives `p`, the
derivative `d` of the field of scalar products and a normal vector `ν`. -/
noncomputable def lowerTerm (d : Eu n →L[ℝ] Bil n) (p : Fin m → Eu n) (i j : Fin m) (ν : Eu n) :
    ℝ :=
  d (p i) (p j) ν - 1 / 2 * d ν (p i) (p j)

/-- **The minimal surface equation** at the point `y` for the map `F` and the field `b` of scalar
products: for every vector `ν` normal to the image of `dF`,
`∑ g^{ij} (b (∂_i ∂_j F, ν) + (∂_{∂_i F} b) (∂_j F, ν) - (∂_ν b) (∂_i F, ∂_j F) / 2) = 0`. -/
def IsMinimalAt (b : Eu n → Bil n) (F : Eu m → Eu n) (y : Eu m) : Prop :=
  ∀ ν : Eu n, (∀ j, b (F y) (pd F y j) ν = 0) →
    ∑ i, ∑ j, (gramB (b (F y)) (pd F y))⁻¹ i j *
      (b (F y) (fderiv ℝ (fderiv ℝ F) y (stdE i) (stdE j)) ν +
        lowerTerm (fderiv ℝ b (F y)) (pd F y) i j ν) = 0

/-- The partial derivatives of a smooth map are smooth. -/
private theorem contDiffOn_pd {F : Eu m → Eu n} {V : Set (Eu m)} (hV : IsOpen V)
    (hF : ContDiffOn ℝ ∞ F V) (i : Fin m) : ContDiffOn ℝ ∞ (fun y => pd F y i) V :=
  (hF.fderiv_of_isOpen hV (by simp)).clm_apply contDiffOn_const

/-- The Gram matrix of the images of the standard basis is positive definite. -/
private theorem posDef_gram_image {b : Bil n} (hs : ∀ v w, b v w = b w v)
    (hp : ∀ v, v ≠ 0 → 0 < b v v) {L : Eu m →L[ℝ] Eu n} (hL : Function.Injective L) :
    (gramB b fun i => L (stdE i)).PosDef :=
  posDef_of_form (b.bilinearComp L L) (fun v w => hs (L v) (L w))
    (fun _ hv => hp _ fun h => hv (hL (h.trans (map_zero L).symm)))
    (ContinuousLinearMap.id ℝ (Eu m)) fun _ _ h => h

/-- The inverse of a positive definite matrix is symmetric. -/
private theorem inv_symm_of_posDef {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef) (i j : Fin m) :
    G⁻¹ i j = G⁻¹ j i := (hG.1.inv.apply i j).symm

/-- The names of the two indices in a sum with a symmetric matrix can be exchanged. -/
private theorem sum_swap_symm {g : Matrix (Fin m) (Fin m) ℝ} (hg : ∀ i j, g i j = g j i)
    (X : Fin m → Fin m → ℝ) : ∑ i, ∑ j, g i j * X j i = ∑ i, ∑ j, g i j * X i j := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hg]

/-- The derivative of the product of a function and a sum of products whose last factors vanish at
the point. -/
private theorem fderiv_mul_sum_of_zero {W : Eu m → ℝ} {g c : Fin m → Eu m → ℝ} {y : Eu m}
    (hW : DifferentiableAt ℝ W y) (hg : ∀ i, DifferentiableAt ℝ (g i) y)
    (hc : ∀ i, DifferentiableAt ℝ (c i) y) (h0 : ∀ i, c i y = 0) (u : Eu m) :
    fderiv ℝ (fun z => W z * ∑ i, g i z * c i z) y u =
      W y * ∑ i, g i y * fderiv ℝ (c i) y u := by
  have h1 : ∀ i, DifferentiableAt ℝ (fun z => g i z * c i z) y := fun i => (hg i).mul (hc i)
  rw [fderiv_fun_mul hW (DifferentiableAt.fun_sum fun i _ => h1 i),
    fderiv_fun_sum fun i _ => h1 i]
  simp only [fun i => fderiv_fun_mul (hg i) (hc i), h0, mul_zero, Finset.sum_const_zero, zero_smul,
    add_zero, smul_apply, sum_apply, smul_eq_mul]

/-- The derivative of the scalar product of a partial derivative of `F` with a fixed vector. -/
private theorem fderiv_scalar_pd {b : Eu n → Bil n} {F : Eu m → Eu n} {y : Eu m}
    (hb : DifferentiableAt ℝ b (F y)) (hF : DifferentiableAt ℝ F y)
    (hF' : DifferentiableAt ℝ (fderiv ℝ F) y) (i j : Fin m) (ν : Eu n) :
    fderiv ℝ (fun z => b (F z) (pd F z i) ν) y (stdE j) =
      fderiv ℝ b (F y) (pd F y j) (pd F y i) ν +
        b (F y) (fderiv ℝ (fderiv ℝ F) y (stdE j) (stdE i)) ν := by
  have h1 : HasFDerivAt (fun z => b (F z)) (fderiv ℝ b (F y) ∘L fderiv ℝ F y) y :=
    hb.hasFDerivAt.comp y hF.hasFDerivAt
  have h2 : HasFDerivAt (fun z => pd F z i) _ y :=
    hF'.hasFDerivAt.clm_apply (hasFDerivAt_const (stdE i) y)
  have h3 := (h1.clm_apply h2).clm_apply (hasFDerivAt_const ν y)
  rw [h3.fderiv]
  simp [pd, add_comm]

/-- **A weak solution is a solution.** Let `b` be a smooth field of scalar products on an open set
of `ℝ^n`, and let `F` be a smooth immersion of an open set `V` of `ℝ^m` into this set. If the first
variation of the area `∫ √det (b (F) (∂_i F, ∂_j F))` vanishes for all smooth fields `v` with
compact support in `V`, then the minimal surface equation holds in `V`. -/
theorem isMinimalAt_of_weak {b : Eu n → Bil n} {F : Eu m → Eu n} {V : Set (Eu m)} {O : Set (Eu n)}
    (hV : IsOpen V) (hO : IsOpen O) (hb : ContDiffOn ℝ ∞ b O)
    (hbs : ∀ z ∈ O, ∀ v w, b z v w = b z w v) (hbp : ∀ z ∈ O, ∀ v, v ≠ 0 → 0 < b z v v)
    (hF : ContDiffOn ℝ ∞ F V) (hFO : MapsTo F V O)
    (hFi : ∀ y ∈ V, Function.Injective (fderiv ℝ F y))
    (hw : ∀ v : Eu m → Eu n, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ V →
      ∫ y, √(gramB (b (F y)) (pd F y)).det * ∑ i, ∑ j, (gramB (b (F y)) (pd F y))⁻¹ i j *
        (b (F y) (pd F y i) (pd v y j) +
          1 / 2 * fderiv ℝ b (F y) (v y) (pd F y i) (pd F y j)) = 0) :
    ∀ y ∈ V, IsMinimalAt b F y := by
  intro y₀ hy₀ ν hν
  have hpos : ∀ y ∈ V, (gramB (b (F y)) (pd F y)).PosDef := fun y hy =>
    posDef_gram_image (hbs _ (hFO hy)) (hbp _ (hFO hy)) (hFi y hy)
  have hp := contDiffOn_pd hV hF
  have hbF : ContDiffOn ℝ ∞ (fun y => b (F y)) V := hb.comp hF hFO
  have hdF : ContDiffOn ℝ ∞ (fun y => fderiv ℝ b (F y)) V :=
    (hb.fderiv_of_isOpen hO (by simp)).comp hF hFO
  have hG : ∀ i j, ContDiffOn ℝ ∞ (fun y => gramB (b (F y)) (pd F y) i j) V := fun i j =>
    (hbF.clm_apply (hp i)).clm_apply (hp j)
  have hW : ContDiffOn ℝ ∞ (fun y => √(gramB (b (F y)) (pd F y)).det) V :=
    (contDiffOn_det hG).sqrt fun y hy => (hpos y hy).det_pos.ne'
  have hI := contDiffOn_matrix_inv hG fun y hy => (hpos y hy).det_pos.ne'
  have hc : ∀ i, ContDiffOn ℝ ∞ (fun y => b (F y) (pd F y i) ν) V := fun i =>
    (hbF.clm_apply (hp i)).clm_apply contDiffOn_const
  have hD : ∀ i j, ContDiffOn ℝ ∞ (fun y => fderiv ℝ b (F y) ν (pd F y i) (pd F y j)) V :=
    fun i j => ((hdF.clm_apply contDiffOn_const).clm_apply (hp i)).clm_apply (hp j)
  have hdiv := divergence_eq_of_weak hV
    (a := fun j y => √(gramB (b (F y)) (pd F y)).det *
      ∑ i, (gramB (b (F y)) (pd F y))⁻¹ i j * b (F y) (pd F y i) ν)
    (β := fun y => √(gramB (b (F y)) (pd F y)).det * ∑ i, ∑ j, (gramB (b (F y)) (pd F y))⁻¹ i j *
      (1 / 2 * fderiv ℝ b (F y) ν (pd F y i) (pd F y j)))
    (fun j => hW.mul (ContDiffOn.sum fun i _ => (hI i j).mul (hc i)))
    (hW.mul (ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
      (hI i j).mul (contDiffOn_const.mul (hD i j)))) ?_ y₀ hy₀
  · have hd : ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : Eu m → W},
        ContDiffOn ℝ ∞ f V → DifferentiableAt ℝ f y₀ := fun hf =>
      (hf.contDiffAt (hV.mem_nhds hy₀)).differentiableAt (by simp)
    have hbd : DifferentiableAt ℝ b (F y₀) :=
      (hb.contDiffAt (hO.mem_nhds (hFO hy₀))).differentiableAt (by simp)
    have hW0 : √(gramB (b (F y₀)) (pd F y₀)).det ≠ 0 :=
      (Real.sqrt_pos.2 (hpos y₀ hy₀).det_pos).ne'
    have h1 : ∀ j, fderiv ℝ (fun y => √(gramB (b (F y)) (pd F y)).det *
        ∑ i, (gramB (b (F y)) (pd F y))⁻¹ i j * b (F y) (pd F y i) ν) y₀ (stdE j) =
        √(gramB (b (F y₀)) (pd F y₀)).det * ∑ i, (gramB (b (F y₀)) (pd F y₀))⁻¹ i j *
          (fderiv ℝ b (F y₀) (pd F y₀ j) (pd F y₀ i) ν +
            b (F y₀) (fderiv ℝ (fderiv ℝ F) y₀ (stdE j) (stdE i)) ν) := by
      intro j
      rw [fderiv_mul_sum_of_zero (g := fun i y => (gramB (b (F y)) (pd F y))⁻¹ i j)
        (c := fun i y => b (F y) (pd F y i) ν) (hd hW) (fun i => hd (hI i j))
        (fun i => hd (hc i)) hν]
      refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
      rw [fderiv_scalar_pd hbd (hd hF) (hd (hF.fderiv_of_isOpen hV (by simp)))]
    simp only [h1, ← Finset.mul_sum] at hdiv
    have h2 := mul_left_cancel₀ hW0 hdiv
    have hsymm := inv_symm_of_posDef (hpos y₀ hy₀)
    rw [Finset.sum_comm, sum_swap_symm hsymm fun i j =>
      fderiv ℝ b (F y₀) (pd F y₀ i) (pd F y₀ j) ν +
        b (F y₀) (fderiv ℝ (fderiv ℝ F) y₀ (stdE i) (stdE j)) ν] at h2
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at h2
    rw [← h2]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [lowerTerm]
    ring
  · intro χ hχ hχc hχV
    rw [← hw (fun y => χ y • ν) (hχ.smul contDiff_const) hχc.smul_right
      ((tsupport_smul_subset_left χ fun _ => ν).trans hχV)]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    have h1 : ∀ j, pd (fun y => χ y • ν) y j = fderiv ℝ χ y (stdE j) • ν := fun j => by
      rw [pd, fderiv_smul_const (hχ.differentiable (by simp) y)]
      rfl
    simp only [h1, map_smul, smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
      Finset.mul_sum]
    congr 1
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The derivative of the area density at one point, if the first derivatives `p` change with the
velocity `w` and the point changes with the velocity `x`. -/
private theorem hasDerivAt_density {b : Eu n → Bil n} {z x : Eu n} {p w : Fin m → Eu n} {θ : ℝ → ℝ}
    (hb : DifferentiableAt ℝ b z) (hs : ∀ v w, b z v w = b z w v)
    (hG : (gramB (b z) p).PosDef) (hθ0 : θ 0 = 0) (hθ1 : HasDerivAt θ 1 0) :
    HasDerivAt (fun s => √(gramB (b (z + θ s • x)) fun i => p i + θ s • w i).det)
      (√(gramB (b z) p).det * ∑ i, ∑ j, (gramB (b z) p)⁻¹ i j *
        (b z (p i) (w j) + 1 / 2 * fderiv ℝ b z x (p i) (p j))) 0 := by
  have hline : ∀ q r : Eu n, HasDerivAt (fun s => q + θ s • r) r 0 := fun q r => by
    simpa using (hθ1.smul_const r).const_add q
  have hat : ∀ q r : Eu n, q + θ 0 • r = q := fun q r => by rw [hθ0, zero_smul, add_zero]
  have h1 : HasDerivAt (fun s => b (z + θ s • x)) (fderiv ℝ b z x) 0 := by
    have h2 : HasFDerivAt b (fderiv ℝ b z) (z + θ 0 • x) := by
      rw [hat]
      exact hb.hasFDerivAt
    exact h2.comp_hasDerivAt (0 : ℝ) (hline z x)
  let K : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j =>
    fderiv ℝ b z x (p i) (p j) + b z (w i) (p j) + b z (p i) (w j)
  have h3 : ∀ i j, HasDerivAt (fun s => gramB (b (z + θ s • x)) (fun i => p i + θ s • w i) i j)
      (K i j) 0 := fun i j => by
    have h4 := (h1.clm_apply (hline (p i) (w i))).clm_apply (hline (p j) (w j))
    simp only [hat, add_apply] at h4
    exact h4
  have h0 : gramB (b (z + θ 0 • x)) (fun i => p i + θ 0 • w i) = gramB (b z) p := by
    simp only [hat]
  have h5 := hasDerivAt_det_curve h3 (by rw [h0]; exact hG.det_pos.ne')
  have h6 := h5.sqrt (by rw [h0]; exact hG.det_pos.ne')
  rw [h0] at h6
  refine h6.congr_deriv ?_
  have hsymm := inv_symm_of_posDef hG
  have h7 : ((gramB (b z) p)⁻¹ * K).trace = 2 * ∑ i, ∑ j, (gramB (b z) p)⁻¹ i j *
      (b z (p i) (w j) + 1 / 2 * fderiv ℝ b z x (p i) (p j)) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    rw [sum_swap_symm hsymm K]
    have h8 : ∀ i j, (gramB (b z) p)⁻¹ i j * K i j =
        (gramB (b z) p)⁻¹ i j * fderiv ℝ b z x (p i) (p j) +
          (gramB (b z) p)⁻¹ i j * b z (p j) (w i) + (gramB (b z) p)⁻¹ i j * b z (p i) (w j) := by
      intro i j
      simp only [K, Matrix.of_apply]
      rw [hs (w i) (p j)]
      ring
    simp only [h8, Finset.sum_add_distrib]
    rw [sum_swap_symm hsymm fun i j => b z (p i) (w j)]
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    have h9 : ∀ i j, 2 * ((gramB (b z) p)⁻¹ i j * (1 / 2 * fderiv ℝ b z x (p i) (p j))) =
        (gramB (b z) p)⁻¹ i j * fderiv ℝ b z x (p i) (p j) := fun i j => by ring
    simp only [h9, ← Finset.mul_sum]
    ring
  have h10 : 0 < √(gramB (b z) p).det := Real.sqrt_pos.2 hG.det_pos
  rw [h7]
  nth_rewrite 1 [← Real.sq_sqrt hG.det_pos.le]
  field_simp

/-- **The first variation of the area in `ℝ^m`.** The derivative of the area of `F + θ(s) v` over
the support of `v`, for a time change `θ` with `θ(0) = 0` and `θ'(0) = 1`. -/
private theorem hasDerivAt_area_line {b : Eu n → Bil n} {F : Eu m → Eu n} {V : Set (Eu m)}
    {O : Set (Eu n)} (hV : IsOpen V) (hO : IsOpen O) (hb : ContDiffOn ℝ ∞ b O)
    (hbs : ∀ z ∈ O, ∀ v w, b z v w = b z w v) (hbp : ∀ z ∈ O, ∀ v, v ≠ 0 → 0 < b z v v)
    (hF : ContDiffOn ℝ ∞ F V) (hFO : MapsTo F V O)
    (hFi : ∀ y ∈ V, Function.Injective (fderiv ℝ F y)) {v : Eu m → Eu n} (hv : ContDiff ℝ ∞ v)
    (hvc : HasCompactSupport v) (hvV : tsupport v ⊆ V) {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ)
    (hθ0 : θ 0 = 0) (hθ1 : HasDerivAt θ 1 0) (hθO : ∀ s, ∀ y ∈ V, F y + θ s • v y ∈ O) :
    HasDerivAt (fun s => ∫ y in tsupport v,
        √(gramB (b (F y + θ s • v y)) (pd (fun z => F z + θ s • v z) y)).det)
      (∫ y, √(gramB (b (F y)) (pd F y)).det * ∑ i, ∑ j, (gramB (b (F y)) (pd F y))⁻¹ i j *
        (b (F y) (pd F y i) (pd v y j) +
          1 / 2 * fderiv ℝ b (F y) (v y) (pd F y i) (pd F y j))) 0 := by
  have hpos : ∀ y ∈ V, (gramB (b (F y)) (pd F y)).PosDef := fun y hy =>
    posDef_gram_image (hbs _ (hFO hy)) (hbp _ (hFO hy)) (hFi y hy)
  let H : ℝ × Eu m → Matrix (Fin m) (Fin m) ℝ := fun x =>
    gramB (b (F x.2 + θ x.1 • v x.2)) fun i => pd F x.2 i + θ x.1 • pd v x.2 i
  have hsnd : MapsTo Prod.snd ((univ : Set ℝ) ×ˢ V) V := fun _ hx => hx.2
  have hθ' : ContDiffOn ℝ ∞ (fun x : ℝ × Eu m => θ x.1) (univ ×ˢ V) :=
    (hθ.comp contDiff_fst).contDiffOn
  have hline : ∀ {q r : Eu m → Eu n}, ContDiffOn ℝ ∞ q V → ContDiffOn ℝ ∞ r V →
      ContDiffOn ℝ ∞ (fun x : ℝ × Eu m => q x.2 + θ x.1 • r x.2) (univ ×ˢ V) := fun hq hr =>
    (hq.comp contDiffOn_snd hsnd).add (hθ'.smul (hr.comp contDiffOn_snd hsnd))
  have hp := contDiffOn_pd hV hF
  have hq := contDiffOn_pd hV hv.contDiffOn
  have hH : ∀ i j, ContDiffOn ℝ ∞ (fun x => H x i j) (univ ×ˢ V) := fun i j =>
    ((hb.comp (hline hF hv.contDiffOn) fun x hx => hθO x.1 x.2 hx.2).clm_apply
      (hline (hp i) (hq i))).clm_apply (hline (hp j) (hq j))
  have hdet := contDiffOn_det hH
  have hH0 : ∀ y, H (0, y) = gramB (b (F y)) (pd F y) := fun y => by
    simp only [H, hθ0, zero_smul, add_zero]
  let U : Set (ℝ × Eu m) := univ ×ˢ V ∩ (fun x => (H x).det) ⁻¹' Ioi 0
  have hU : IsOpen U :=
    hdet.continuousOn.isOpen_inter_preimage (isOpen_univ.prod hV) isOpen_Ioi
  have hP : ContDiffOn ℝ ∞ (fun x => √(H x).det) U :=
    (hdet.mono inter_subset_left).sqrt fun x hx => (show 0 < (H x).det from hx.2).ne'
  have hKU : ({0} : Set ℝ) ×ˢ tsupport v ⊆ U := by
    rintro ⟨s, y⟩ ⟨rfl, hy⟩
    refine ⟨⟨mem_univ _, hvV hy⟩, ?_⟩
    change 0 < (H (0, y)).det
    rw [hH0]
    exact (hpos y (hvV hy)).det_pos
  have hK : IsCompact (tsupport v) := hvc
  have h1 := hasDerivAt_setIntegral_of_contDiffOn (μ := volume) hU hP hK hKU
  have h2 : ∀ s, ∫ y in tsupport v,
      √(gramB (b (F y + θ s • v y)) (pd (fun z => F z + θ s • v z) y)).det =
        ∫ y in tsupport v, √(H (s, y)).det := by
    refine fun s => setIntegral_congr_fun hK.measurableSet fun y hy => ?_
    have h3 : DifferentiableAt ℝ F y :=
      (hF.contDiffAt (hV.mem_nhds (hvV hy))).differentiableAt (by simp)
    have h4 : pd (fun z => F z + θ s • v z) y = fun i => pd F y i + θ s • pd v y i := by
      funext i
      have h5 : DifferentiableAt ℝ v y := hv.differentiable (by simp) y
      have h6 : HasFDerivAt (fun z => F z + θ s • v z) (fderiv ℝ F y + θ s • fderiv ℝ v y) y :=
        h3.hasFDerivAt.add (h5.hasFDerivAt.const_smul (θ s))
      rw [pd, h6.fderiv]
      rfl
    simp only [H, h4]
  simp only [h2]
  refine h1.congr_deriv ?_
  refine Eq.trans ?_ (setIntegral_eq_integral_of_forall_compl_eq_zero (s := tsupport v) ?_)
  · refine setIntegral_congr_fun hK.measurableSet fun y hy => ?_
    have h3 := hasDerivAt_density (z := F y) (x := v y) (p := pd F y) (w := pd v y)
      ((hb.contDiffAt (hO.mem_nhds (hFO (hvV hy)))).differentiableAt (by simp))
      (hbs _ (hFO (hvV hy))) (hpos y (hvV hy)) hθ0 hθ1
    have h4 : DifferentiableAt ℝ (fun x => √(H x).det) (0, y) :=
      (hP.contDiffAt (hU.mem_nhds (hKU ⟨mem_singleton _, hy⟩))).differentiableAt (by simp)
    exact (hasDerivAt_time_slice h4).unique h3
  · intro y hy
    have h3 : v =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.1 hy
    have h4 : ∀ j, pd v y j = 0 := fun j => by
      rw [pd, h3.fderiv_eq]
      simp
    simp [h4, h3.eq_of_nhds]

section Charts

variable {M : ClosedManifold n} {S : ClosedManifold m}

/-- The coordinate expression of a tensor is symmetric. -/
private theorem coord_symm (g : SymTensor n M) (q : M) (z v w : Eu n) :
    SymTensor.coord g q z v w = SymTensor.coord g q z w v := form_symm g _ _ _

/-- The coordinate expression of a metric is positive definite. -/
private theorem coord_pos {g : SymTensor n M} (hg : g ∈ Met n M) (q : M) {z : Eu n}
    (hz : z ∈ (chartAt (Eu n) q).target) {v : Eu n} (hv : v ≠ 0) :
    0 < SymTensor.coord g q z v v :=
  hg _ _ fun h => hv (chartD_injective q hz (h.trans (map_zero (chartD q z)).symm))

/-- A smooth map is smooth in charts. -/
private theorem contDiffAt_chartMap {f : S → M} (hf : ContMDiff (𝓡 m) (𝓡 n) ∞ f) (p : S) (q : M)
    {y : Eu m} (hy : y ∈ (chartAt (Eu m) p).target)
    (hyq : f ((chartAt (Eu m) p).symm y) ∈ (chartAt (Eu n) q).source) :
    ContDiffAt ℝ ∞ (fun y => chartAt (Eu n) q (f ((chartAt (Eu m) p).symm y))) y := by
  have h1 : ContMDiffAt (𝓡 m) (𝓡 n) ∞ (f ∘ (chartAt (Eu m) p).symm) y :=
    hf.contMDiffAt.comp y (contMDiffAt_chart_symm S p hy)
  have h2 : ContMDiffAt (𝓡 m) (𝓡 n) ∞
      (chartAt (Eu n) q ∘ (f ∘ (chartAt (Eu m) p).symm)) y :=
    ContMDiffAt.comp y (contMDiffAt_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas q) hyq) h1
  exact h2.contDiffAt

/-- A smooth map is smooth in charts, on an open set. -/
private theorem contDiffOn_chartMap {f : S → M} (hf : ContMDiff (𝓡 m) (𝓡 n) ∞ f) (p : S) (q : M)
    {V : Set (Eu m)} (hVp : V ⊆ (chartAt (Eu m) p).target)
    (hVq : ∀ y ∈ V, f ((chartAt (Eu m) p).symm y) ∈ (chartAt (Eu n) q).source) :
    ContDiffOn ℝ ∞ (fun y => chartAt (Eu n) q (f ((chartAt (Eu m) p).symm y))) V :=
  fun y hy => (contDiffAt_chartMap hf p q (hVp hy) (hVq y hy)).contDiffWithinAt

/-- The derivative of an immersion in charts is injective. -/
private theorem injective_fderiv_chartMap {f : S → M} (hf : ContMDiff (𝓡 m) (𝓡 n) ∞ f)
    (hi : ∀ x, Function.Injective (mfderiv (𝓡 m) (𝓡 n) f x)) (p : S) (q : M) {y : Eu m}
    (hy : y ∈ (chartAt (Eu m) p).target)
    (hyq : f ((chartAt (Eu m) p).symm y) ∈ (chartAt (Eu n) q).source) :
    Function.Injective
      (fderiv ℝ (fun y => chartAt (Eu n) q (f ((chartAt (Eu m) p).symm y))) y) := by
  have h1 := ((contMDiffAt_chart_symm S p hy).mdifferentiableAt (by simp)).hasMFDerivAt
  have h2 := (hf.mdifferentiableAt (x := (chartAt (Eu m) p).symm y) (by simp)).hasMFDerivAt
  have h3 := ((contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (n := ∞) q)
    hyq).mdifferentiableAt (I := 𝓡 n) (I' := 𝓡 n) (by simp)).hasMFDerivAt
  have h4 := HasMFDerivAt.comp y h3 (HasMFDerivAt.comp y h2 h1)
  have h5 := mfderiv_eu ((contDiffAt_chartMap hf p q hy hyq).differentiableAt (by simp))
  have h6 : ∀ u : Eu m, fderiv ℝ (fun y => chartAt (Eu n) q (f ((chartAt (Eu m) p).symm y))) y u =
      mfderiv (𝓡 n) (𝓡 n) (chartAt (Eu n) q) (f ((chartAt (Eu m) p).symm y))
        (mfderiv (𝓡 m) (𝓡 n) f ((chartAt (Eu m) p).symm y) (chartD p y u)) := fun u =>
    (DFunLike.congr_fun h5 u).symm.trans (DFunLike.congr_fun h4.mfderiv u)
  intro u w huw
  rw [h6, h6] at huw
  exact chartD_injective p hy
    (hi _ ((mdifferentiable_chart (I := 𝓡 n) q).mfderiv_injective hyq huw))

/-- **The variation of a map in charts.** The maps that are `F + θ(s) v` in the charts and that
agree with `f` outside of the support of `v` form a smooth family. -/
private theorem exists_chart_variation {f : S → M} (hf : ContMDiff (𝓡 m) (𝓡 n) ∞ f) (p : S) (q : M)
    {V : Set (Eu m)} (hV : IsOpen V) (hVp : V ⊆ (chartAt (Eu m) p).target)
    (hVq : ∀ y ∈ V, f ((chartAt (Eu m) p).symm y) ∈ (chartAt (Eu n) q).source)
    {F : Eu m → Eu n} (hF : F = fun y => chartAt (Eu n) q (f ((chartAt (Eu m) p).symm y)))
    {v : Eu m → Eu n} (hv : ContDiff ℝ ∞ v) (hvc : HasCompactSupport v) (hvV : tsupport v ⊆ V)
    {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (hθ0 : θ 0 = 0)
    (hθO : ∀ s, ∀ y ∈ V, F y + θ s • v y ∈ (chartAt (Eu n) q).target) :
    ∃ Φ : ℝ × S → M, ContMDiff (𝓘(ℝ).prod (𝓡 m)) (𝓡 n) ∞ Φ ∧ (∀ x, Φ (0, x) = f x) ∧
      (∀ s, ∀ y ∈ V, Φ (s, (chartAt (Eu m) p).symm y) =
        (chartAt (Eu n) q).symm (F y + θ s • v y)) ∧
      ∀ s, ∀ x ∉ (chartAt (Eu m) p).symm '' tsupport v, Φ (s, x) = f x := by
  classical
  have hFs : ContDiffOn ℝ ∞ F V := by
    rw [hF]
    exact contDiffOn_chartMap hf p q hVp hVq
  set φ := chartAt (Eu m) p with hφ
  set ψ := chartAt (Eu n) q with hψ
  let N : Set S := φ.source ∩ φ ⁻¹' V
  have hN : IsOpen N := φ.isOpen_inter_preimage hV
  have hK : IsClosed (φ.symm '' tsupport v) := (IsCompact.image_of_continuousOn hvc
    (φ.continuousOn_symm.mono (hvV.trans hVp))).isClosed
  let G : ℝ × Eu m → Eu n := fun z => F z.2 + θ z.1 • v z.2
  let Φ : ℝ × S → M := fun z => if z.2 ∈ N then ψ.symm (G (z.1, φ z.2)) else f z.2
  have hΦN : ∀ s x, x ∈ N → Φ (s, x) = ψ.symm (F (φ x) + θ s • v (φ x)) := fun s x hx =>
    ite_eq_left hx
  have hΦN' : ∀ s x, x ∉ N → Φ (s, x) = f x := fun s x hx => ite_eq_right hx
  have hFf : ∀ x ∈ N, ψ.symm (F (φ x)) = f x := fun x hx => by
    have h1 : f x ∈ ψ.source := by
      have h2 := hVq _ hx.2
      rwa [φ.left_inv hx.1] at h2
    have h2 : F (φ x) = ψ (f x) := by
      rw [hF]
      beta_reduce
      rw [φ.left_inv hx.1]
    rw [h2, ψ.left_inv h1]
  have hΦK : ∀ s, ∀ x ∉ φ.symm '' tsupport v, Φ (s, x) = f x := by
    intro s x hx
    by_cases hxN : x ∈ N
    · have h1 : v (φ x) = 0 :=
        image_eq_zero_of_notMem_tsupport fun h => hx ⟨φ x, h, φ.left_inv hxN.1⟩
      rw [hΦN s x hxN, h1, smul_zero, add_zero, hFf x hxN]
    · exact hΦN' s x hxN
  have hVN : ∀ y ∈ V, φ.symm y ∈ N := fun y hy =>
    ⟨φ.map_target (hVp hy), by rw [mem_preimage, φ.right_inv (hVp hy)]; exact hy⟩
  refine ⟨Φ, ?_, fun x => ?_, fun s y hy => ?_, hΦK⟩
  · rintro ⟨s, x⟩
    by_cases hx : x ∈ N
    · have h1 : ContMDiffAt (𝓡 m) (𝓡 m) ∞ φ x :=
        contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p) hx.1
      have h2 : ContMDiffAt (𝓘(ℝ).prod (𝓡 m)) 𝓘(ℝ, ℝ × Eu m) ∞
          (fun z : ℝ × S => (z.1, φ z.2)) (s, x) :=
        contMDiffAt_fst.prodMk_space (ContMDiffAt.comp (s, x) h1 contMDiffAt_snd)
      have h3 : ContDiffAt ℝ ∞ G (s, φ x) :=
        (ContDiffAt.comp (s, φ x) (hFs.contDiffAt (hV.mem_nhds hx.2)) contDiffAt_snd).add
          ((hθ.comp contDiff_fst).contDiffAt.smul (hv.comp contDiff_snd).contDiffAt)
      have h4 : ContMDiffAt (𝓘(ℝ).prod (𝓡 m)) (𝓡 n) ∞
          (G ∘ fun z : ℝ × S => (z.1, φ z.2)) (s, x) :=
        ContMDiffAt.comp (g := G) (f := fun z : ℝ × S => (z.1, φ z.2)) (s, x) h3.contMDiffAt h2
      have h5 : ContMDiffAt (𝓘(ℝ).prod (𝓡 m)) (𝓡 n) ∞
          (ψ.symm ∘ (G ∘ fun z : ℝ × S => (z.1, φ z.2))) (s, x) :=
        ContMDiffAt.comp (g := ψ.symm) (f := G ∘ fun z : ℝ × S => (z.1, φ z.2)) (s, x)
          (contMDiffAt_chart_symm M q (hθO s _ hx.2)) h4
      refine h5.congr_of_eventuallyEq ?_
      filter_upwards [(hN.preimage continuous_snd).mem_nhds hx] with z hz using hΦN z.1 z.2 hz
    · have h1 : x ∉ φ.symm '' tsupport v := by
        rintro ⟨y, hy, rfl⟩
        exact hx (hVN y (hvV hy))
      refine (hf.comp contMDiff_snd).contMDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [(hK.isOpen_compl.preimage continuous_snd).mem_nhds h1] with z hz
        using hΦK z.1 z.2 hz
  · by_cases hx : x ∈ N
    · rw [hΦN 0 x hx, hθ0, zero_smul, add_zero, hFf x hx]
    · exact hΦN' 0 x hx
  · rw [hΦN s _ (hVN y hy), φ.right_inv (hVp hy)]

/-- **The area of a variation in charts** is the area over the support of `v`, computed in the
charts, plus a constant. -/
private theorem area_chart_variation (g : SymTensor n M) {f : S → M}
    (hf : ContMDiff (𝓡 m) (𝓡 n) ∞ f) (p : S) (q : M) {V : Set (Eu m)} (hV : IsOpen V)
    (hVp : V ⊆ (chartAt (Eu m) p).target) {F v : Eu m → Eu n} (hvc : HasCompactSupport v)
    (hvV : tsupport v ⊆ V) {θ : ℝ → ℝ}
    (hθO : ∀ s, ∀ y ∈ V, F y + θ s • v y ∈ (chartAt (Eu n) q).target) {Φ : ℝ × S → M}
    (hΦ : ContMDiff (𝓘(ℝ).prod (𝓡 m)) (𝓡 n) ∞ Φ)
    (hΦV : ∀ s, ∀ y ∈ V, Φ (s, (chartAt (Eu m) p).symm y) =
      (chartAt (Eu n) q).symm (F y + θ s • v y))
    (hΦK : ∀ s, ∀ x ∉ (chartAt (Eu m) p).symm '' tsupport v, Φ (s, x) = f x) (s : ℝ) :
    (areaMeasure g S fun x => Φ (s, x)).real univ =
      (∫ y in tsupport v, √(gramB (SymTensor.coord g q (F y + θ s • v y))
        (pd (fun z => F z + θ s • v z) y)).det) +
      (areaMeasure g S f).real ((chartAt (Eu m) p).symm '' tsupport v)ᶜ := by
  have hs : ContMDiff (𝓡 m) (𝓡 n) ∞ fun x => Φ (s, x) :=
    hΦ.comp (contMDiff_const.prodMk contMDiff_id)
  have : IsFiniteMeasure (areaMeasure g S fun x => Φ (s, x)) :=
    ⟨(areaMeasure_univ_ne_top g S hs).lt_top⟩
  set φ := chartAt (Eu m) p with hφ
  set ψ := chartAt (Eu n) q with hψ
  have hK : IsCompact (tsupport v) := hvc
  have hKt : tsupport v ⊆ φ.target := hvV.trans hVp
  have hKc : IsClosed (φ.symm '' tsupport v) :=
    (hK.image_of_continuousOn (φ.continuousOn_symm.mono hKt)).isClosed
  have hKs : φ.symm '' tsupport v ⊆ φ.source := by
    rintro _ ⟨y, hy, rfl⟩
    exact φ.map_target (hKt hy)
  have hKi : φ '' (φ.symm '' tsupport v) = tsupport v := by
    rw [image_image]
    exact (image_congr fun y hy => φ.right_inv (hKt hy)).trans (image_id' _)
  have hdens : ∀ y ∈ V, areaDensity g ((fun x => Φ (s, x)) ∘ φ.symm) y =
      √(gramB (SymTensor.coord g q (F y + θ s • v y)) (pd (fun z => F z + θ s • v z) y)).det := by
    intro y hy
    have h2 : ContMDiffAt (𝓡 m) (𝓡 n) ∞ ((fun x => Φ (s, x)) ∘ φ.symm) y :=
      hs.contMDiffAt.comp y (contMDiffAt_chart_symm S p (hVp hy))
    have h3 : ((fun x => Φ (s, x)) ∘ φ.symm) y = ψ.symm (F y + θ s • v y) := hΦV s y hy
    have h4 : ψ ∘ ((fun x => Φ (s, x)) ∘ φ.symm) =ᶠ[𝓝 y] fun z => F z + θ s • v z := by
      filter_upwards [hV.mem_nhds hy] with z hz
      change ψ (Φ (s, φ.symm z)) = _
      rw [hΦV s z hz, ψ.right_inv (hθO s z hz)]
    rw [areaDensity_eq_coord g q h2 (by rw [h3]; exact ψ.map_target (hθO s y hy)), ← hψ,
      h4.fderiv_eq, h3, ψ.right_inv (hθO s y hy)]
    rfl
  rw [← measureReal_add_measureReal_compl hKc.measurableSet]
  congr 1
  · have h1 : ∫ y in tsupport v, areaDensity g ((fun x => Φ (s, x)) ∘ φ.symm) y =
        (∫⁻ y in tsupport v,
          ENNReal.ofReal (areaDensity g ((fun x => Φ (s, x)) ∘ φ.symm) y)).toReal :=
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun y => Real.sqrt_nonneg _)
        (((continuousOn_areaDensity_chart g S hs p).mono hKt).aestronglyMeasurable
          hK.measurableSet)
    rw [measureReal_def, isAreaMeasure_areaMeasure g S hs p _ hKc.measurableSet hKs, ← hφ, hKi,
      ← h1]
    exact setIntegral_congr_fun hK.measurableSet fun y hy => hdens y (hvV hy)
  · exact congrArg ENNReal.toReal (areaMeasure_congr_of_eqOn g S hs hf hKc.isOpen_compl
      (fun x hx => hΦK s x hx) hKc.measurableSet.compl Subset.rfl)

end Charts

/-- **The first variation of the area in charts.** Let `f` be a closed minimal immersion, let `V` be
an open set in the chart of `S` at `p` that `f` maps into the chart of `M` at `q`. For the map `F`
that represents `f` and every smooth field `v` with compact support in `V` the first variation of
the area vanishes. -/
theorem first_variation_chart {M : ClosedManifold n} {S : ClosedManifold m} {g : SymTensor n M}
    (hg : g ∈ Met n M) {f : S → M} (hf : IsMinimalImmersion g S f) (p : S) (q : M) {V : Set (Eu m)}
    (hV : IsOpen V) (hVp : V ⊆ (chartAt (Eu m) p).target)
    (hVq : ∀ y ∈ V, f ((chartAt (Eu m) p).symm y) ∈ (chartAt (Eu n) q).source)
    {F : Eu m → Eu n} (hF : F = fun y => chartAt (Eu n) q (f ((chartAt (Eu m) p).symm y)))
    {v : Eu m → Eu n} (hv : ContDiff ℝ ∞ v) (hvc : HasCompactSupport v) (hvV : tsupport v ⊆ V) :
    ∫ y, √(gramB (SymTensor.coord g q (F y)) (pd F y)).det *
      ∑ i, ∑ j, (gramB (SymTensor.coord g q (F y)) (pd F y))⁻¹ i j *
        (SymTensor.coord g q (F y) (pd F y i) (pd v y j) +
          1 / 2 * (fderiv ℝ (SymTensor.coord g q) (F y) (v y) : Bil n) (pd F y i) (pd F y j)) =
      0 := by
  have hFs : ContDiffOn ℝ ∞ F V := by
    rw [hF]
    exact contDiffOn_chartMap hf.smooth p q hVp hVq
  have hFi : ∀ y ∈ V, Function.Injective (fderiv ℝ F y) := by
    rw [hF]
    exact fun y hy => injective_fderiv_chartMap hf.smooth hf.immersion p q (hVp hy) (hVq y hy)
  have hFO : MapsTo F V (chartAt (Eu n) q).target := fun y hy => by
    rw [hF]
    exact (chartAt (Eu n) q).map_source (hVq y hy)
  have hK : IsCompact (tsupport v) := hvc
  obtain ⟨δ, hδ, hthick⟩ := (hK.image_of_continuousOn
    (hFs.continuousOn.mono hvV)).exists_thickening_subset_open (chartAt (Eu n) q).open_target
      (image_subset_iff.2 fun y hy => hFO (hvV hy))
  obtain ⟨C, hC⟩ := hvc.exists_bound_of_continuous hv.continuous
  obtain ⟨θ, hθ, hθ0, hθ1, hθδ⟩ := exists_bounded_time hδ ((norm_nonneg _).trans (hC 0)) (Eu n)
  have hθO : ∀ s, ∀ y ∈ V, F y + θ s • v y ∈ (chartAt (Eu n) q).target := by
    intro s y hy
    by_cases hyK : y ∈ tsupport v
    · refine hthick (Metric.mem_thickening_iff.2 ⟨F y, mem_image_of_mem F hyK, ?_⟩)
      rw [dist_eq_norm, add_sub_cancel_left]
      exact hθδ s _ (hC y)
    · rw [image_eq_zero_of_notMem_tsupport hyK, smul_zero, add_zero]
      exact hFO hy
  obtain ⟨Φ, hΦs, hΦ0, hΦV, hΦK⟩ :=
    exists_chart_variation hf.smooth p q hV hVp hVq hF hv hvc hvV hθ hθ0 hθO
  have h1 := hf.critical Φ hΦs hΦ0
  have h2 := funext (area_chart_variation g hf.smooth p q hV hVp hvc hvV hθO hΦs hΦV hΦK)
  rw [h2] at h1
  exact ((hasDerivAt_area_line hV (chartAt (Eu n) q).open_target (isRep_symTensor.smooth g q)
    (fun z _ => coord_symm g q z) (fun z hz _ => coord_pos hg q hz) hFs hFO hFi hv hvc hvV hθ hθ0
    hθ1 hθO).add_const _).unique h1

/-- **A closed minimal immersion satisfies the minimal surface equation** in all charts, for a
Riemannian metric on the target. -/
theorem isMinimalAt_chart {M : ClosedManifold n} {S : ClosedManifold m} {g : SymTensor n M}
    (hg : g ∈ Met n M) {f : S → M} (hf : IsMinimalImmersion g S f) (p : S) (q : M) {y : Eu m}
    (hy : y ∈ (chartAt (Eu m) p).target)
    (hyq : f ((chartAt (Eu m) p).symm y) ∈ (chartAt (Eu n) q).source) :
    IsMinimalAt (SymTensor.coord g q)
      (fun y => chartAt (Eu n) q (f ((chartAt (Eu m) p).symm y))) y := by
  let V : Set (Eu m) := (chartAt (Eu m) p).target ∩
    (chartAt (Eu m) p).symm ⁻¹' (f ⁻¹' (chartAt (Eu n) q).source)
  have hV : IsOpen V := (chartAt (Eu m) p).isOpen_inter_preimage_symm
    ((chartAt (Eu n) q).open_source.preimage hf.smooth.continuous)
  have hVp : V ⊆ (chartAt (Eu m) p).target := inter_subset_left
  have hVq : ∀ y ∈ V, f ((chartAt (Eu m) p).symm y) ∈ (chartAt (Eu n) q).source :=
    fun _ hy => hy.2
  exact isMinimalAt_of_weak hV (chartAt (Eu n) q).open_target (isRep_symTensor.smooth g q)
    (fun z _ => coord_symm g q z) (fun z hz _ => coord_pos hg q hz)
    (contDiffOn_chartMap hf.smooth p q hVp hVq)
    (fun y hy => (chartAt (Eu n) q).map_source (hVq y hy))
    (fun y hy => injective_fderiv_chartMap hf.smooth hf.immersion p q (hVp hy) (hVq y hy))
    (fun v hv hvc hvV => first_variation_chart hg hf p q hV hVp hVq rfl hv hvc hvV) y ⟨hy, hyq⟩

end DistinctAreas
