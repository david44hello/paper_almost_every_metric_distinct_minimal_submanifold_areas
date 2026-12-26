/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Minimal.Equation
public import DistinctAreas.Geometry.VariedVarifold

/-!
# The quasilinear system for minimal graphs

For a map `F` with `T (F y) = y`, where `T : ℝ^n → ℝ^m` is linear, the minimal surface equation is
equivalent to a system with the scalar principal part `∑ g^{ij} ∂_i ∂_j F` and a right-hand side
that is a smooth function of `F` and `dF`.
-/

@[expose] public section

open scoped ContDiff Topology Matrix
open Set Filter

namespace DistinctAreas

variable {m n : ℕ}

/-- The linear map `ℝ^m → ℝ^n` with given images of the unit vectors. -/
noncomputable def frameMap (p : Fin m → Eu n) : Eu m →L[ℝ] Eu n :=
  ∑ i, (EuclideanSpace.proj i : Eu m →L[ℝ] ℝ).smulRight (p i)

/-- The formula for `frameMap`. -/
theorem frameMap_apply (p : Fin m → Eu n) (v : Eu m) : frameMap p v = ∑ i, v i • p i := by
  simp [frameMap, sum_apply]

/-- The images of the unit vectors. -/
theorem frameMap_stdE (p : Fin m → Eu n) (i : Fin m) : frameMap p (stdE i) = p i := by
  rw [frameMap_apply]
  simp [stdE]

/-- The Gram matrix of independent vectors is positive definite. -/
theorem posDef_gramB {b : Bil n} (hs : ∀ v w, b v w = b w v) (hp : ∀ v, v ≠ 0 → 0 < b v v)
    {p : Fin m → Eu n} (hi : LinearIndependent ℝ p) : (gramB b p).PosDef := by
  have hinj : Function.Injective (frameMap p) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    rw [frameMap_apply] at hv
    have h1 := Fintype.linearIndependent_iff.1 hi (fun i => v i) hv
    ext i
    exact h1 i
  have h := posDef_of_form (b.bilinearComp (frameMap p) (frameMap p)) (fun v w => hs _ _)
    (fun v hv => hp _ fun h0 => hv (hinj (h0.trans (map_zero _).symm)))
    (ContinuousLinearMap.id ℝ (Eu m)) Function.injective_id
  convert h using 1
  ext i j
  simp [gramB, frameMap_stdE]

/-- The matrix of a form in the standard basis. -/
noncomputable def stdGram (b : Bil n) : Matrix (Fin n) (Fin n) ℝ := gramB b fun k => stdE k

/-- The matrix of a scalar product is positive definite. -/
theorem posDef_stdGram {b : Bil n} (hs : ∀ v w, b v w = b w v) (hp : ∀ v, v ≠ 0 → 0 < b v v) :
    (stdGram b).PosDef := posDef_gramB hs hp linearIndependent_unit

/-- The vector that represents a linear functional, given by its values `c` on the standard basis,
for the scalar product `b`. -/
noncomputable def riesz (b : Bil n) (c : Fin n → ℝ) : Eu n :=
  ∑ k, (∑ l, (stdGram b)⁻¹ k l * c l) • stdE k

/-- The scalar product of `riesz b c` with a vector is the value of the linear functional. -/
theorem bil_riesz {b : Bil n} (hs : ∀ v w, b v w = b w v) (hp : ∀ v, v ≠ 0 → 0 < b v v)
    (c : Fin n → ℝ) (ν : Eu n) : b (riesz b c) ν = ∑ r, ν r * c r := by
  have h1 : (stdGram b)⁻¹ * stdGram b = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (posDef_stdGram hs hp).det_pos.ne')
  have hG : ∀ k r, b (stdE k) (stdE r) = stdGram b k r := fun k r => rfl
  have hGt : (stdGram b)ᵀ = stdGram b := by
    ext k r
    exact hs _ _
  have h2 : ∀ r, b (riesz b c) (stdE r) = c r := by
    intro r
    have h3 : ∀ l, ∑ k, (stdGram b)⁻¹ k l * stdGram b k r = (1 : Matrix (Fin n) (Fin n) ℝ) r l := by
      intro l
      have h4 : ((stdGram b)⁻¹ᵀ * stdGram b) l r = (1 : Matrix (Fin n) (Fin n) ℝ) r l := by
        rw [Matrix.transpose_nonsing_inv, hGt, h1, Matrix.one_apply, Matrix.one_apply]
        simp only [eq_comm]
      rw [← h4, Matrix.mul_apply]
      rfl
    calc b (riesz b c) (stdE r)
        = ∑ k, (∑ l, (stdGram b)⁻¹ k l * c l) * stdGram b k r := by
          simp only [riesz, map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, hG]
      _ = ∑ l, ∑ k, (stdGram b)⁻¹ k l * c l * stdGram b k r := by
          simp only [Finset.sum_mul]
          exact Finset.sum_comm
      _ = ∑ l, (1 : Matrix (Fin n) (Fin n) ℝ) r l * c l := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [← h3 l, Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ => by ring
      _ = c r := by simp [Matrix.one_apply]
  conv_lhs => rw [eq_sum_stdE ν]
  simp only [map_sum, map_smul, h2, smul_eq_mul]

/-- The coefficients of the terms of first order. -/
noncomputable def lowerCoeff (b : Eu n → Bil n) (q : Eu n × (Fin m → Eu n)) (k : Fin n) : ℝ :=
  ∑ i, ∑ j, (gramB (b q.1) q.2)⁻¹ i j * lowerTerm (fderiv ℝ b q.1) q.2 i j (stdE k)

/-- The Christoffel term of the minimal surface equation. -/
noncomputable def christoffel (b : Eu n → Bil n) (q : Eu n × (Fin m → Eu n)) : Eu n :=
  riesz (b q.1) (lowerCoeff b q)

/-- The right-hand side of the system for graphs. -/
noncomputable def graphRhs (b : Eu n → Bil n) (T : Eu n →L[ℝ] Eu m) (q : Eu n × (Fin m → Eu n)) :
    Eu n := ∑ k, (T (christoffel b q)) k • q.2 k - christoffel b q

/-- The scalar product of the Christoffel term with a vector `ν` is the sum of the terms of first
order in the minimal surface equation. -/
theorem bil_christoffel {b : Eu n → Bil n} {q : Eu n × (Fin m → Eu n)}
    (hs : ∀ v w, b q.1 v w = b q.1 w v) (hp : ∀ v, v ≠ 0 → 0 < b q.1 v v) (ν : Eu n) :
    b q.1 (christoffel b q) ν =
      ∑ i, ∑ j, (gramB (b q.1) q.2)⁻¹ i j * lowerTerm (fderiv ℝ b q.1) q.2 i j ν := by
  rw [christoffel, bil_riesz hs hp]
  have h1 : ∀ i j, lowerTerm (fderiv ℝ b q.1) q.2 i j ν =
      ∑ r, ν r * lowerTerm (fderiv ℝ b q.1) q.2 i j (stdE r) := by
    intro i j
    unfold lowerTerm
    conv_lhs => rw [eq_sum_stdE ν]
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum, mul_sub,
      Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun r _ => by ring
  simp only [h1, lowerCoeff, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ => by ring

/-- The right-hand side of the system is smooth where the vectors `p` are independent. -/
theorem contDiffAt_graphRhs {b : Eu n → Bil n} (T : Eu n →L[ℝ] Eu m) {O : Set (Eu n)}
    (hO : IsOpen O) (hb : ContDiffOn ℝ ∞ b O) (hbs : ∀ z ∈ O, ∀ v w, b z v w = b z w v)
    (hbp : ∀ z ∈ O, ∀ v, v ≠ 0 → 0 < b z v v) {z : Eu n} (hz : z ∈ O) {p : Fin m → Eu n}
    (hp : LinearIndependent ℝ p) : ContDiffAt ℝ ∞ (graphRhs b T) (z, p) ∧
      ∀ i j, ContDiffAt ℝ ∞ (fun q : Eu n × (Fin m → Eu n) => (gramB (b q.1) q.2)⁻¹ i j)
        (z, p) := by
  set s₀ : Set (Eu n × (Fin m → Eu n)) := O ×ˢ univ with hs₀
  have hs₀o : IsOpen s₀ := hO.prod isOpen_univ
  have hb0 : ContDiffOn ℝ ∞ (fun q : Eu n × (Fin m → Eu n) => b q.1) s₀ :=
    hb.comp contDiffOn_fst fun q hq => hq.1
  have hdb : ContDiffOn ℝ ∞ (fun q : Eu n × (Fin m → Eu n) => fderiv ℝ b q.1) s₀ :=
    (hb.fderiv_of_isOpen (m := ∞) hO (by simp)).comp contDiffOn_fst fun q hq => hq.1
  have hpr : ∀ i, ContDiffOn ℝ ∞ (fun q : Eu n × (Fin m → Eu n) => q.2 i) s₀ := fun i =>
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => Eu n) i).comp
      (ContinuousLinearMap.snd ℝ (Eu n) (Fin m → Eu n))).contDiff.contDiffOn
  have hG : ∀ i j, ContDiffOn ℝ ∞ (fun q : Eu n × (Fin m → Eu n) => gramB (b q.1) q.2 i j) s₀ :=
    fun i j => (hb0.clm_apply (hpr i)).clm_apply (hpr j)
  set s : Set (Eu n × (Fin m → Eu n)) := s₀ ∩ (fun q => (gramB (b q.1) q.2).det) ⁻¹' {0}ᶜ with hs
  have hso : IsOpen s := (contDiffOn_det hG).continuousOn.isOpen_inter_preimage hs₀o
    isOpen_compl_singleton
  have hmem : (z, p) ∈ s := ⟨⟨hz, mem_univ _⟩, (posDef_gramB (hbs z hz) (hbp z hz) hp).det_pos.ne'⟩
  have hss : s ⊆ s₀ := inter_subset_left
  have hinv : ∀ i j, ContDiffOn ℝ ∞
      (fun q : Eu n × (Fin m → Eu n) => (gramB (b q.1) q.2)⁻¹ i j) s :=
    contDiffOn_matrix_inv (fun i j => (hG i j).mono hss) fun q hq => hq.2
  have hlow : ∀ i j k, ContDiffOn ℝ ∞ (fun q : Eu n × (Fin m → Eu n) =>
      lowerTerm (fderiv ℝ b q.1) q.2 i j (stdE k)) s := by
    intro i j k
    have h1 : ContDiffOn ℝ ∞ (fun q : Eu n × (Fin m → Eu n) =>
        (fderiv ℝ b q.1 (q.2 i) : Bil n) (q.2 j) (stdE k)) s₀ :=
      ((hdb.clm_apply (hpr i)).clm_apply (hpr j)).clm_apply contDiffOn_const
    have h2 : ContDiffOn ℝ ∞ (fun q : Eu n × (Fin m → Eu n) =>
        (fderiv ℝ b q.1 (stdE k) : Bil n) (q.2 i) (q.2 j)) s₀ :=
      ((hdb.clm_apply contDiffOn_const).clm_apply (hpr i)).clm_apply (hpr j)
    exact (h1.sub (contDiffOn_const.mul h2)).mono hss
  have hcoef : ∀ k, ContDiffOn ℝ ∞ (fun q : Eu n × (Fin m → Eu n) => lowerCoeff b q k) s := fun k =>
    ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => (hinv i j).mul (hlow i j k)
  have hstd : ∀ k l, ContDiffOn ℝ ∞
      (fun q : Eu n × (Fin m → Eu n) => (stdGram (b q.1))⁻¹ k l) s :=
    contDiffOn_matrix_inv (fun i j => ((hb0.clm_apply contDiffOn_const).clm_apply
      contDiffOn_const).mono hss)
      fun q hq => (posDef_stdGram (hbs _ hq.1.1) (hbp _ hq.1.1)).det_pos.ne'
  have hchr : ContDiffOn ℝ ∞ (christoffel b (m := m)) s := by
    have h1 : ∀ k, ContDiffOn ℝ ∞ (fun q : Eu n × (Fin m → Eu n) =>
        ∑ l, (stdGram (b q.1))⁻¹ k l * lowerCoeff b q l) s := fun k =>
      ContDiffOn.sum fun l _ => (hstd k l).mul (hcoef l)
    have h2 : ContDiffOn ℝ ∞ (fun q : Eu n × (Fin m → Eu n) =>
        ∑ k, (∑ l, (stdGram (b q.1))⁻¹ k l * lowerCoeff b q l) • (stdE k : Eu n)) s :=
      ContDiffOn.sum fun k _ => (h1 k).smul contDiffOn_const
    exact h2
  have hT : ∀ k, ContDiffOn ℝ ∞ (fun q : Eu n × (Fin m → Eu n) => (T (christoffel b q)) k) s :=
    fun k => ((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp T.contDiff).comp_contDiffOn hchr
  have hQ : ContDiffOn ℝ ∞ (graphRhs b T) s := by
    have h1 : ContDiffOn ℝ ∞ (fun q : Eu n × (Fin m → Eu n) =>
        ∑ k, (T (christoffel b q)) k • q.2 k) s :=
      ContDiffOn.sum fun k _ => (hT k).smul ((hpr k).mono hss)
    exact h1.sub hchr
  exact ⟨hQ.contDiffAt (hso.mem_nhds hmem), fun i j => (hinv i j).contDiffAt (hso.mem_nhds hmem)⟩

/-- For a graph the projection of the first derivatives is the identity. -/
theorem graph_derivatives {F : Eu m → Eu n} {y : Eu m} (T : Eu n →L[ℝ] Eu m)
    (hF : ContDiffAt ℝ ∞ F y) (hT : ∀ᶠ z in 𝓝 y, T (F z) = z) :
    (∀ v, T (fderiv ℝ F y v) = v) ∧ ∀ v w, T (fderiv ℝ (fderiv ℝ F) y v w) = 0 := by
  have h1 : ∀ᶠ z in 𝓝 y, T ∘L fderiv ℝ F z = ContinuousLinearMap.id ℝ (Eu m) := by
    filter_upwards [hT.eventually_nhds,
      (hF.of_le (m := 1) (by exact_mod_cast le_top)).eventually (by simp)] with z h2 h3
    have h4 : (fun z => T (F z)) =ᶠ[𝓝 z] id := h2
    have h5 : HasFDerivAt (fun z => T (F z)) (T ∘L fderiv ℝ F z) z :=
      T.hasFDerivAt.comp z (h3.differentiableAt (by simp)).hasFDerivAt
    exact (h4.hasFDerivAt_iff.1 h5).unique (hasFDerivAt_id z)
  refine ⟨fun v => congrArg (fun L : Eu m →L[ℝ] Eu m => L v) h1.self_of_nhds, fun v w => ?_⟩
  have h2 : DifferentiableAt ℝ (fderiv ℝ F) y :=
    (hF.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have h3 : HasFDerivAt (fun z => T ∘L fderiv ℝ F z)
      ((ContinuousLinearMap.compL ℝ (Eu m) (Eu n) (Eu m) T) ∘L fderiv ℝ (fderiv ℝ F) y) y :=
    (ContinuousLinearMap.compL ℝ (Eu m) (Eu n) (Eu m) T).hasFDerivAt.comp y h2.hasFDerivAt
  have h4 : (fun z => T ∘L fderiv ℝ F z) =ᶠ[𝓝 y] fun _ => ContinuousLinearMap.id ℝ (Eu m) := h1
  have h5 := (h4.hasFDerivAt_iff.1 h3).unique (hasFDerivAt_const _ y)
  exact congrArg (fun L : Eu m →L[ℝ] Eu m →L[ℝ] Eu m => L v w) h5

/-- The partial derivatives of a graph are linearly independent. -/
theorem linearIndependent_pd {F : Eu m → Eu n} {y : Eu m} (T : Eu n →L[ℝ] Eu m)
    (hT : ∀ v, T (fderiv ℝ F y v) = v) : LinearIndependent ℝ (pd F y) := by
  refine LinearIndependent.of_comp T.toLinearMap ?_
  have h1 : T.toLinearMap ∘ pd F y = fun i => (stdE i : Eu m) := by
    funext i
    exact hT _
  rw [h1]
  exact linearIndependent_unit

/-- **The quasilinear system for minimal graphs.** Let `F` be smooth near `y` with `T (F z) = z`,
let `b` be a scalar product at the point `F y`, and let the minimal surface equation hold at `y`.
Then `∑ g^{ij} ∂_i ∂_j F = graphRhs (F, dF)` at `y`. -/
theorem graph_system {b : Eu n → Bil n} (T : Eu n →L[ℝ] Eu m) {F : Eu m → Eu n} {y : Eu m}
    (hbs : ∀ v w, b (F y) v w = b (F y) w v) (hbp : ∀ v, v ≠ 0 → 0 < b (F y) v v)
    (hF : ContDiffAt ℝ ∞ F y) (hT : ∀ᶠ z in 𝓝 y, T (F z) = z) (hmin : IsMinimalAt b F y) :
    ∑ i, ∑ j, (gramB (b (F y)) (pd F y))⁻¹ i j • fderiv ℝ (fderiv ℝ F) y (stdE i) (stdE j) =
      graphRhs b T (F y, pd F y) := by
  obtain ⟨hT1, hT2⟩ := graph_derivatives T hF hT
  have hli := linearIndependent_pd T hT1
  set p := pd F y with hp
  set A := (gramB (b (F y)) p)⁻¹ with hA
  set Γ := christoffel b (F y, p) with hΓ
  set R := ∑ i, ∑ j, A i j • fderiv ℝ (fderiv ℝ F) y (stdE i) (stdE j) with hR
  have hA1 : A * (Matrix.of fun i j => b (F y) (p i) (p j)) = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (posDef_gramB hbs hbp hli).det_pos.ne')
  -- `R + Γ` is orthogonal to every normal vector
  have h1 : ∀ ν, (∀ j, b (F y) (p j) ν = 0) → b (F y) (R + Γ) ν = 0 := by
    intro ν hν
    have h2 := hmin ν hν
    have h3 := bil_christoffel (q := (F y, p)) hbs hbp ν
    rw [map_add, add_apply, hΓ, h3, hR]
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
    rw [← h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [mul_add]
  -- so it is tangential
  set P := ∑ i, ∑ j, A i j • b (F y) (p i) (R + Γ) • p j with hP
  have h2 : ∀ k, b (F y) (p k) (R + Γ - P) = 0 := by
    intro k
    rw [map_sub, (AreaAux.projection_formula (b (F y)) hbs p hA1 k).2 (R + Γ), sub_self]
  have h3 : ∀ ν, (∀ k, b (F y) (p k) ν = 0) → b (F y) P ν = 0 := by
    intro ν hν
    rw [hP]
    simp only [map_sum, map_smul, sum_apply, smul_apply, hν, smul_zero, Finset.sum_const_zero]
  have hsub : ∀ u v ν, b (F y) (u - v) ν = b (F y) u ν - b (F y) v ν := fun u v ν => by
    rw [map_sub, sub_apply]
  have h4 : R + Γ - P = 0 := by
    by_contra h0
    have h5 := hbp _ h0
    rw [hsub, h1 _ h2, h3 _ h2, sub_zero] at h5
    exact lt_irrefl _ h5
  -- the coefficients are read off with `T`
  have h5 : R + Γ = ∑ j, (∑ i, A i j * b (F y) (p i) (R + Γ)) • p j := by
    refine (sub_eq_zero.1 h4).trans ?_
    rw [hP, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_smul]
    exact Finset.sum_congr rfl fun i _ => smul_smul _ _ _
  have hTp : ∀ j, T (p j) = stdE j := fun j => hT1 _
  have hTR : T R = 0 := by
    rw [hR]
    simp only [map_sum, map_smul, hT2, smul_zero, Finset.sum_const_zero]
  have h6 : ∀ k, (T Γ) k = ∑ i, A i k * b (F y) (p i) (R + Γ) := by
    intro k
    have h7 : T Γ = ∑ j, (∑ i, A i j * b (F y) (p i) (R + Γ)) • stdE j := by
      rw [← zero_add (T Γ), ← hTR, ← map_add]
      conv_lhs => rw [h5]
      simp only [map_sum, map_smul, hTp]
    rw [h7]
    simp [stdE, Pi.single_apply]
  rw [graphRhs, eq_sub_iff_add_eq, h5]
  exact Finset.sum_congr rfl fun k _ => by rw [← hΓ, h6 k]

end DistinctAreas
