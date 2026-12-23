/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Analysis.SmoothSolution
public import DistinctAreas.Analysis.DuBoisReymond
public import DistinctAreas.Network.Functional

/-!
# Regularity of critical curves of an energy

A curve in a Euclidean space with a square integrable velocity that is critical for the energy
`∫ K (w) (w', w')`, with fixed end points, is smooth, and the energy density is constant.
-/

@[expose] public section

open scoped ContDiff Topology ENNReal InnerProductSpace
open MeasureTheory Set Filter

namespace DistinctAreas

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The composition of a smooth function with a trilinear map is smooth. -/
theorem contDiff_trilinear_comp {B H X : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (L : B →L[ℝ] H →L[ℝ] H →L[ℝ] ℝ) {f : X → B} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ fun x => L (f x) := by
  have h0 : ContDiff ℝ ∞ L :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := B) (F := H →L[ℝ] H →L[ℝ] ℝ) L
  exact h0.comp hf

omit [FiniteDimensional ℝ V] in
/-- The bilinear map of a smooth field of forms is smooth. -/
theorem contDiff_bil_comp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : X → BForm V}
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ fun x => BForm.bil (f x) :=
  contDiff_trilinear_comp BForm.bil hf

/-- The derivative of a trilinear expression along three curves. -/
theorem hasDerivAt_trilinear {B H : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup H] [NormedSpace ℝ H] (L : B →L[ℝ] H →L[ℝ] H →L[ℝ] ℝ) {k : ℝ → B}
    {a b : ℝ → H} {k' : B} {a' b' : H} {t : ℝ} (hk : HasDerivAt k k' t) (ha : HasDerivAt a a' t)
    (hb : HasDerivAt b b' t) : HasDerivAt (fun s => L (k s) (a s) (b s))
      (L k' (a t) (b t) + L (k t) a' (b t) + L (k t) (a t) b') t := by
  have h0 : HasFDerivAt L L (k t) :=
    ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := B) (F := H →L[ℝ] H →L[ℝ] ℝ) L
  have h1 : HasDerivAt (fun s => L (k s)) (L k') t :=
    HasFDerivAt.comp_hasDerivAt (E := H →L[ℝ] H →L[ℝ] ℝ) (F := B) t h0 hk
  simpa only [add_apply] using (h1.clm_apply ha).clm_apply hb

/-! ### The momentum and the force -/

/-- The vector that represents a linear functional. -/
noncomputable def rieszVec : (V →L[ℝ] ℝ) →L[ℝ] V :=
  ∑ i, (ContinuousLinearMap.apply ℝ ℝ (stdOrthonormalBasis ℝ V i)).smulRight
    (stdOrthonormalBasis ℝ V i)

/-- A linear functional is a sum over an orthonormal basis. -/
theorem apply_eq_sum_basis (φ : V →L[ℝ] ℝ) (x : V) :
    φ x = ∑ i, φ (stdOrthonormalBasis ℝ V i) * ⟪stdOrthonormalBasis ℝ V i, x⟫_ℝ := by
  conv_lhs => rw [← (stdOrthonormalBasis ℝ V).sum_repr' x]
  simp only [map_sum, map_smul, smul_eq_mul, mul_comm]

/-- The scalar product with the vector that represents a functional is the value of the
functional. -/
theorem inner_rieszVec (φ : V →L[ℝ] ℝ) (x : V) : ⟪rieszVec φ, x⟫_ℝ = φ x := by
  rw [apply_eq_sum_basis φ x]
  simp only [rieszVec, sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.apply_apply, sum_inner, real_inner_smul_left]

/-- The linear map from velocities to momenta of a field of bilinear forms. -/
noncomputable def momentumMap (K : V → BForm V) (z : V) : V →L[ℝ] V :=
  rieszVec ∘L BForm.bil (K z)

/-- The scalar product with the momentum of `a` is the form on `a`. -/
theorem inner_momentumMap (K : V → BForm V) (z a x : V) :
    ⟪momentumMap K z a, x⟫_ℝ = BForm.bil (K z) a x := inner_rieszVec _ _

theorem contDiff_momentumMap {K : V → BForm V} (hK : ContDiff ℝ ∞ K) :
    ContDiff ℝ ∞ (momentumMap K) := by
  exact contDiff_const.clm_comp (contDiff_bil_comp hK)

/-- For a positive form the map from velocities to momenta is invertible. -/
theorem exists_momentumMap_equiv {K : V → BForm V} {c : ℝ} (hc : 0 < c)
    (hpos : ∀ z a, c * ‖a‖ ^ 2 ≤ BForm.bil (K z) a a) (z : V) :
    ∃ e : V ≃L[ℝ] V, (e : V →L[ℝ] V) = momentumMap K z := by
  have hinj : Function.Injective (momentumMap K z).toLinearMap := by
    refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
    have h1 : BForm.bil (K z) a a = 0 := by
      rw [← inner_momentumMap, show momentumMap K z a = 0 from ha, inner_zero_left]
    have h2 := hpos z a
    rw [h1] at h2
    have h3 : ‖a‖ ^ 2 ≤ 0 := by
      by_contra h4
      exact absurd h2 (not_le.2 (mul_pos hc (not_le.1 h4)))
    exact norm_eq_zero.1 (pow_eq_zero_iff (by norm_num) |>.1 (le_antisymm h3 (by positivity)))
  exact ⟨(LinearEquiv.ofInjectiveEndo _ hinj).toContinuousLinearEquiv, by ext a; rfl⟩

/-- The linear map from momenta to velocities. -/
noncomputable def velocityMap (K : V → BForm V) (z : V) : V →L[ℝ] V :=
  ContinuousLinearMap.inverse (momentumMap K z)

/-- The two maps between velocities and momenta are inverse to each other. -/
theorem velocityMap_momentumMap {K : V → BForm V} {c : ℝ} (hc : 0 < c)
    (hpos : ∀ z a, c * ‖a‖ ^ 2 ≤ BForm.bil (K z) a a) (z a : V) :
    velocityMap K z (momentumMap K z a) = a ∧ momentumMap K z (velocityMap K z a) = a := by
  obtain ⟨e, he⟩ := exists_momentumMap_equiv hc hpos z
  rw [velocityMap, ← he, ContinuousLinearMap.inverse_equiv]
  exact ⟨e.symm_apply_apply a, e.apply_symm_apply a⟩

/-- The map from momenta to velocities depends smoothly on the point, for a smooth and uniformly
positive field. -/
theorem contDiff_velocityMap {K : V → BForm V} (hK : ContDiff ℝ ∞ K) {c : ℝ} (hc : 0 < c)
    (hpos : ∀ z a, c * ‖a‖ ^ 2 ≤ BForm.bil (K z) a a) : ContDiff ℝ ∞ (velocityMap K) := by
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  obtain ⟨e, he⟩ := exists_momentumMap_equiv hc hpos z
  have h1 : ContDiffAt ℝ ∞ (ContinuousLinearMap.inverse : (V →L[ℝ] V) → V →L[ℝ] V)
      (momentumMap K z) := he ▸ contDiffAt_map_inverse e
  exact h1.comp z (contDiff_momentumMap hK).contDiffAt

/-- The vector `x ↦ (1/2) (DK (z) x) (a, a)`. -/
noncomputable def forceVec (K : V → BForm V) (z a : V) : V :=
  ∑ i, (BForm.bil (fderiv ℝ K z (stdOrthonormalBasis ℝ V i)) a a / 2) • stdOrthonormalBasis ℝ V i

theorem inner_forceVec (K : V → BForm V) (z a x : V) :
    ⟪forceVec K z a, x⟫_ℝ = BForm.bil (fderiv ℝ K z x) a a / 2 := by
  let φ : V →L[ℝ] ℝ := (ContinuousLinearMap.apply ℝ ℝ a) ∘L
    (ContinuousLinearMap.apply ℝ (V →L[ℝ] ℝ) a) ∘L BForm.bil ∘L fderiv ℝ K z
  have h1 : BForm.bil (fderiv ℝ K z x) a a = φ x := rfl
  rw [h1, apply_eq_sum_basis φ x, forceVec, sum_inner, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_left]
  change φ _ / 2 * _ = _
  ring

theorem contDiff_forceVec {K : V → BForm V} (hK : ContDiff ℝ ∞ K) :
    ContDiff ℝ ∞ fun x : V × V => forceVec K x.1 x.2 := by
  have h1 : ContDiff ℝ ∞ (fderiv ℝ K) := hK.fderiv_right (by simp)
  refine ContDiff.sum fun i _ => ContDiff.smul (ContDiff.div_const ?_ 2) contDiff_const
  have h2 : ContDiff ℝ ∞ fun x : V × V => fderiv ℝ K x.1 (stdOrthonormalBasis ℝ V i) :=
    (h1.comp contDiff_fst).clm_apply contDiff_const
  exact ((contDiff_bil_comp h2).clm_apply contDiff_snd).clm_apply contDiff_snd

/-- The force is bounded by the square of the velocity, on compact sets of positions. -/
theorem exists_forceVec_bound {K : V → BForm V} (hK : ContDiff ℝ ∞ K) {s : Set V}
    (hs : IsCompact s) : ∃ C, ∀ z ∈ s, ∀ a, ‖forceVec K z a‖ ≤ C * ‖a‖ ^ 2 := by
  have h1 : ContDiff ℝ ∞ (fderiv ℝ K) := hK.fderiv_right (by simp)
  have h2 : Continuous fun z => ∑ i, ‖fderiv ℝ K z (stdOrthonormalBasis ℝ V i)‖ :=
    continuous_finsetSum _ fun i _ => (h1.continuous.clm_apply continuous_const).norm
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuousOn h2.continuousOn
  refine ⟨C, fun z hz a => ?_⟩
  have h3 : ∑ i, ‖fderiv ℝ K z (stdOrthonormalBasis ℝ V i)‖ ≤ C := (le_abs_self _).trans (hC z hz)
  calc ‖forceVec K z a‖ ≤ ∑ i, ‖(BForm.bil (fderiv ℝ K z (stdOrthonormalBasis ℝ V i)) a a / 2) •
        stdOrthonormalBasis ℝ V i‖ := norm_sum_le _ _
    _ ≤ ∑ i, ‖fderiv ℝ K z (stdOrthonormalBasis ℝ V i)‖ * ‖a‖ ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_smul, (stdOrthonormalBasis ℝ V).norm_eq_one, mul_one, norm_div, Real.norm_two]
      have h4 := (BForm.bil (fderiv ℝ K z (stdOrthonormalBasis ℝ V i))).le_opNorm₂ a a
      rw [BForm.norm_bil, mul_assoc, ← pow_two] at h4
      have h5 : 0 ≤ ‖BForm.bil (fderiv ℝ K z (stdOrthonormalBasis ℝ V i)) a a‖ := norm_nonneg _
      linarith
    _ ≤ C * ‖a‖ ^ 2 := by rw [← Finset.sum_mul]; gcongr

/-! ### Smoothness -/

omit [FiniteDimensional ℝ V] in
/-- The derivative of a form along a curve on two vector fields along the curve. -/
theorem hasDerivAt_bil_curve {K : V → BForm V} (hK : ContDiff ℝ ∞ K) {W a b : ℝ → V}
    {W' a' b' : V} {t : ℝ} (hW : HasDerivAt W W' t) (ha : HasDerivAt a a' t)
    (hb : HasDerivAt b b' t) : HasDerivAt (fun s => BForm.bil (K (W s)) (a s) (b s))
      (BForm.bil (fderiv ℝ K (W t) W') (a t) (b t) + BForm.bil (K (W t)) a' (b t) +
        BForm.bil (K (W t)) (a t) b') t :=
  hasDerivAt_trilinear BForm.bil
    (((hK.differentiable (by simp)) (W t)).hasFDerivAt.comp_hasDerivAt t hW) ha hb

/-- The weak equation of a critical curve gives a momentum that is a primitive of the force. -/
theorem exists_momentum_of_weak {K : V → BForm V} (hK : ContDiff ℝ ∞ K) {c : ℝ} (hc : 0 < c)
    (hpos : ∀ z a, c * ‖a‖ ^ 2 ≤ BForm.bil (K z) a a) {w v : ℝ → V}
    (hv : MemLp v 2 (volume.restrict (Ioc (0 : ℝ) 1))) (hwc : ContinuousOn w (Icc 0 1))
    (hcrit : ∀ ζ : ℝ → V, MemLp ζ 2 (volume.restrict (Ioc (0 : ℝ) 1)) →
      ∫ t in (0 : ℝ)..1, ζ t = 0 →
      ∫ t in (0 : ℝ)..1, (BForm.bil (fderiv ℝ K (w t) (∫ s in (0 : ℝ)..t, ζ s)) (v t) (v t) +
        2 * BForm.bil (K (w t)) (v t) (ζ t)) = 0) :
    ∃ P : ℝ → V, ContinuousOn P (Icc 0 1) ∧
      (∀ t, P t = P 0 + ∫ s in (0 : ℝ)..t, forceVec K (w s) (v s)) ∧
      ∀ᵐ t, t ∈ Ioc (0 : ℝ) 1 → v t = velocityMap K (w t) (P t) := by
  have hwm : AEStronglyMeasurable w (volume.restrict (Ioc (0 : ℝ) 1)) :=
    (hwc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hcpt : IsCompact (w '' Icc 0 1) := isCompact_Icc.image_of_continuousOn hwc
  have hae : ∀ {p : ℝ → Prop}, (∀ t ∈ Icc (0 : ℝ) 1, p t) →
      ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) 1)), p t := fun h =>
    (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun t ht => h t (Ioc_subset_Icc_self ht))
  have hp : MemLp (fun t => momentumMap K (w t) (v t)) 2 (volume.restrict (Ioc (0 : ℝ) 1)) := by
    have h0 : Continuous (momentumMap K) := (contDiff_momentumMap hK).continuous
    obtain ⟨C, hC⟩ := hcpt.exists_bound_of_continuousOn h0.continuousOn
    have h1 : Continuous fun x : V × V => momentumMap K x.1 x.2 :=
      (h0.comp continuous_fst).clm_apply continuous_snd
    have h2 : AEStronglyMeasurable (fun t => momentumMap K (w t) (v t))
        (volume.restrict (Ioc (0 : ℝ) 1)) :=
      h1.comp_aestronglyMeasurable (f := fun t => (w t, v t)) (hwm.prodMk hv.aestronglyMeasurable)
    refine hv.of_le_mul (c := C) h2 (hae fun t ht => ?_)
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hC _ (mem_image_of_mem w ht)) (norm_nonneg _))
  let q : ℝ → V := fun t => forceVec K (w t) (v t)
  have hq : IntervalIntegrable q volume 0 1 := by
    obtain ⟨C, hC⟩ := exists_forceVec_bound hK hcpt
    have h2 : AEStronglyMeasurable q (volume.restrict (Ioc (0 : ℝ) 1)) :=
      (contDiff_forceVec hK).continuous.comp_aestronglyMeasurable (f := fun t => (w t, v t))
        (hwm.prodMk hv.aestronglyMeasurable)
    refine intervalIntegrable_unit (((hv.integrable_norm_pow (by norm_num)).const_mul C).mono' h2
      (hae fun t ht => ?_))
    exact hC _ (mem_image_of_mem w ht) _
  obtain ⟨c₀, h₀⟩ := exists_eq_const_add_primitive hp hq fun ζ hζ hζ0 => by
    have h1 := hcrit ζ hζ hζ0
    have h2 : ∀ t, ⟪momentumMap K (w t) (v t), ζ t⟫_ℝ + ⟪q t, ∫ s in (0 : ℝ)..t, ζ s⟫_ℝ =
        1 / 2 * (BForm.bil (fderiv ℝ K (w t) (∫ s in (0 : ℝ)..t, ζ s)) (v t) (v t) +
          2 * BForm.bil (K (w t)) (v t) (ζ t)) := fun t => by
      rw [inner_momentumMap, inner_forceVec]
      ring
    simp only [h2]
    rw [intervalIntegral.integral_const_mul, h1, mul_zero]
  have h1 := intervalIntegral.continuousOn_primitive_interval' hq left_mem_uIcc
  rw [uIcc_of_le zero_le_one] at h1
  refine ⟨fun t => c₀ + ∫ s in (0 : ℝ)..t, q s, continuousOn_const.add h1, fun t => ?_, ?_⟩
  · beta_reduce
    rw [intervalIntegral.integral_same, add_zero]
  · refine (ae_restrict_iff' measurableSet_Ioc).1 ?_
    filter_upwards [h₀] with t ht
    rw [← ht, (velocityMap_momentumMap hc hpos (w t) (v t)).1]

/-- A smooth family of linear maps is smooth as a function of the parameter and the vector. -/
theorem contDiff_apply_pair {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F →L[ℝ] G} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ fun x : E × F => f x.1 x.2 :=
  (hf.comp contDiff_fst).clm_apply contDiff_snd

/-- The composition of two smooth functions of two variables in the second variable. -/
theorem contDiff_comp_pair {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F → G} {h : E → F → F} (hf : ContDiff ℝ ∞ fun x : E × F => f x.1 x.2)
    (hh : ContDiff ℝ ∞ fun x : E × F => h x.1 x.2) :
    ContDiff ℝ ∞ fun x : E × F => f x.1 (h x.1 x.2) :=
  hf.comp (contDiff_fst.prodMk hh)

/-- The vector field of the differential equation for the position and the momentum. -/
noncomputable def hamiltonField (K : V → BForm V) (x : V × V) : V × V :=
  (velocityMap K x.1 x.2, forceVec K x.1 (velocityMap K x.1 x.2))

/-- The vector field for the position and the momentum is smooth, for a smooth and uniformly
positive field. -/
theorem contDiff_hamiltonField {K : V → BForm V} (hK : ContDiff ℝ ∞ K) {c : ℝ} (hc : 0 < c)
    (hpos : ∀ z a, c * ‖a‖ ^ 2 ≤ BForm.bil (K z) a a) : ContDiff ℝ ∞ (hamiltonField K) := by
  have h1 : ContDiff ℝ ∞ fun x : V × V => velocityMap K x.1 x.2 :=
    contDiff_apply_pair (contDiff_velocityMap hK hc hpos)
  exact h1.prodMk (contDiff_comp_pair (f := forceVec K) (h := fun a b => velocityMap K a b)
    (contDiff_forceVec hK) h1)

/-- The position and the momentum of a critical curve are the restriction of a smooth solution of
the differential equation. -/
theorem exists_smooth_hamilton_curve {K : V → BForm V} (hF : ContDiff ℝ ∞ (hamiltonField K))
    {w v P : ℝ → V} (hwc : ContinuousOn w (Icc 0 1)) (hP : ContinuousOn P (Icc 0 1))
    (hw : ∀ t ∈ Icc (0 : ℝ) 1, w t = w 0 + ∫ s in (0 : ℝ)..t, v s)
    (hPi : ∀ t, P t = P 0 + ∫ s in (0 : ℝ)..t, forceVec K (w s) (v s))
    (hvP : ∀ᵐ t, t ∈ Ioc (0 : ℝ) 1 → v t = velocityMap K (w t) (P t)) :
    ∃ X : ℝ → V × V, ContDiff ℝ ∞ X ∧ (∀ t ∈ Icc (0 : ℝ) 1, X t = (w t, P t)) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ᶠ s in 𝓝 t, HasDerivAt X (hamiltonField K (X s)) s := by
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  have hx : ContinuousOn (fun t => (w t, P t)) (Icc 0 1) := hwc.prodMk hP
  refine exists_smooth_ode_extension hF hx fun t ht => ?_
  have hsub : ∀ s ∈ uIoc 0 t, s ∈ Ioc (0 : ℝ) 1 := fun s hs => by
    rw [uIoc_of_le ht.1] at hs
    exact ⟨hs.1, hs.2.trans ht.2⟩
  have hi : IntervalIntegrable (fun s => hamiltonField K (w s, P s)) volume 0 t := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le ht.1]
    exact hF.continuous.comp_continuousOn (hx.mono (Icc_subset_Icc_right ht.2))
  refine Prod.ext ?_ ?_
  · have h1 : (∫ s in (0 : ℝ)..t, hamiltonField K (w s, P s)).1 =
        ∫ s in (0 : ℝ)..t, (hamiltonField K (w s, P s)).1 :=
      ((ContinuousLinearMap.fst ℝ V V).intervalIntegral_comp_comm hi).symm
    rw [Prod.fst_add, h1, hw t ht]
    refine congrArg (w 0 + ·) (intervalIntegral.integral_congr_ae ?_)
    filter_upwards [hvP] with s hs hst
    exact hs (hsub s hst)
  · have h1 : (∫ s in (0 : ℝ)..t, hamiltonField K (w s, P s)).2 =
        ∫ s in (0 : ℝ)..t, (hamiltonField K (w s, P s)).2 :=
      ((ContinuousLinearMap.snd ℝ V V).intervalIntegral_comp_comm hi).symm
    rw [Prod.snd_add, h1, hPi t]
    refine congrArg (P 0 + ·) (intervalIntegral.integral_congr_ae ?_)
    filter_upwards [hvP] with s hs hst
    change forceVec K (w s) (v s) = forceVec K (w s) (velocityMap K (w s) (P s))
    rw [← hs (hsub s hst)]

/-- The energy density of a solution of the differential equation is constant. -/
theorem energy_const_of_hamilton {K : V → BForm V} (hK : ContDiff ℝ ∞ K)
    (hsymm : ∀ z a b, BForm.bil (K z) a b = BForm.bil (K z) b a) {c : ℝ} (hc : 0 < c)
    (hpos : ∀ z a, c * ‖a‖ ^ 2 ≤ BForm.bil (K z) a a) {X : ℝ → V × V} (hX : ContDiff ℝ ∞ X)
    (hXF : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᶠ s in 𝓝 t, HasDerivAt X (hamiltonField K (X s)) s)
    {W : ℝ → V} (hWX : W = fun t => (X t).1) :
    (∀ t ∈ Icc (0 : ℝ) 1, deriv W t = velocityMap K (W t) (X t).2) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, BForm.bil (K (W t)) (deriv W t) (deriv W t) =
        BForm.bil (K (W 0)) (deriv W 0) (deriv W 0) := by
  have hW : ContDiff ℝ ∞ W := by
    rw [hWX]
    exact contDiff_fst.comp hX
  have hW1 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᶠ s in 𝓝 t, deriv W s = velocityMap K (W s) (X s).2 := by
    intro t ht
    filter_upwards [hXF t ht] with s hs
    have h1 : HasDerivAt (fun s => (X s).1) (hamiltonField K (X s)).1 s :=
      (ContinuousLinearMap.fst ℝ V V).hasFDerivAt.comp_hasDerivAt s hs
    rw [hWX, h1.deriv]
    rfl
  refine ⟨fun t ht => (hW1 t ht).self_of_nhds, ?_⟩
  have hd : Differentiable ℝ (deriv W) :=
    ((contDiff_infty_iff_deriv.1 hW).2).differentiable (by simp)
  have hH : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s => BForm.bil (K (W s)) (deriv W s) (deriv W s)) 0 t := by
    intro t ht
    have hWt : HasDerivAt W (deriv W t) t := (hW.differentiable (by simp) t).hasDerivAt
    have h1 := hasDerivAt_bil_curve hK hWt (hd t).hasDerivAt (hd t).hasDerivAt
    have h2 := hasDerivAt_bil_curve hK hWt (hd t).hasDerivAt (hasDerivAt_const t (deriv W t))
    have h3 : HasDerivAt (fun s => (X s).2) (forceVec K (W t) (deriv W t)) t := by
      have h4 : HasDerivAt (fun s => (X s).2) (hamiltonField K (X t)).2 t :=
        (ContinuousLinearMap.snd ℝ V V).hasFDerivAt.comp_hasDerivAt t (hXF t ht).self_of_nhds
      rw [(hW1 t ht).self_of_nhds]
      rw [hWX]
      exact h4
    have h4 : HasDerivAt (fun s => ⟪(X s).2, deriv W t⟫_ℝ)
        ⟪forceVec K (W t) (deriv W t), deriv W t⟫_ℝ t := by
      simpa using h3.inner ℝ (hasDerivAt_const t (deriv W t))
    have h5 : (fun s => BForm.bil (K (W s)) (deriv W s) (deriv W t)) =ᶠ[𝓝 t]
        fun s => ⟪(X s).2, deriv W t⟫_ℝ := by
      filter_upwards [hW1 t ht] with s hs
      rw [← inner_momentumMap, hs, (velocityMap_momentumMap hc hpos (W s) (X s).2).2]
    have h6 := h2.unique (h4.congr_of_eventuallyEq h5)
    rw [inner_forceVec, map_zero, add_zero] at h6
    have h7 := hsymm (W t) (deriv W t) (deriv (deriv W) t)
    convert h1 using 1
    rw [h7]
    linarith
  exact constant_of_has_deriv_right_zero (fun t ht => (hH t ht).continuousAt.continuousWithinAt)
    fun t ht => (hH t (Ico_subset_Icc_self ht)).hasDerivWithinAt

/-- **Regularity.** Let `K` be a smooth field of symmetric and uniformly positive forms. A curve
with a square integrable velocity that is critical for the energy under all variations with fixed
end points is smooth, and its energy density is constant. -/
theorem exists_smooth_extremal {K : V → BForm V} (hK : ContDiff ℝ ∞ K)
    (hsymm : ∀ z a b, BForm.bil (K z) a b = BForm.bil (K z) b a) {c : ℝ} (hc : 0 < c)
    (hpos : ∀ z a, c * ‖a‖ ^ 2 ≤ BForm.bil (K z) a a) {w v : ℝ → V}
    (hv : MemLp v 2 (volume.restrict (Ioc (0 : ℝ) 1)))
    (hw : ∀ t ∈ Icc (0 : ℝ) 1, w t = w 0 + ∫ s in (0 : ℝ)..t, v s)
    (hcrit : ∀ ζ : ℝ → V, MemLp ζ 2 (volume.restrict (Ioc (0 : ℝ) 1)) →
      ∫ t in (0 : ℝ)..1, ζ t = 0 →
      ∫ t in (0 : ℝ)..1, (BForm.bil (fderiv ℝ K (w t) (∫ s in (0 : ℝ)..t, ζ s)) (v t) (v t) +
        2 * BForm.bil (K (w t)) (v t) (ζ t)) = 0) :
    ∃ W : ℝ → V, ContDiff ℝ ∞ W ∧ (∀ t ∈ Icc (0 : ℝ) 1, W t = w t) ∧
      (∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) 1)), v t = deriv W t) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, BForm.bil (K (W t)) (deriv W t) (deriv W t) =
        BForm.bil (K (W 0)) (deriv W 0) (deriv W 0) := by
  have hwc : ContinuousOn w (Icc 0 1) := by
    have h1 := intervalIntegral.continuousOn_primitive_interval'
      (intervalIntegrable_unit (hv.integrable (by norm_num))) left_mem_uIcc
    rw [uIcc_of_le zero_le_one] at h1
    exact (continuousOn_const.add h1).congr hw
  obtain ⟨P, hP, hPi, hvP⟩ := exists_momentum_of_weak hK hc hpos hv hwc hcrit
  obtain ⟨X, hX, hXx, hXF⟩ := exists_smooth_hamilton_curve
    (contDiff_hamiltonField hK hc hpos) hwc hP hw hPi hvP
  obtain ⟨h1, h2⟩ := energy_const_of_hamilton hK hsymm hc hpos hX hXF rfl
  have hXw : ∀ t ∈ Icc (0 : ℝ) 1, (X t).1 = w t := fun t ht => congrArg Prod.fst (hXx t ht)
  refine ⟨fun t => (X t).1, contDiff_fst.comp hX, hXw, ?_, h2⟩
  refine (ae_restrict_iff' measurableSet_Ioc).2 ?_
  filter_upwards [hvP] with t ht ht'
  have ht₁ := Ioc_subset_Icc_self ht'
  have h3 : (X t).2 = P t := congrArg Prod.snd (hXx t ht₁)
  rw [ht ht', h1 t ht₁, hXw t ht₁, h3]

end DistinctAreas
