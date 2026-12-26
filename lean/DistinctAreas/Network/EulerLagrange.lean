/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Network.NetCurve
public import DistinctAreas.Network.Regularity

/-!
# Critical nets consist of smooth curves

At a critical point of the energy of nets every edge satisfies the Euler-Lagrange equation in the
weak form, so it is smooth, and its speed is the exponential of the number of the edge.
-/

@[expose] public section

open scoped Topology BoundedContinuousFunction ENNReal ContDiff InnerProductSpace
open MeasureTheory Set Filter

namespace DistinctAreas

/-! ### Integrals over the edges -/

/-- An integral over the unit interval as a type is an interval integral. -/
theorem integral_unitInterval_projIcc {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (h : unitInterval → W) :
    ∫ τ, h τ = ∫ t in (0 : ℝ)..1, h (projIcc 0 1 zero_le_one t) := by
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  have h1 := unitInterval.measurePreserving_coe.integral_comp
    (MeasurableEmbedding.subtype_coe measurableSet_Icc)
    fun t : ℝ => h (projIcc 0 1 zero_le_one t)
  simp only [projIcc_val] at h1
  exact h1

/-- An integral over the first part of the unit interval as an interval integral. -/
theorem setIntegral_Iic_projIcc {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (h : unitInterval → W) (τ : unitInterval) :
    ∫ σ in Iic τ, h σ = ∫ t in (0 : ℝ)..τ, h (projIcc 0 1 zero_le_one t) := by
  rw [intervalIntegral.integral_of_le τ.2.1, ← integral_Icc_eq_integral_Ioc]
  have h1 := unitInterval.measurePreserving_coe.setIntegral_preimage_emb
    (MeasurableEmbedding.subtype_coe measurableSet_Icc)
    (fun t : ℝ => h (projIcc 0 1 zero_le_one t)) (Icc 0 (τ : ℝ))
  simp only [projIcc_val] at h1
  have h2 : (Subtype.val : unitInterval → ℝ) ⁻¹' Icc 0 (τ : ℝ) = Iic τ := by
    ext σ
    exact ⟨fun hσ => hσ.2, fun hσ => ⟨σ.2.1, hσ⟩⟩
  have h3 : (volume.restrict (Icc (0 : ℝ) 1)).restrict (Icc 0 (τ : ℝ)) =
      volume.restrict (Icc 0 (τ : ℝ)) := by
    rw [Measure.restrict_restrict measurableSet_Icc, inter_eq_left.2 (Icc_subset_Icc_right τ.2.2)]
  rw [h2] at h1
  refine h1.trans ?_
  change ∫ t in Icc 0 (τ : ℝ), h (projIcc 0 1 zero_le_one t) ∂(volume.restrict (Icc (0 : ℝ) 1)) = _
  rw [h3]

/-- A property holds almost everywhere on the edges if and only if it holds almost everywhere on
every edge. -/
theorem ae_edges_iff {r : ℕ} {p : Edges r → Prop} :
    (∀ᵐ z ∂(edgeMeasure r), p z) ↔ ∀ e, ∀ᵐ τ : unitInterval, p (e, τ) := by
  constructor
  · intro h
    exact Measure.ae_count_iff.1 (Measure.ae_ae_of_ae_prod h)
  · intro h
    have h1 : {z | ¬ p z} ⊆ ⋃ e : Fin r, ({e} : Set (Fin r)) ×ˢ {τ : unitInterval | ¬ p (e, τ)} :=
      fun z hz => mem_iUnion.2 ⟨z.1, rfl, hz⟩
    refine measure_mono_null h1 (measure_iUnion_null fun e => ?_)
    have h2 : volume {τ : unitInterval | ¬ p (e, τ)} = 0 := h e
    unfold edgeMeasure
    rw [Measure.prod_prod, h2, mul_zero]

/-- A property holds almost everywhere on the unit interval as a type if it holds almost everywhere
on the unit interval as a set. -/
theorem ae_unitInterval_of_ae {p : ℝ → Prop}
    (h : ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) 1)), p t) : ∀ᵐ τ : unitInterval, p τ := by
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc] at h
  exact unitInterval.measurePreserving_coe.quasiMeasurePreserving.ae h

/-- A square integrable function on the unit interval as a set gives one on the unit interval as a
type. -/
theorem memLp_unitInterval {W : Type*} [NormedAddCommGroup W] {ζ : ℝ → W}
    (h : MemLp ζ 2 (volume.restrict (Ioc (0 : ℝ) 1))) : MemLp (fun τ : unitInterval => ζ τ) 2 := by
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc] at h
  exact h.comp_measurePreserving unitInterval.measurePreserving_coe

/-- A square integrable function on the unit interval as a type gives one on the unit interval as a
set. -/
theorem memLp_of_unitInterval {W : Type*} [NormedAddCommGroup W] {h : unitInterval → W}
    (hh : MemLp h 2) : MemLp (fun t => h (projIcc 0 1 zero_le_one t)) 2
      (volume.restrict (Ioc (0 : ℝ) 1)) := by
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc]
  have h1 : MeasurableEmbedding (Subtype.val : unitInterval → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Icc
  have h2 : Measure.map (Subtype.val : unitInterval → ℝ) volume =
      volume.restrict (Icc (0 : ℝ) 1) := unitInterval.measurePreserving_coe.map_eq
  rw [← h2, h1.memLp_map_measure_iff]
  refine hh.congr_norm ?_ ?_
  · refine hh.aestronglyMeasurable.congr (ae_of_all _ fun τ => ?_)
    simp only [Function.comp_apply, projIcc_val]
  · exact ae_of_all _ fun τ => by simp only [Function.comp_apply, projIcc_val]

variable {T : NetType} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- The value of a continuous field of forms on two velocities is integrable. -/
theorem integrable_bil_edges {r : ℕ} (M : Edges r →ᵇ BForm V) (v v' : Velocity (edgeMeasure r) V) :
    Integrable (fun z => BForm.bil (M z) (v.fn z) (v'.fn z)) (edgeMeasure r) := by
  have h1 : MemLp v.fn 2 (edgeMeasure r) := Lp.memLp (id v : Lp V 2 (edgeMeasure r))
  have h2 : MemLp v'.fn 2 (edgeMeasure r) := Lp.memLp (id v' : Lp V 2 (edgeMeasure r))
  have h3 : AEStronglyMeasurable (fun z => M z) (edgeMeasure r) := M.continuous.aestronglyMeasurable
  have h4 : AEStronglyMeasurable (fun z => BForm.bil (M z) (v.fn z)) (edgeMeasure r) :=
    (BForm.bil (V := V)).aestronglyMeasurable_comp₂ h3 h1.aestronglyMeasurable
  refine ((h1.norm.integrable_mul h2.norm).const_mul ‖M‖).mono'
    ((ContinuousLinearMap.id ℝ (V →L[ℝ] ℝ)).aestronglyMeasurable_comp₂ h4
      h2.aestronglyMeasurable)
    (ae_of_all _ fun z => ?_)
  refine ((BForm.bil (M z)).le_opNorm₂ _ _).trans ?_
  rw [BForm.norm_bil, mul_assoc]
  exact mul_le_mul_of_nonneg_right (M.norm_coe_le_norm z) (by positivity)

/-- A quadratic form on velocities whose density vanishes on all edges but one is an integral over
this edge. -/
theorem quadForm_eq_edge {r : ℕ} (M : Edges r →ᵇ BForm V) (v v' : Velocity (edgeMeasure r) V)
    (e : Fin r) (h : ∀ e', e' ≠ e → ∀ᵐ τ : unitInterval,
      BForm.bil (M (e', τ)) (v.fn (e', τ)) (v'.fn (e', τ)) = 0) :
    quadForm (edgeMeasure r) M v v' =
      ∫ τ : unitInterval, BForm.bil (M (e, τ)) (v.fn (e, τ)) (v'.fn (e, τ)) := by
  rw [quadForm_apply, integral_edges (integrable_bil_edges M v v')]
  exact Finset.sum_eq_single e (fun e' _ he' => integral_eq_zero_of_ae (h e' he'))
    fun he => absurd (Finset.mem_univ e) he

/-- The density of a quadratic form on velocities is integrable on every edge. -/
theorem integrable_bil_edge {r : ℕ} (M : Edges r →ᵇ BForm V) (v v' : Velocity (edgeMeasure r) V)
    (e : Fin r) : Integrable fun τ : unitInterval =>
      BForm.bil (M (e, τ)) (v.fn (e, τ)) (v'.fn (e, τ)) :=
  Measure.ae_count_iff.1 (integrable_bil_edges M v v').prod_right_ae e

/-! ### The gradient of the energy -/

/-- The part of the energy of a net that depends on the numbers of the edges only is a sum. -/
theorem netLength_eq_sum (u : NetSpace T V) : netLength u = ∑ e, Real.exp (u.len e) / 2 := by
  unfold netLength
  rw [integral_edges_of_continuous (h := fun e (_ : ℝ) => Real.exp (u.len e) / 2)
    fun e => continuous_const]
  simp

/-- The numbers of the edges and the curves of a net on a line in the space of nets. -/
theorem len_pos_add_smul (u h : NetSpace T V) (s : ℝ) :
    (∀ e, (u + s • h).len e = u.len e + s * h.len e) ∧
      ∀ z, (u + s • h).pos z = u.pos z + s • h.pos z := by
  refine ⟨fun e => ?_, fun z => ?_⟩
  · simp only [NetSpace.len, map_add, map_smul, smul_eq_mul]
  · simp only [NetSpace.pos, map_add, map_smul]
    rfl

/-- **The gradient of the energy** of a net `u` for a smooth field `K`, in the direction of a net
`h`: the terms from the change of the position, the number and the velocity of the edges, in terms
of two fields `D` and `C` of forms on the edges. -/
theorem exists_netGrad_eq {K : V → BForm V} (hK : ContDiff ℝ ∞ K) (u h : NetSpace T V) :
    ∃ D C : Edges T.r →ᵇ BForm V,
      (∀ z, D z = (Real.exp (-u.len z.1) / 2) • fderiv ℝ K (u.pos z) (h.pos z) +
        (-h.len z.1 * Real.exp (-u.len z.1) / 2) • K (u.pos z)) ∧
      (∀ z, C z = (Real.exp (-u.len z.1) / 2) • K (u.pos z)) ∧
      netGrad K u h = quadForm (edgeMeasure T.r) D (NetSpace.vel u) (NetSpace.vel u) +
        quadForm (edgeMeasure T.r) C (NetSpace.vel h) (NetSpace.vel u) +
        quadForm (edgeMeasure T.r) C (NetSpace.vel u) (NetSpace.vel h) +
        ∑ e, Real.exp (u.len e) / 2 * h.len e := by
  have hΓ : ContDiff ℝ ∞ fun p : ℝ × V => K p.2 := hK.comp contDiff_snd
  let f : ℝ → (Edges T.r →ᵇ BForm V) := fun s =>
    formField T hΓ (0, NetSpace.base u + s • NetSpace.base h)
  have hf : DifferentiableAt ℝ f 0 := by
    have h1 : DifferentiableAt ℝ
        (fun s : ℝ => ((0 : ℝ), NetSpace.base u + s • NetSpace.base h)) 0 := by fun_prop
    exact ((contDiff_formField (T := T) hΓ).differentiable (by simp) _).comp (0 : ℝ) h1
  have hfz : ∀ s z, f s z = (Real.exp (-(u.len z.1 + s * h.len z.1)) / 2) •
      K (u.pos z + s • h.pos z) := by
    intro s z
    change (Real.exp (-((NetSpace.base u z).2 + s • (NetSpace.base h z).2)) / 2) •
      K ((NetSpace.base u z).1 + s • (NetSpace.base h z).1) = _
    rw [NetSpace.base_apply, NetSpace.base_apply, smul_eq_mul]
  refine ⟨deriv f 0, f 0, fun z => ?_, fun z => ?_, ?_⟩
  · have h0 := ((BoundedContinuousFunction.evalCLM ℝ z).hasFDerivAt.comp (0 : ℝ)
      hf.hasFDerivAt).hasDerivAt
    have h1 : HasDerivAt (fun s => f s z) (deriv f 0 z) 0 := h0
    have h2 : HasDerivAt (fun s : ℝ => u.len z.1 + s * h.len z.1) (h.len z.1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (h.len z.1)).const_add (u.len z.1)
    have h3 : HasDerivAt (fun s : ℝ => u.pos z + s • h.pos z) (h.pos z) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (h.pos z)).const_add (u.pos z)
    have h4 : HasFDerivAt K (fderiv ℝ K (u.pos z)) (u.pos z + (0 : ℝ) • h.pos z) := by
      rw [zero_smul, add_zero]
      exact (hK.differentiable (by simp) _).hasFDerivAt
    have h5 := (h2.fun_neg.exp.div_const 2).smul (h4.comp_hasDerivAt (0 : ℝ) h3)
    have h6 := h1.unique (h5.congr_of_eventuallyEq (Eventually.of_forall fun s => hfz s z))
    rw [h6]
    simp only [Function.comp_apply, zero_mul, add_zero, zero_smul]
    congr 2
    ring
  · rw [hfz]
    simp only [zero_mul, add_zero, zero_smul]
  · refine netGrad_eq_of_hasDerivAt (θ := fun s => s) hK u h rfl (hasDerivAt_id 0) ?_
    have hvel : HasDerivAt (fun s : ℝ => NetSpace.vel u + s • NetSpace.vel h)
        (NetSpace.vel h) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (NetSpace.vel h)).const_add (NetSpace.vel u)
    have h2 := hasDerivAt_trilinear (quadForm (V := V) (edgeMeasure T.r)) hf.hasDerivAt hvel hvel
    simp only [zero_smul, add_zero] at h2
    have h3 : HasDerivAt (fun s : ℝ => ∑ e, Real.exp (u.len e + s * h.len e) / 2)
        (∑ e, Real.exp (u.len e) / 2 * h.len e) 0 := by
      refine HasDerivAt.fun_sum fun e _ => ?_
      have h4 : HasDerivAt (fun s : ℝ => u.len e + s * h.len e) (h.len e) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (h.len e)).const_add (u.len e)
      have h5 := h4.exp.div_const 2
      simp only [zero_mul, add_zero] at h5
      convert h5 using 1
      ring
    refine (h2.add h3).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    change netEnergy K (u + s • h) = quadForm (edgeMeasure T.r) (f s)
      (NetSpace.vel u + s • NetSpace.vel h) (NetSpace.vel u + s • NetSpace.vel h) + _
    have h6 : quadForm (edgeMeasure T.r) (formField T hΓ (0, NetSpace.base (u + s • h)))
        (NetSpace.vel (u + s • h)) (NetSpace.vel (u + s • h)) = netForm K (u + s • h) :=
      quadForm_formField hΓ ((0 : ℝ), u + s • h)
    have h7 : NetSpace.base (u + s • h) = NetSpace.base u + s • NetSpace.base h := by
      rw [map_add, map_smul]
    have h8 : NetSpace.vel (u + s • h) = NetSpace.vel u + s • NetSpace.vel h := by
      rw [map_add, map_smul]
    rw [h7, h8] at h6
    rw [netEnergy, netLength_eq_sum]
    simp only [(len_pos_add_smul u h s).1]
    exact congrArg (· + _) h6.symm

/-- At a critical net the integral of the energy density of an edge is the square of the
exponential of its number. -/
theorem integral_edge_eq_of_netGrad_eq_zero {K : V → BForm V} (hK : ContDiff ℝ ∞ K)
    {u : NetSpace T V} (hu : netGrad K u = 0) (e : Fin T.r) :
    ∫ τ : unitInterval, BForm.bil (K (u.pos (e, τ))) ((NetSpace.vel u).fn (e, τ))
      ((NetSpace.vel u).fn (e, τ)) = Real.exp (u.len e) ^ 2 := by
  classical
  obtain ⟨h, hh⟩ := NetSpace.exists_isCurve (T := T) (V := V) (fun _ _ => 0)
    (fun _ => contDiff_const) (fun _ => 0) (fun _ => rfl) (fun _ => rfl) (Pi.single e 1)
  obtain ⟨D, C, hD, hC, hsum⟩ := exists_netGrad_eq hK u h
  have hD' : ∀ e' τ, D (e', τ) = (-(Pi.single e 1 : Fin T.r → ℝ) e' * Real.exp (-u.len e') / 2) •
      K (u.pos (e', τ)) := fun e' τ => by
    rw [hD, hh.pos, map_zero, smul_zero, zero_add, hh.len]
  have hv : ∀ᵐ z ∂(edgeMeasure T.r), (NetSpace.vel h).fn z = 0 := by
    filter_upwards [hh.vel] with z hz
    rw [hz, deriv_const]
  have h1 : quadForm (edgeMeasure T.r) C (NetSpace.vel h) (NetSpace.vel u) = 0 := by
    rw [quadForm_apply]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hv] with z hz
    rw [hz, map_zero]
    rfl
  have h2 : quadForm (edgeMeasure T.r) C (NetSpace.vel u) (NetSpace.vel h) = 0 := by
    rw [quadForm_apply]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hv] with z hz
    rw [hz, map_zero]
    rfl
  have h3 := quadForm_eq_edge D (NetSpace.vel u) (NetSpace.vel u) e fun e' he' =>
    ae_of_all _ fun τ => by
      rw [hD', Pi.single_eq_of_ne he', neg_zero, zero_mul, zero_div, zero_smul, map_zero]
      rfl
  have h4 : ∑ e', Real.exp (u.len e') / 2 * h.len e' = Real.exp (u.len e) / 2 := by
    rw [Finset.sum_eq_single e (fun e' _ he' => by rw [hh.len, Pi.single_eq_of_ne he', mul_zero])
      fun he => absurd (Finset.mem_univ e) he, hh.len, Pi.single_eq_same, mul_one]
  rw [hu, h1, h2, h3, h4] at hsum
  simp only [hD', Pi.single_eq_same, map_smul, smul_apply, smul_eq_mul,
    integral_const_mul, zero_apply, add_zero] at hsum
  have h5 : Real.exp (-u.len e) * Real.exp (u.len e) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  linear_combination (2 * Real.exp (u.len e)) * hsum -
    (∫ τ : unitInterval, BForm.bil (K (u.pos (e, τ))) ((NetSpace.vel u).fn (e, τ))
      ((NetSpace.vel u).fn (e, τ))) * h5

/-- A square integrable function with the integral zero gives a variation of a net on one edge. -/
theorem exists_edge_variation (T : NetType) (e : Fin T.r) {ζ : ℝ → V}
    (hζ : MemLp ζ 2 (volume.restrict (Ioc (0 : ℝ) 1))) (h0 : ∫ t in (0 : ℝ)..1, ζ t = 0) :
    ∃ h : NetSpace T V, (∀ e', h.len e' = 0) ∧
      (∀ τ : unitInterval, h.pos (e, τ) = ∫ s in (0 : ℝ)..τ, ζ s) ∧
      (∀ e', e' ≠ e → ∀ τ, h.pos (e', τ) = 0) ∧
      (∀ᵐ τ : unitInterval, (NetSpace.vel h).fn (e, τ) = ζ τ) ∧
      ∀ e', e' ≠ e → ∀ᵐ τ : unitInterval, (NetSpace.vel h).fn (e', τ) = 0 := by
  classical
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  let g : Edges T.r → V := {z | z.1 = e}.indicator fun z => ζ z.2
  have hg : MemLp g 2 (edgeMeasure T.r) := by
    have h1 : MemLp (fun z : Edges T.r => ζ z.2) 2 (edgeMeasure T.r) :=
      MemLp.comp_snd (memLp_unitInterval hζ) (Measure.count : Measure (Fin T.r))
    have h2 : MeasurableSet {z : Edges T.r | z.1 = e} :=
      measurable_fst (measurableSet_singleton e)
    exact h1.indicator h2.nullMeasurableSet
  let v : Velocity (edgeMeasure T.r) V := hg.toLp g
  have hv : ∀ᵐ z ∂(edgeMeasure T.r), v.fn z = g z := hg.coeFn_toLp
  have hve : ∀ᵐ τ : unitInterval, v.fn (e, τ) = ζ τ := by
    filter_upwards [ae_edges_iff.1 hv e] with τ hτ
    rw [hτ]
    exact indicator_of_mem (s := {z : Edges T.r | z.1 = e}) rfl _
  have hve' : ∀ e', e' ≠ e → ∀ᵐ τ : unitInterval, v.fn (e', τ) = 0 := by
    intro e' he'
    filter_upwards [ae_edges_iff.1 hv e'] with τ hτ
    rw [hτ]
    exact indicator_of_notMem (s := {z : Edges T.r | z.1 = e}) he' _
  have hproj : ∀ (τ : unitInterval), ∫ t in (0 : ℝ)..τ,
      ζ (projIcc (0 : ℝ) 1 zero_le_one t : unitInterval) = ∫ t in (0 : ℝ)..τ, ζ t := by
    intro τ
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le τ.2.1] at ht
    simp only [projIcc_of_mem zero_le_one (⟨ht.1, ht.2.trans τ.2.2⟩ : t ∈ Icc (0 : ℝ) 1)]
  have hint : ∀ τ : unitInterval, ∫ σ in Iic τ, v.fn (e, σ) = ∫ t in (0 : ℝ)..τ, ζ t := by
    intro τ
    rw [integral_congr_ae (ae_restrict_of_ae hve),
      setIntegral_Iic_projIcc (fun σ : unitInterval => ζ σ), hproj]
  have hint' : ∀ e', e' ≠ e → ∀ τ : unitInterval, ∫ σ in Iic τ, v.fn (e', σ) = 0 := by
    intro e' he' τ
    exact integral_eq_zero_of_ae (ae_restrict_of_ae (hve' e' he'))
  have hfull : Iic (1 : unitInterval) = univ := by
    ext τ
    simp [unitInterval.le_one']
  obtain ⟨h, hp, hvel⟩ := NetSpace.exists_of (T := T) (V := V) (NetPar.mk 0 0) v fun e' => by
    simp only [NetPar.vertex_mk, Pi.zero_apply, zero_add]
    rw [← setIntegral_univ, ← hfull]
    by_cases he' : e' = e
    · rw [he', hint 1]
      exact h0
    · exact hint' e' he' 1
  refine ⟨h, fun e' => ?_, fun τ => ?_, fun e' he' τ => ?_, ?_, ?_⟩
  · rw [NetSpace.len, hp, NetPar.logLen_mk, Pi.zero_apply]
  · rw [NetSpace.pos_eq, hp, hvel, NetPar.vertex_mk, Pi.zero_apply, zero_add, hint]
  · rw [NetSpace.pos_eq, hp, hvel, NetPar.vertex_mk, Pi.zero_apply, zero_add, hint' e' he']
  · rw [hvel]
    exact hve
  · rw [hvel]
    exact hve'

/-- **The Euler-Lagrange equation** of an edge of a critical net, in the weak form, for a smooth
field `K` of symmetric forms and all square integrable `ζ` with the integral zero. -/
theorem weak_equation_of_netGrad_eq_zero {K : V → BForm V} (hK : ContDiff ℝ ∞ K)
    (hsymm : ∀ z a b, BForm.bil (K z) a b = BForm.bil (K z) b a)
    {u : NetSpace T V} (hu : netGrad K u = 0) (e : Fin T.r) {ζ : ℝ → V}
    (hζ : MemLp ζ 2 (volume.restrict (Ioc (0 : ℝ) 1))) (h0 : ∫ t in (0 : ℝ)..1, ζ t = 0) :
    ∫ τ : unitInterval, (BForm.bil (fderiv ℝ K (u.pos (e, τ)) (∫ s in (0 : ℝ)..τ, ζ s))
      ((NetSpace.vel u).fn (e, τ)) ((NetSpace.vel u).fn (e, τ)) +
        2 * BForm.bil (K (u.pos (e, τ))) ((NetSpace.vel u).fn (e, τ)) (ζ τ)) = 0 := by
  obtain ⟨h, hlen, hpos, hpos', hvel, hvel'⟩ := exists_edge_variation T e hζ h0
  obtain ⟨D, C, hD, hC, hsum⟩ := exists_netGrad_eq hK u h
  have hD' : ∀ e' τ, D (e', τ) = (Real.exp (-u.len e') / 2) •
      fderiv ℝ K (u.pos (e', τ)) (h.pos (e', τ)) := fun e' τ => by
    rw [hD, hlen, neg_zero, zero_mul, zero_div, zero_smul, add_zero]
  have h1 := quadForm_eq_edge D (NetSpace.vel u) (NetSpace.vel u) e fun e' he' =>
    ae_of_all _ fun τ => by
      rw [hD', hpos' e' he', map_zero, smul_zero, map_zero]
      rfl
  have h2 := quadForm_eq_edge C (NetSpace.vel u) (NetSpace.vel h) e fun e' he' => by
    filter_upwards [hvel' e' he'] with τ hτ
    rw [hτ, map_zero]
  have h3 : quadForm (edgeMeasure T.r) C (NetSpace.vel h) (NetSpace.vel u) =
      quadForm (edgeMeasure T.r) C (NetSpace.vel u) (NetSpace.vel h) :=
    quadForm_symm _ (fun z a b => by
      rw [hC, map_smul, smul_apply, smul_apply,
        smul_apply, smul_apply, hsymm]) _ _
  have h4 : ∑ e', Real.exp (u.len e') / 2 * h.len e' = 0 :=
    Finset.sum_eq_zero fun e' _ => by rw [hlen, mul_zero]
  have hi1 := integrable_bil_edge D (NetSpace.vel u) (NetSpace.vel u) e
  have hi2 := integrable_bil_edge C (NetSpace.vel u) (NetSpace.vel h) e
  rw [hu, h3, h4, h1, h2, add_zero, add_assoc, ← two_mul, ← integral_const_mul,
    ← integral_add hi1 (hi2.const_mul 2)] at hsum
  have h5 : ∫ τ : unitInterval, (Real.exp (-u.len e) / 2) *
      (BForm.bil (fderiv ℝ K (u.pos (e, τ)) (∫ s in (0 : ℝ)..τ, ζ s))
        ((NetSpace.vel u).fn (e, τ)) ((NetSpace.vel u).fn (e, τ)) +
          2 * BForm.bil (K (u.pos (e, τ))) ((NetSpace.vel u).fn (e, τ)) (ζ τ)) = 0 := by
    refine Eq.trans (integral_congr_ae ?_) hsum.symm
    filter_upwards [hvel] with τ hτ
    simp only [hτ, hD', hC, hpos, map_smul, smul_apply, smul_eq_mul]
    ring
  rw [integral_const_mul] at h5
  exact (mul_eq_zero.1 h5).resolve_left (by positivity)

/-- **Critical nets consist of smooth curves,** and the speed of an edge is the exponential of its
number, for a smooth field `K` of symmetric and uniformly positive forms. -/
theorem NetSpace.exists_isCurve_of_netGrad_eq_zero {K : V → BForm V} (hK : ContDiff ℝ ∞ K)
    (hsymm : ∀ z a b, BForm.bil (K z) a b = BForm.bil (K z) b a) {c : ℝ} (hc : 0 < c)
    (hpos : ∀ z a, c * ‖a‖ ^ 2 ≤ BForm.bil (K z) a a) {u : NetSpace T V} (hu : netGrad K u = 0) :
    ∃ W : Fin T.r → ℝ → V, (∀ e, ContDiff ℝ ∞ (W e)) ∧
      u.IsCurve W (fun j => NetPar.vertex j (NetSpace.par u)) u.len ∧
      ∀ e, ∀ t ∈ Icc (0 : ℝ) 1, BForm.bil (K (W e t)) (deriv (W e) t) (deriv (W e) t) =
        Real.exp (u.len e) ^ 2 := by
  let pr : ℝ → unitInterval := projIcc 0 1 zero_le_one
  have hpr : ∀ t ∈ Icc (0 : ℝ) 1, ((pr t : unitInterval) : ℝ) = t := fun t ht => by
    simp only [pr, projIcc_of_mem _ ht]
  have hpr' : ∀ τ : unitInterval, pr τ = τ := fun τ => projIcc_val _ τ
  have key : ∀ e, ∃ W : ℝ → V, ContDiff ℝ ∞ W ∧ (∀ t ∈ Icc (0 : ℝ) 1, W t = u.pos (e, pr t)) ∧
      (∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) 1)), (NetSpace.vel u).fn (e, pr t) = deriv W t) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, BForm.bil (K (W t)) (deriv W t) (deriv W t) =
        BForm.bil (K (W 0)) (deriv W 0) (deriv W 0) := by
    intro e
    refine exists_smooth_extremal hK hsymm hc hpos (w := fun t => u.pos (e, pr t))
      (v := fun t => (NetSpace.vel u).fn (e, pr t))
      (memLp_of_unitInterval (integrable_fn_slice T.r V (NetSpace.vel u) e)) (fun t ht => ?_)
      fun ζ hζ h0 => ?_
    · have h1 : ∀ s ∈ Icc (0 : ℝ) 1, u.pos (e, pr s) = NetPar.vertex (T.src e) (NetSpace.par u) +
          ∫ s in (0 : ℝ)..s, (NetSpace.vel u).fn (e, pr s) := fun s hs => by
        rw [NetSpace.pos_eq, setIntegral_Iic_projIcc fun σ => (NetSpace.vel u).fn (e, σ), hpr s hs]
      rw [h1 t ht, h1 0 (by simp), intervalIntegral.integral_same, add_zero]
    · have h1 := weak_equation_of_netGrad_eq_zero hK hsymm hu e hζ h0
      rw [integral_unitInterval_projIcc] at h1
      refine Eq.trans (intervalIntegral.integral_congr fun t ht => ?_) h1
      rw [uIcc_of_le zero_le_one] at ht
      have h2 : ((projIcc 0 1 zero_le_one t : unitInterval) : ℝ) = t := hpr t ht
      rw [h2]
  choose W hW hWp hWv hWc using key
  have hWpos : ∀ e (τ : unitInterval), u.pos (e, τ) = W e τ := fun e τ => by
    rw [hWp e τ τ.2, hpr']
  have hWvel : ∀ e, ∀ᵐ τ : unitInterval, (NetSpace.vel u).fn (e, τ) = deriv (W e) τ := fun e => by
    filter_upwards [ae_unitInterval_of_ae (hWv e)] with τ hτ
    rw [← hτ, hpr']
  refine ⟨W, hW, ⟨fun j => rfl, fun e => rfl, hWpos, ae_edges_iff.2 hWvel⟩, fun e t ht => ?_⟩
  have h1 : ∫ τ : unitInterval, BForm.bil (K (u.pos (e, τ))) ((NetSpace.vel u).fn (e, τ))
      ((NetSpace.vel u).fn (e, τ)) = BForm.bil (K (W e 0)) (deriv (W e) 0) (deriv (W e) 0) := by
    have h2 : ∀ᵐ τ : unitInterval, BForm.bil (K (u.pos (e, τ))) ((NetSpace.vel u).fn (e, τ))
        ((NetSpace.vel u).fn (e, τ)) = BForm.bil (K (W e 0)) (deriv (W e) 0) (deriv (W e) 0) := by
      filter_upwards [hWvel e] with τ hτ
      rw [hτ, hWpos, hWc e τ τ.2]
    rw [integral_congr_ae h2]
    simp
  rw [hWc e t ht, ← h1]
  exact integral_edge_eq_of_netGrad_eq_zero hK hu e

end DistinctAreas
