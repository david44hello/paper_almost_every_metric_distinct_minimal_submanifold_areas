/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Network.Space

/-!
# Nets from smooth curves

Smooth curves whose end points fit together form a net, and these nets are dense: a bounded linear
functional that vanishes on them and on the changes of the lengths vanishes.
-/

@[expose] public section

open scoped Topology BoundedContinuousFunction ENNReal ContDiff
open MeasureTheory Set ContinuousLinearMap

namespace DistinctAreas

variable {T : NetType} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
/-- An integral over the type of points of the unit interval is an integral from `0` to `1`. -/
private theorem integral_unitInterval_vector (h : ℝ → V) :
    ∫ τ : unitInterval, h τ = ∫ t in (0 : ℝ)..1, h t := by
  change
    (∫ τ : Icc (0 : ℝ) 1, h τ
      ∂(volume.comap (Subtype.val : Icc (0 : ℝ) 1 → ℝ))) =
      ∫ t in (0 : ℝ)..1, h t
  rw [integral_subtype_comap measurableSet_Icc]
  rw [integral_Icc_eq_integral_Ioc]
  exact (intervalIntegral.integral_of_le zero_le_one).symm

omit [FiniteDimensional ℝ V] in
/-- An integral over the points of the unit interval up to `τ` is an integral from `0` to `τ`. -/
private theorem integral_unitInterval_Iic_vector (h : ℝ → V) (τ : unitInterval) :
    (∫ σ in Iic τ, h (σ : ℝ)) = ∫ t in (0 : ℝ)..(τ : ℝ), h t := by
  have hmap :
      Measure.map (Subtype.val : unitInterval → ℝ)
          (volume : Measure unitInterval) =
        volume.restrict (Icc (0 : ℝ) 1) := by
    change
      Measure.map (Subtype.val : Icc (0 : ℝ) 1 → ℝ)
          (Measure.comap (Subtype.val : Icc (0 : ℝ) 1 → ℝ) volume) =
        volume.restrict (Icc (0 : ℝ) 1)
    exact map_comap_subtype_coe
      (measurableSet_Icc : MeasurableSet (Icc (0 : ℝ) 1)) volume
  have hemb : MeasurableEmbedding (Subtype.val : unitInterval → ℝ) :=
    MeasurableEmbedding.subtype_coe
      (measurableSet_Icc : MeasurableSet (Icc (0 : ℝ) 1))
  have hpre :
      (Subtype.val : unitInterval → ℝ) ⁻¹' Icc (0 : ℝ) (τ : ℝ) = Iic τ := by
    ext σ
    change ((0 : ℝ) ≤ (σ : ℝ) ∧ (σ : ℝ) ≤ (τ : ℝ)) ↔ σ ≤ τ
    exact ⟨fun hσ => hσ.2, fun hσ => ⟨σ.property.1, hσ⟩⟩
  have hsub : Icc (0 : ℝ) (τ : ℝ) ⊆ Icc (0 : ℝ) 1 := by
    intro t ht
    exact ⟨ht.1, ht.2.trans τ.property.2⟩
  calc
    (∫ σ in Iic τ, h (σ : ℝ)) =
        ∫ t in Icc (0 : ℝ) (τ : ℝ), h t
          ∂(Measure.map (Subtype.val : unitInterval → ℝ) volume) := by
      rw [hemb.setIntegral_map, hpre]
    _ = ∫ t in Icc (0 : ℝ) (τ : ℝ), h t := by
      simp only [hmap, Measure.restrict_restrict measurableSet_Icc,
        inter_eq_left.mpr hsub]
    _ = ∫ t in (0 : ℝ)..(τ : ℝ), h t := by
      rw [integral_Icc_eq_integral_Ioc,
        intervalIntegral.integral_of_le τ.property.1]

/-- The net `u` consists of the curves `w e` with the vertices `y` and the numbers `a`. -/
structure NetSpace.IsCurve (u : NetSpace T V) (w : Fin T.r → ℝ → V) (y : Fin T.k → V)
    (a : Fin T.r → ℝ) : Prop where
  vertex : ∀ j, NetPar.vertex j (NetSpace.par u) = y j
  len : ∀ e, u.len e = a e
  pos : ∀ (e : Fin T.r) (τ : unitInterval), u.pos (e, τ) = w e τ
  vel : ∀ᵐ z ∂(edgeMeasure T.r), (NetSpace.vel u).fn z = deriv (w z.1) z.2

/-- Continuously differentiable curves with fitting end points form a net. -/
theorem NetSpace.exists_isCurve (w : Fin T.r → ℝ → V) (hw : ∀ e, ContDiff ℝ 1 (w e))
    (y : Fin T.k → V) (h0 : ∀ e, w e 0 = y (T.src e)) (h1 : ∀ e, w e 1 = y (T.tgt e))
    (a : Fin T.r → ℝ) : ∃ u : NetSpace T V, u.IsCurve w y a := by
  classical
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  let f : Edges T.r →ᵇ V :=
    BoundedContinuousFunction.mkOfCompact
      ⟨fun z => deriv (w z.1) (z.2 : ℝ), by
        apply continuous_prod_of_discrete_left.mpr
        intro e
        exact (hw e).continuous_deriv_one.comp continuous_subtype_val⟩
  let v : Velocity (edgeMeasure T.r) V :=
    BoundedContinuousFunction.toLp 2 (edgeMeasure T.r) ℝ f
  have hv :
      ∀ᵐ z ∂(edgeMeasure T.r), v.fn z = deriv (w z.1) (z.2 : ℝ) := by
    exact BoundedContinuousFunction.coeFn_toLp 2 (edgeMeasure T.r) ℝ f
  have hslice :
      ∀ e : Fin T.r,
        (fun σ : unitInterval => v.fn (e, σ)) =ᵐ[volume]
          (fun σ => deriv (w e) (σ : ℝ)) := by
    have hprod :
        ∀ᵐ z ∂((Measure.count : Measure (Fin T.r)).prod
          (volume : Measure unitInterval)),
          v.fn z = deriv (w z.1) (z.2 : ℝ) := hv
    exact Measure.ae_count_iff.mp (Measure.ae_ae_of_ae_prod hprod)
  have hFTC (e : Fin T.r) (b : ℝ) :
      (∫ t in (0 : ℝ)..b, deriv (w e) t) = w e b - w e 0 := by
    apply intervalIntegral.integral_deriv_eq_sub
    · intro t ht
      exact (hw e).differentiable_one t
    · exact (hw e).continuous_deriv_one.intervalIntegrable _ _
  have hedge (e : Fin T.r) :
      (∫ σ : unitInterval, v.fn (e, σ)) = w e 1 - w e 0 := by
    calc
      (∫ σ : unitInterval, v.fn (e, σ)) =
          ∫ σ : unitInterval, deriv (w e) (σ : ℝ) :=
        integral_congr_ae (hslice e)
      _ = ∫ t in (0 : ℝ)..1, deriv (w e) t :=
        integral_unitInterval_vector (fun t => deriv (w e) t)
      _ = w e 1 - w e 0 := hFTC e 1
  obtain ⟨u, hupar, huvel⟩ :=
    NetSpace.exists_of (T := T) (V := V) (NetPar.mk y a) v (by
      intro e
      simp only [NetPar.vertex_mk, hedge e, h0 e, h1 e]
      abel)
  refine ⟨u, { vertex := ?_, len := ?_, pos := ?_, vel := ?_ }⟩
  · intro j
    rw [hupar, NetPar.vertex_mk]
  · intro e
    change NetPar.logLen e (NetSpace.par u) = a e
    rw [hupar, NetPar.logLen_mk]
  · intro e τ
    have hs :
        (∫ σ in Iic τ, v.fn (e, σ)) =
          ∫ σ in Iic τ, deriv (w e) (σ : ℝ) :=
      integral_congr_ae (ae_restrict_of_ae (hslice e))
    rw [NetSpace.pos_eq, hupar, NetPar.vertex_mk, huvel, hs,
      integral_unitInterval_Iic_vector (fun t => deriv (w e) t) τ,
      hFTC e (τ : ℝ), h0 e]
    abel
  · simpa only [huvel] using hv

omit [FiniteDimensional ℝ V] in
/-- The parameters of a net are determined by their components. -/
private theorem netPar_mk_components (p : NetPar T V) :
    NetPar.mk (fun j => NetPar.vertex j p) (fun e => NetPar.logLen e p) = p := by
  rfl

omit [FiniteDimensional ℝ V] in
/-- Two parameters with the same vertices and the same numbers are equal. -/
private theorem netPar_eq_of_components (p q : NetPar T V)
    (hvertex : ∀ j, NetPar.vertex j p = NetPar.vertex j q)
    (hlen : ∀ e, NetPar.logLen e p = NetPar.logLen e q) :
    p = q := by
  calc
    p = NetPar.mk (fun j => NetPar.vertex j p) (fun e => NetPar.logLen e p) :=
      (netPar_mk_components p).symm
    _ = NetPar.mk (fun j => NetPar.vertex j q) (fun e => NetPar.logLen e q) := by
      congr 1
      · exact funext hvertex
      · exact funext hlen
    _ = q := netPar_mk_components q

/-- The distance of two nets with the same parameters is the distance of their velocities. -/
private theorem netSpace_norm_sub_eq_vel (u u' : NetSpace T V)
    (hpar : NetSpace.par u = NetSpace.par u') :
    ‖u - u'‖ = ‖NetSpace.vel u - NetSpace.vel u'‖ := by
  have hsq :
      ‖u - u'‖ ^ 2 = ‖NetSpace.vel u - NetSpace.vel u'‖ ^ 2 := by
    simpa only [map_sub, hpar, sub_self, norm_zero,
      zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add]
      using NetSpace.norm_sq (u - u')
  nlinarith only [hsq, norm_nonneg (u - u'),
    norm_nonneg (NetSpace.vel u - NetSpace.vel u')]

/-- The end points of an edge differ by the integral of its velocity. -/
private theorem netSpace_integral_vel (u : NetSpace T V) (e : Fin T.r) :
    (∫ σ : unitInterval, (NetSpace.vel u).fn (e, σ)) =
      NetPar.vertex (T.tgt e) (NetSpace.par u) - NetPar.vertex (T.src e) (NetSpace.par u) := by
  have hfull : Iic (1 : unitInterval) = univ := by
    ext τ
    simp [unitInterval.le_one']
  have he := NetSpace.pos_one u e
  rw [NetSpace.pos_eq, hfull, setIntegral_univ] at he
  rw [← he]
  abel

/-- A continuous curve is uniformly close to a smooth curve on the unit interval. -/
private theorem exists_smooth_near_continuous {f : ℝ → V} (hf : Continuous f) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ p : ℝ → V, ContDiff ℝ ∞ p ∧ ∀ t ∈ Icc (0 : ℝ) 1, ‖f t - p t‖ ≤ δ := by
  let b := stdOrthonormalBasis ℝ V
  let N : ℕ := Module.finrank ℝ V
  have hη : 0 < δ / (N + 1) := by positivity
  have h1 (i : Fin N) : ∃ p : Polynomial ℝ, ∀ t ∈ Icc (0 : ℝ) 1,
      |p.eval t - inner ℝ (b i) (f t)| < δ / (N + 1) :=
    exists_polynomial_near_of_continuousOn 0 1 (fun t => inner ℝ (b i) (f t))
      (continuous_const.inner hf).continuousOn _ hη
  choose p hp using h1
  refine ⟨fun t => ∑ i, (p i).eval t • b i, ?_, fun t ht => ?_⟩
  · refine ContDiff.sum fun i _ => ContDiff.smul ?_ contDiff_const
    simpa only [Polynomial.coe_aeval_eq_eval] using (p i).contDiff_aeval (𝕜 := ℝ) ∞
  · have h2 : (∑ i, (p i).eval t • b i) - f t =
        ∑ i, ((p i).eval t - inner ℝ (b i) (f t)) • b i := by
      simp only [sub_smul, Finset.sum_sub_distrib]
      rw [b.sum_repr' (f t)]
    rw [norm_sub_rev, h2]
    calc
      ‖∑ i, ((p i).eval t - inner ℝ (b i) (f t)) • b i‖ ≤
          ∑ i, ‖((p i).eval t - inner ℝ (b i) (f t)) • b i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin N, δ / (N + 1) := Finset.sum_le_sum fun i _ => by
          rw [norm_smul, b.norm_eq_one, mul_one, Real.norm_eq_abs]
          exact (hp i t ht).le
      _ = N * (δ / (N + 1)) := by simp
      _ ≤ δ := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith

/-- A velocity is close in `L²` to a velocity that is smooth on every edge. -/
private theorem exists_smooth_near_velocity {r : ℕ} (v : Velocity (edgeMeasure r) V) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ f : Fin r → ℝ → V, (∀ e, ContDiff ℝ ∞ (f e)) ∧
      AEStronglyMeasurable (fun z : Edges r => v.fn z - f z.1 (z.2 : ℝ)) (edgeMeasure r) ∧
      eLpNorm (fun z : Edges r => v.fn z - f z.1 (z.2 : ℝ)) 2 (edgeMeasure r) <
        ENNReal.ofReal ε := by
  have hε2 : 0 < ε / 2 := by positivity
  obtain ⟨g, hg⟩ := (BoundedContinuousFunction.toLp_denseRange V (edgeMeasure r) ℝ
    (p := 2) (by simp)).exists_dist_lt (show Lp V 2 (edgeMeasure r) from v) hε2
  have hvm : AEStronglyMeasurable v.fn (edgeMeasure r) :=
    (Lp.memLp (show Lp V 2 (edgeMeasure r) from v)).aestronglyMeasurable
  have hvg : eLpNorm (v.fn - (g : Edges r → V)) 2 (edgeMeasure r) < ENNReal.ofReal (ε / 2) := by
    rw [← edist_lt_ofReal, Lp.edist_def] at hg
    refine lt_of_eq_of_lt (eLpNorm_congr_ae ?_) hg
    filter_upwards [BoundedContinuousFunction.coeFn_toLp 2 (edgeMeasure r) ℝ g] with z hz
    exact congrArg (fun q : V => v.fn z - q) hz.symm
  let A : ℝ := (edgeMeasure r univ ^ (2 : ℝ≥0∞).toReal⁻¹).toReal
  have hAtop : edgeMeasure r univ ^ (2 : ℝ≥0∞).toReal⁻¹ ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top _ _)
  have hA : 0 ≤ A := ENNReal.toReal_nonneg
  have hδ : 0 < ε / 2 / (A + 1) := by positivity
  have h1 (e : Fin r) : ∃ p : ℝ → V, ContDiff ℝ ∞ p ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      ‖g (e, projIcc 0 1 zero_le_one t) - p t‖ ≤ ε / 2 / (A + 1) :=
    exists_smooth_near_continuous (f := fun t => g (e, projIcc 0 1 zero_le_one t))
      (g.continuous.comp (continuous_const.prodMk continuous_projIcc)) hδ
  choose f hf hgf using h1
  have hfc : Continuous fun z : Edges r => f z.1 (z.2 : ℝ) :=
    continuous_prod_of_discrete_left.mpr fun e => (hf e).continuous.comp continuous_subtype_val
  refine ⟨f, hf, hvm.sub hfc.aestronglyMeasurable, ?_⟩
  have hgfL : eLpNorm ((g : Edges r → V) - fun z : Edges r => f z.1 (z.2 : ℝ)) 2
      (edgeMeasure r) < ENNReal.ofReal (ε / 2) := by
    have h2 : eLpNorm ((g : Edges r → V) - fun z : Edges r => f z.1 (z.2 : ℝ)) 2
        (edgeMeasure r) ≤ edgeMeasure r univ ^ (2 : ℝ≥0∞).toReal⁻¹ *
          ENNReal.ofReal (ε / 2 / (A + 1)) := by
      refine eLpNorm_le_of_ae_bound (g.continuous.sub hfc).aestronglyMeasurable
        (ae_of_all _ fun z => ?_)
      have h3 := hgf z.1 z.2 z.2.2
      rwa [projIcc_val] at h3
    refine h2.trans_lt ?_
    rw [← ENNReal.ofReal_toReal hAtop, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    refine (ENNReal.ofReal_lt_ofReal_iff hε2).2 ?_
    change A * (ε / 2 / (A + 1)) < ε / 2
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  have hsum : (fun z : Edges r => v.fn z - f z.1 (z.2 : ℝ)) =
      (v.fn - (g : Edges r → V)) + ((g : Edges r → V) - fun z : Edges r => f z.1 (z.2 : ℝ)) := by
    ext z
    simp
  rw [hsum]
  refine (eLpNorm_add_le (by norm_num)).trans_lt ?_
  calc
    _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := ENNReal.add_lt_add hvg hgfL
    _ = ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_add hε2.le hε2.le, add_halves]

omit [FiniteDimensional ℝ V] in
/-- The integral over one edge is bounded by the `L²` norm. -/
private theorem enorm_edge_integral_le {r : ℕ} {q : Edges r → V}
    (hq : AEStronglyMeasurable q (edgeMeasure r)) (e : Fin r) :
    ‖∫ σ : unitInterval, q (e, σ)‖ₑ ≤ eLpNorm q 2 (edgeMeasure r) *
      edgeMeasure r univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) := by
  calc
    ‖∫ σ : unitInterval, q (e, σ)‖ₑ ≤ ∫⁻ σ : unitInterval, ‖q (e, σ)‖ₑ :=
      enorm_integral_le_lintegral_enorm _
    _ ≤ ∑' e' : Fin r, ∫⁻ σ : unitInterval, ‖q (e', σ)‖ₑ :=
      ENNReal.le_tsum (f := fun e' : Fin r => ∫⁻ σ : unitInterval, ‖q (e', σ)‖ₑ) e
    _ = ∫⁻ z, ‖q z‖ₑ ∂(edgeMeasure r) := by
      unfold edgeMeasure at hq ⊢
      rw [lintegral_prod _ hq.enorm, lintegral_count]
    _ = eLpNorm q 1 (edgeMeasure r) := (eLpNorm_one_eq_lintegral_enorm hq).symm
    _ ≤ _ := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num) hq

/-- A smooth velocity `f`, corrected by a constant `d`, is the velocity of a smooth curve with
compact support that starts in `a`. -/
private theorem exists_smooth_primitive {f : ℝ → V} (hf : ContDiff ℝ ∞ f) (a d : V) :
    ∃ w : ℝ → V, ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧ w 0 = a ∧
      w 1 = a + (∫ t in (0 : ℝ)..1, f t) + d ∧
      ∀ t ∈ Icc (0 : ℝ) 1, deriv w t = f t + d := by
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  let W : ℝ → V := fun t => a + (∫ s in (0 : ℝ)..t, f s) + t • d
  have hW (t : ℝ) : HasDerivAt W (f t + d) t := by
    have h1 := (hf.continuous.integral_hasStrictDerivAt 0 t).hasDerivAt
    have h2 : HasDerivAt (fun t : ℝ => t • d) d t := by
      simpa using (hasDerivAt_id t).smul_const d
    exact (h1.const_add a).add h2
  have hWs : ContDiff ℝ ∞ W := by
    refine contDiff_infty_iff_deriv.2 ⟨fun t => (hW t).differentiableAt, ?_⟩
    rw [show deriv W = fun t => f t + d from funext fun t => (hW t).deriv]
    exact hf.add contDiff_const
  let β : ContDiffBump (1 / 2 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  have hβ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : t ∈ Metric.ball (1 / 2 : ℝ) β.rIn := by
    change dist t (1 / 2) < 1
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  have hev (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (fun s => β s • W s) =ᶠ[𝓝 t] W := by
    filter_upwards [β.eventuallyEq_one_of_mem_ball (hβ t ht)] with s hs
    rw [hs, Pi.one_apply, one_smul]
  refine ⟨fun t => β t • W t, β.contDiff.smul hWs, β.hasCompactSupport.smul_right, ?_, ?_,
    fun t ht => ?_⟩
  · refine (hev 0 (by simp)).eq_of_nhds.trans ?_
    simp [W]
  · refine (hev 1 (by simp)).eq_of_nhds.trans ?_
    simp [W]
  · rw [(hev t ht).deriv_eq, (hW t).deriv]

/-- The velocity of a net is close in `L²` to the velocities of smooth curves with compact support
and with the same end points as the edges of the net. -/
private theorem netSpace_exists_smooth_velocity_approx (u : NetSpace T V)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ w : Fin T.r → ℝ → V,
      (∀ e, ContDiff ℝ ∞ (w e) ∧ HasCompactSupport (w e)) ∧
      (∀ e, w e 0 = NetPar.vertex (T.src e) (NetSpace.par u)) ∧
      (∀ e, w e 1 = NetPar.vertex (T.tgt e) (NetSpace.par u)) ∧
      (eLpNorm
        (fun z : Edges T.r =>
          (NetSpace.vel u).fn z - deriv (w z.1) (z.2 : ℝ))
        2 (edgeMeasure T.r)).toReal < ε := by
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  let B : ℝ≥0∞ := edgeMeasure T.r univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) *
    edgeMeasure T.r univ ^ (2 : ℝ≥0∞).toReal⁻¹
  have hB : B ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _))
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top _ _))
  have hB0 : 0 ≤ B.toReal := ENNReal.toReal_nonneg
  obtain ⟨f, hf, hqm, hq⟩ := exists_smooth_near_velocity (NetSpace.vel u)
    (show 0 < ε / (1 + B.toReal) by positivity)
  let q : Edges T.r → V := fun z => (NetSpace.vel u).fn z - f z.1 (z.2 : ℝ)
  let d : Fin T.r → V := fun e => ∫ σ : unitInterval, q (e, σ)
  have hd (e : Fin T.r) : d e = NetPar.vertex (T.tgt e) (NetSpace.par u) -
      NetPar.vertex (T.src e) (NetSpace.par u) - ∫ t in (0 : ℝ)..1, f e t := by
    have h1 : Integrable (fun σ : unitInterval => (NetSpace.vel u).fn (e, σ)) :=
      (integrable_fn_slice T.r V (NetSpace.vel u) e).integrable (by norm_num)
    have h2 : Integrable (fun σ : unitInterval => f e (σ : ℝ)) :=
      ((hf e).continuous.comp continuous_subtype_val).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [← netSpace_integral_vel u e, ← integral_unitInterval_vector]
    exact integral_sub h1 h2
  choose w hws hwc hw0 hw1 hwd using fun e => exists_smooth_primitive (hf e)
    (NetPar.vertex (T.src e) (NetSpace.par u)) (d e)
  refine ⟨w, fun e => ⟨hws e, hwc e⟩, hw0, fun e => ?_, ?_⟩
  · rw [hw1, hd]
    abel
  · have hdm : AEStronglyMeasurable (fun z : Edges T.r => d z.1) (edgeMeasure T.r) :=
      ((continuous_of_discreteTopology (f := d)).comp continuous_fst).aestronglyMeasurable
    have hdL : eLpNorm (fun z : Edges T.r => d z.1) 2 (edgeMeasure T.r) ≤
        eLpNorm q 2 (edgeMeasure T.r) * B := by
      refine (eLpNorm_le_of_ae_enorm_bound hdm
        (ae_of_all _ fun z => enorm_edge_integral_le hqm z.1)).trans_eq ?_
      rw [smul_eq_mul, mul_assoc]
    have heq : (fun z : Edges T.r => (NetSpace.vel u).fn z - deriv (w z.1) (z.2 : ℝ)) =
        q - fun z : Edges T.r => d z.1 := by
      ext z
      rw [hwd z.1 z.2 z.2.2]
      simp only [q, Pi.sub_apply]
      abel
    refine ENNReal.toReal_lt_of_lt_ofReal ?_
    rw [heq]
    calc
      eLpNorm (q - fun z : Edges T.r => d z.1) 2 (edgeMeasure T.r) ≤
          eLpNorm q 2 (edgeMeasure T.r) + eLpNorm q 2 (edgeMeasure T.r) * B :=
        (eLpNorm_sub_le (by norm_num)).trans (add_le_add le_rfl hdL)
      _ = eLpNorm q 2 (edgeMeasure T.r) * ENNReal.ofReal (1 + B.toReal) := by
        rw [ENNReal.ofReal_add zero_le_one hB0, ENNReal.ofReal_one, ENNReal.ofReal_toReal hB,
          mul_add, mul_one]
      _ < ENNReal.ofReal (ε / (1 + B.toReal)) * ENNReal.ofReal (1 + B.toReal) :=
        ENNReal.mul_lt_mul_left (by simpa using by positivity) ENNReal.ofReal_ne_top hq
      _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ (by positivity)]

/-- A bounded linear functional that vanishes on all nets of smooth curves with the numbers `0`
vanishes on all nets with the numbers `0`. -/
private theorem netSpace_eq_zero_on_zero_lengths
    (L : NetSpace T V →L[ℝ] ℝ)
    (h : ∀ (u : NetSpace T V) (w : Fin T.r → ℝ → V) (y : Fin T.k → V),
      (∀ e, ContDiff ℝ ∞ (w e) ∧ HasCompactSupport (w e)) → u.IsCurve w y 0 → L u = 0)
    (u : NetSpace T V) (hu : ∀ e, u.len e = 0) : L u = 0 := by
  classical
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  have hclosure : u ∈ closure {x : NetSpace T V | L x = 0} := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨w, hw, h0, h1, happrox⟩ :=
      netSpace_exists_smooth_velocity_approx u hε
    obtain ⟨u', hu'⟩ :=
      NetSpace.exists_isCurve w (fun e => (hw e).1.of_le (by simp))
        (fun j => NetPar.vertex j (NetSpace.par u))
        h0 h1 (0 : Fin T.r → ℝ)
    have hpar : NetSpace.par u' = NetSpace.par u := by
      apply netPar_eq_of_components
      · intro j
        exact hu'.vertex j
      · intro e
        change u'.len e = u.len e
        exact (hu'.len e).trans (hu e).symm
    have hvelnorm :
        ‖NetSpace.vel u - NetSpace.vel u'‖ =
          (eLpNorm
            (fun z : Edges T.r =>
              (NetSpace.vel u).fn z - deriv (w z.1) (z.2 : ℝ))
            2 (edgeMeasure T.r)).toReal := by
      have hd := Lp.dist_def
        (show Lp V 2 (edgeMeasure T.r) from NetSpace.vel u)
        (show Lp V 2 (edgeMeasure T.r) from NetSpace.vel u')
      rw [dist_eq_norm] at hd
      refine hd.trans ?_
      apply congrArg ENNReal.toReal
      apply eLpNorm_congr_ae
      filter_upwards [hu'.vel] with z hz
      exact congrArg (fun q : V => (NetSpace.vel u).fn z - q) hz
    refine ⟨u', h u' w (fun j => NetPar.vertex j (NetSpace.par u)) hw hu', ?_⟩
    rw [dist_eq_norm, netSpace_norm_sub_eq_vel u u' hpar.symm, hvelnorm]
    exact happrox
  have hclosed : IsClosed {x : NetSpace T V | L x = 0} :=
    isClosed_eq L.continuous continuous_const
  have hmem : u ∈ {x : NetSpace T V | L x = 0} := by
    simpa only [hclosed.closure_eq] using hclosure
  exact hmem

/-- **Nets of smooth curves are dense.** A bounded linear functional vanishes if it vanishes on all
nets of smooth curves with the numbers `0`, and on all nets with velocity `0` and vertices `0`. -/
theorem NetSpace.eq_zero_of_isCurve (L : NetSpace T V →L[ℝ] ℝ)
    (h1 : ∀ (u : NetSpace T V) (w : Fin T.r → ℝ → V) (y : Fin T.k → V),
      (∀ e, ContDiff ℝ ∞ (w e) ∧ HasCompactSupport (w e)) → u.IsCurve w y 0 → L u = 0)
    (h2 : ∀ u : NetSpace T V, NetSpace.vel u = 0 → (∀ j, NetPar.vertex j (NetSpace.par u) = 0) →
      L u = 0) : L = 0 := by
  classical
  ext u
  change L u = 0
  have hfull : Iic (1 : unitInterval) = univ := by
    ext τ
    constructor
    · intro _
      exact mem_univ τ
    · intro _
      exact τ.property.2
  have hedge (e : Fin T.r) :
      NetPar.vertex (T.src e) (NetSpace.par u) +
          (∫ σ : unitInterval, (NetSpace.vel u).fn (e, σ)) =
        NetPar.vertex (T.tgt e) (NetSpace.par u) := by
    have he := NetSpace.pos_one u e
    rw [NetSpace.pos_eq, hfull, setIntegral_univ] at he
    exact he
  obtain ⟨u0, hu0par, hu0vel⟩ :=
    NetSpace.exists_of (T := T) (V := V)
      (NetPar.mk (fun j => NetPar.vertex j (NetSpace.par u))
        (0 : Fin T.r → ℝ))
      (NetSpace.vel u) (by
        intro e
        simpa only [NetPar.vertex_mk] using hedge e)
  have hu0len : ∀ e, u0.len e = 0 := by
    intro e
    simp only [NetSpace.len, hu0par, NetPar.logLen_mk, Pi.zero_apply]
  have hLu0 : L u0 = 0 :=
    netSpace_eq_zero_on_zero_lengths L h1 u0 hu0len
  have hdiff : L (u - u0) = 0 := by
    apply h2
    · simp only [map_sub, hu0vel, sub_self]
    · intro j
      simp only [map_sub, hu0par, NetPar.vertex_mk, sub_self]
  simpa only [map_sub, hLu0, sub_zero] using hdiff

/-- An integral over all edges is the sum of the integrals over the edges. -/
theorem integral_edges {r : ℕ} {h : Edges r → ℝ} (hh : Integrable h (edgeMeasure r)) :
    ∫ z, h z ∂(edgeMeasure r) = ∑ e, ∫ τ : unitInterval, h (e, τ) := by
  classical
  unfold edgeMeasure at hh ⊢
  rw [integral_prod _ hh]
  simp [integral_fintype]

/-- An integral over the unit interval as a type is an interval integral. -/
theorem integral_unitInterval (h : ℝ → ℝ) :
    ∫ τ : unitInterval, h τ = ∫ t in (0 : ℝ)..1, h t := by
  exact integral_unitInterval_vector h

end DistinctAreas
