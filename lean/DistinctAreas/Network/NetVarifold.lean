/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Geometry.CurvePieces
public import DistinctAreas.Network.EnergyVariation
public import DistinctAreas.Network.EulerLagrange
public import DistinctAreas.Network.Variation

/-!
# The varifold of a critical net

A critical net with edges in the image of `M` consists of immersed curves in `M` with constant
speed. The sum of the varifolds of these curves is a stationary integral varifold, or zero. Its mass
is the energy of the net.
-/

@[expose] public section

open scoped Manifold ContDiff Topology
open MeasureTheory Set Filter Metric

namespace DistinctAreas

variable {n : ℕ} {M : ClosedManifold n} {A : Ambient M} {T : NetType} {g : SymTensor n M}

/-! ### The curves -/

/-- A smooth curve in the Euclidean space that lies in the image of `M` on the unit interval is, on
the unit interval, the image of a smooth curve in `M`. -/
theorem exists_curve_in_manifold {W : ℝ → Eu A.N} (hW : ContDiff ℝ ∞ W)
    (hWM : ∀ t ∈ Icc (0 : ℝ) 1, W t ∈ range A.e.1) :
    ∃ γ : ℝ → M, ContMDiff 𝓘(ℝ) (𝓡 n) ∞ γ ∧ ∀ t ∈ Icc (0 : ℝ) 1, A.e.1 (γ t) = W t := by
  obtain ⟨θ, hθ, hθU, hθ1⟩ := exists_smooth_clamp (A.isOpen_one.preimage hW.continuous)
    fun t ht => A.range_subset (hWM t ht)
  refine ⟨fun t => A.ρ (W (θ t)), fun t => ?_, fun t ht => ?_⟩
  · exact (A.contMDiffAt_ρ (hθU t)).comp t (hW.comp hθ).contMDiff.contMDiffAt
  · have h1 : θ t = t := (hθ1 t ht).eq_of_nhds
    obtain ⟨p, hp⟩ := hWM t ht
    beta_reduce
    rw [h1, ← hp, A.retract]

/-- **The edges of a critical net** in the image of `M` are immersed curves in `M` with constant
speed. -/
theorem exists_curves_of_critical (hg : g ∈ Met n M) {u₀ : Nets A T}
    (hu : metricGrad A g u₀ = 0) (hZ : ∀ z, u₀.pos z ∈ range A.e.1) :
    ∃ (γ : Fin T.r → ℝ → M) (l : Fin T.r → ℝ), (∀ e, ContMDiff 𝓘(ℝ) (𝓡 n) ∞ (γ e)) ∧
      (∀ e, 0 < l e) ∧ (∀ e, ∀ t ∈ Icc (0 : ℝ) 1, curveForm g (γ e) t = l e ^ 2) ∧
      u₀.IsCurve (fun e t => A.e.1 (γ e t)) (fun j => NetPar.vertex j (NetSpace.par u₀))
        fun e => Real.log (l e) := by
  obtain ⟨c, hc, hpos⟩ := A.exists_metric_pos hg
  obtain ⟨W, hW, hcurve, hspeed⟩ := NetSpace.exists_isCurve_of_netGrad_eq_zero
    (contDiff_metric_const A g) (A.bil_metric_symm g) hc hpos hu
  have hWM : ∀ e, ∀ t ∈ Icc (0 : ℝ) 1, W e t ∈ range A.e.1 := fun e t ht => by
    rw [← hcurve.pos e ⟨t, ht⟩]
    exact hZ _
  choose γ hγ hγW using fun e => exists_curve_in_manifold (hW e) (hWM e)
  have hloc : ∀ e, ∀ t ∈ Ioo (0 : ℝ) 1, (fun t => A.e.1 (γ e t)) =ᶠ[𝓝 t] W e := fun e t ht => by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact hγW e s (Ioo_subset_Icc_self hs)
  refine ⟨γ, fun e => Real.exp (u₀.len e), hγ, fun e => Real.exp_pos _, fun e => ?_, ?_⟩
  · have h1 : IsClosed {t | curveForm g (γ e) t = Real.exp (u₀.len e) ^ 2} :=
      isClosed_eq (contDiff_curveForm_one g (hγ e)).continuous continuous_const
    have h2 : Ioo (0 : ℝ) 1 ⊆ {t | curveForm g (γ e) t = Real.exp (u₀.len e) ^ 2} := by
      intro t ht
      have h3 := A.bil_metric_embedding g (hγ e) t
      have h4 : A.e.1 (γ e t) = W e t := (hloc e t ht).eq_of_nhds
      rw [(hloc e t ht).deriv_eq, h4, hspeed e t (Ioo_subset_Icc_self ht)] at h3
      exact h3.symm
    have h5 := h1.closure_subset_iff.2 h2
    rwa [closure_Ioo zero_ne_one] at h5
  · refine ⟨fun j => rfl, fun e => (Real.log_exp _).symm, fun e τ => ?_, ?_⟩
    · rw [hcurve.pos e τ, hγW e τ τ.2]
    · have h1 : ∀ᵐ z ∂(edgeMeasure T.r), (z.2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by
        refine ae_edges_iff.2 fun e => ae_unitInterval_of_ae (p := fun t => t ∈ Ioo (0 : ℝ) 1) ?_
        rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
        exact ae_restrict_mem measurableSet_Ioo
      filter_upwards [hcurve.vel, h1] with z hz hz1
      rw [hz, (hloc z.1 z.2 hz1).deriv_eq]

section Varifold

variable {r : ℕ} {γ : Fin r → ℝ → M} {l : Fin r → ℝ}

/-- The velocity of a curve with positive speed is not zero. -/
theorem velocity_ne_zero_of_speed {c : ℝ → M} {a t : ℝ} (ha : 0 < a)
    (h : curveForm g c t = a ^ 2) : mfderiv 𝓘(ℝ) (𝓡 n) c t (1 : ℝ) ≠ 0 := by
  intro h0
  have h2 : curveForm g c t = 0 := by
    rw [curveForm, h0, map_zero]
  rw [h] at h2
  exact (pow_pos ha 2).ne' h2

/-- The mass of a finite sum of varifolds of curves with constant speed is the sum of the speeds. -/
theorem real_univ_sum_of_speed (hγ : ∀ e, ContMDiff 𝓘(ℝ) (𝓡 n) ∞ (γ e)) (hl : ∀ e, 0 < l e)
    (hspeed : ∀ e, ∀ t ∈ Icc (0 : ℝ) 1, curveForm g (γ e) t = l e ^ 2) :
    (∑ e, curveVarifold g (γ e)) univ ≠ ⊤ ∧
      (∑ e, curveVarifold g (γ e)).real univ = ∑ e, l e := by
  have h1 := fun e => curveVarifold_univ (g := g) (hγ e)
    fun t ht => velocity_ne_zero_of_speed (hl e) (hspeed e t ht)
  constructor
  · rw [Measure.finsetSum_apply]
    exact ENNReal.sum_ne_top.2 fun e _ => (h1 e).1
  · rw [Measure.real, Measure.finsetSum_apply, ENNReal.toReal_sum fun e _ => (h1 e).1]
    refine Finset.sum_congr rfl fun e _ => (h1 e).2.trans ?_
    have h2 : ∀ t ∈ uIcc (0 : ℝ) 1, √(curveForm g (γ e) t) = l e := fun t ht => by
      rw [uIcc_of_le zero_le_one] at ht
      rw [hspeed e t ht, Real.sqrt_sq (hl e).le]
    rw [intervalIntegral.integral_congr h2, intervalIntegral.integral_const, sub_zero, one_smul]

/-- The derivative of the mass of a finite sum of varifolds of curves with constant speed. -/
theorem massDerivative_sum_of_speed (hg : g ∈ Met n M)
    (hγ : ∀ e, ContMDiff 𝓘(ℝ) (𝓡 n) ∞ (γ e)) (hl : ∀ e, 0 < l e)
    (hspeed : ∀ e, ∀ t ∈ Icc (0 : ℝ) 1, curveForm g (γ e) t = l e ^ 2) (k : SymTensor n M) :
    massDerivative g k (∑ e, curveVarifold g (γ e)) =
      ∑ e, (l e)⁻¹ / 2 * ∫ t in (0 : ℝ)..1, curveForm k (γ e) t := by
  have h1 := fun e => massDerivative_curveVarifold hg k (hγ e)
    fun t ht => velocity_ne_zero_of_speed (hl e) (hspeed e t ht)
  rw [massDerivative, integral_finsetSum_measure fun e _ => (h1 e).1]
  refine Finset.sum_congr rfl fun e _ => (h1 e).2.trans ?_
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le zero_le_one] at ht
  have h2 := (hl e).ne'
  rw [hspeed e t ht, Real.sqrt_sq (hl e).le]
  field_simp

/-- A finite sum of varifolds of curves with constant speed is integral. -/
theorem isIntegralVarifold_sum_of_speed (hγ : ∀ e, ContMDiff 𝓘(ℝ) (𝓡 n) ∞ (γ e))
    (hl : ∀ e, 0 < l e) (hspeed : ∀ e, ∀ t ∈ Icc (0 : ℝ) 1, curveForm g (γ e) t = l e ^ 2) :
    IsIntegralVarifold 1 g (∑ e, curveVarifold g (γ e)) :=
  isIntegralVarifold_sum fun e => isIntegralVarifold_curveVarifold g (hγ e)
    fun t ht => velocity_ne_zero_of_speed (hl e) (hspeed e t ht)

end Varifold

section Critical

variable {γ : Fin T.r → ℝ → M} {l : Fin T.r → ℝ} {u₀ : Nets A T} {y₀ : Fin T.k → Eu A.N}

/-- The mass of the varifold of a net is the energy of the net, and the derivatives of the mass are
the values of the fields of the tensors. -/
theorem mass_eq_netEnergy (hg : g ∈ Met n M) (hγ : ∀ e, ContMDiff 𝓘(ℝ) (𝓡 n) ∞ (γ e))
    (hl : ∀ e, 0 < l e) (hspeed : ∀ e, ∀ t ∈ Icc (0 : ℝ) 1, curveForm g (γ e) t = l e ^ 2)
    (h₀ : u₀.IsCurve (fun e t => A.e.1 (γ e t)) y₀ fun e => Real.log (l e)) :
    (∑ e, curveVarifold g (γ e)).real univ = netEnergy (A.metric g) u₀ ∧
      ∀ k, massDerivative g k (∑ e, curveVarifold g (γ e)) = netForm (A.tensor k) u₀ := by
  have hE : ∀ e, ContDiff ℝ 1 fun t => A.e.1 (γ e t) := fun e =>
    (A.contDiff_embedding_comp (hγ e)).of_le (by simp)
  refine ⟨?_, fun k => ?_⟩
  · rw [(real_univ_sum_of_speed hγ hl hspeed).2, netEnergy,
      h₀.netForm_eq hE (contDiff_metric_const A g).continuous, h₀.netLength_eq,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    have h1 := (hl e).ne'
    have h2 : ∀ t ∈ uIcc (0 : ℝ) 1, curveForm g (γ e) t = l e ^ 2 := fun t ht => by
      rw [uIcc_of_le zero_le_one] at ht
      exact hspeed e t ht
    simp only [A.bil_metric_embedding g (hγ e)]
    rw [intervalIntegral.integral_congr h2]
    simp only [intervalIntegral.integral_const, sub_zero, one_smul, Real.exp_neg,
      Real.exp_log (hl e)]
    field_simp
    ring
  · rw [massDerivative_sum_of_speed hg hγ hl hspeed,
      h₀.netForm_eq hE (contDiff_tensor_const k).continuous]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [A.bil_tensor_embedding k (hγ e), Real.exp_neg, Real.exp_log (hl e)]

/-- **The varifold of a critical net is stationary,** for a Riemannian metric and a net whose edges
are smooth curves in `M` with constant positive speed. -/
theorem isStationary_of_critical (hg : g ∈ Met n M) (hγ : ∀ e, ContMDiff 𝓘(ℝ) (𝓡 n) ∞ (γ e))
    (hl : ∀ e, 0 < l e) (hspeed : ∀ e, ∀ t ∈ Icc (0 : ℝ) 1, curveForm g (γ e) t = l e ^ 2)
    (h₀ : u₀.IsCurve (fun e t => A.e.1 (γ e t)) y₀ fun e => Real.log (l e))
    (hu₀ : metricGrad A g u₀ = 0) : IsStationary g (∑ e, curveVarifold g (γ e)) := by
  refine ⟨(real_univ_sum_of_speed hγ hl hspeed).1, fun Φ hΦ hΦ0 => ?_⟩
  -- the curves of the family in the Euclidean space, and the variation field
  have hΨ : ∀ e, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 n) ∞ fun x : ℝ × ℝ => Φ (x.1, γ e x.2) := fun e =>
    hΦ.comp (contDiff_fst.contMDiff.prodMk ((hγ e).comp contDiff_snd.contMDiff))
  have hE₂ : ∀ e, ContDiff ℝ ∞ fun x : ℝ × ℝ => A.e.1 (Φ (x.1, γ e x.2)) := fun e =>
    (A.e.2.1.comp (hΨ e)).contDiff
  have hE₀ : ∀ e, ContDiff ℝ ∞ fun t => A.e.1 (γ e t) := fun e => A.contDiff_embedding_comp (hγ e)
  let X : M → Eu A.N := fun p => deriv (fun s => A.e.1 (Φ (s, p))) 0
  have hX : ∀ e, ContDiff ℝ ∞ fun t => X (γ e t) := fun e => by
    have h1 : (fun t => X (γ e t)) =
        fun t => fderiv ℝ (fun x : ℝ × ℝ => A.e.1 (Φ (x.1, γ e x.2))) (0, t) (1, 0) :=
      funext fun t => (hasDerivAt_fst (hE₂ e) 0 t).deriv
    rw [h1]
    exact (((hE₂ e).fderiv_right (m := ∞) (by simp)).comp
      (contDiff_const.prodMk contDiff_id)).clm_apply contDiff_const
  -- the variation field, with a bounded change of the time
  obtain ⟨ψ, hψ, hψU, hψ1⟩ := exists_smooth_clamp (U := Ioo (-1) 2) isOpen_Ioo
    fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hψ' : ∀ t ∈ Icc (0 : ℝ) 1, ψ t = t := fun t ht => (hψ1 t ht).eq_of_nhds
  let w : Fin T.r → ℝ → Eu A.N := fun e t => X (γ e (ψ t))
  have hw : ∀ e, ContDiff ℝ ∞ (w e) := fun e => (hX e).comp hψ
  obtain ⟨C, hC0, hC⟩ : ∃ C, 0 ≤ C ∧ ∀ e t, ‖w e t‖ ≤ C := by
    choose C hC using fun e => (isCompact_Icc (a := (-1 : ℝ)) (b := 2)).exists_bound_of_continuousOn
      (hX e).continuous.continuousOn
    refine ⟨∑ e, |C e|, Finset.sum_nonneg fun e _ => abs_nonneg _, fun e t => ?_⟩
    exact ((hC e _ (Ioo_subset_Icc_self (hψU t))).trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun e => |C e|) (fun _ _ => abs_nonneg _) (Finset.mem_univ e))
  have hv0 : ∀ e, γ e 0 = A.ρ (NetPar.vertex (T.src e) (NetSpace.par u₀)) := fun e => by
    have h1 := h₀.pos e 0
    rw [NetSpace.pos_zero] at h1
    rw [h1]
    exact (A.retract _).symm
  have hv1 : ∀ e, γ e 1 = A.ρ (NetPar.vertex (T.tgt e) (NetSpace.par u₀)) := fun e => by
    have h1 := h₀.pos e 1
    rw [NetSpace.pos_one] at h1
    rw [h1]
    exact (A.retract _).symm
  obtain ⟨u, hu⟩ := NetSpace.exists_isCurve (T := T) w (fun e => (hw e).of_le (by simp))
    (fun j => X (A.ρ (NetPar.vertex j (NetSpace.par u₀))))
    (fun e => by simp only [w, hψ' 0 (by simp), hv0])
    (fun e => by simp only [w, hψ' 1 (by simp), hv1]) 0
  obtain ⟨δ, hδ, hmem⟩ := A.exists_radius
  obtain ⟨θ, hθ, hθ0, hθ1, hθC⟩ := exists_bounded_time hδ hC0 (Eu A.N)
  have hmem' : ∀ e s t, A.e.1 (γ e t) + θ s • w e t ∈ A.O₁ := fun e s t =>
    hmem _ _ (hθC s _ (hC e t))
  obtain ⟨D, hD, hsum⟩ := metricGrad_eq_sum (g := g) hγ hl h₀ hw hu hθ hθ0 hθ1 hmem'
  rw [hu₀, zero_apply] at hsum
  -- both families of curves have the same derivative of the energy
  have hD₂ : ∀ e, HasDerivAt
      (fun s => ∫ t in (0 : ℝ)..1, curveForm g (fun t => Φ (s, γ e t)) t) (D e) 0 := by
    intro e
    have hE₁ : ContDiff ℝ ∞ fun x : ℝ × ℝ => A.e.1 (γ e x.2) + θ x.1 • w e x.2 :=
      ((hE₀ e).comp contDiff_snd).add ((hθ.comp contDiff_fst).smul ((hw e).comp contDiff_snd))
    obtain ⟨D', h1, h2⟩ := A.exists_energy_variation g hE₁ (fun x => hmem' e x.1 x.2)
      fun t => by rw [hθ0, zero_smul, add_zero, A.q_embedding]
    rw [h1.unique (hD e)] at h2
    have h3 := hasDerivAt_energy_congr (contDiff_metric_const A g) hE₁ (hE₂ e)
      (fun t => by simp only [hθ0, zero_smul, add_zero, hΦ0]) (fun t ht => ?_) h2
    · refine h3.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
      refine intervalIntegral.integral_congr fun t _ => ?_
      have h4 : ContMDiff 𝓘(ℝ) (𝓡 n) ∞ fun t => Φ (s, γ e t) :=
        hΦ.comp (contMDiff_const.prodMk (hγ e))
      exact (A.bil_metric_embedding g h4 t).symm
    · filter_upwards [hψ1 t ht] with r hr
      have h5 : HasDerivAt (fun s => A.e.1 (γ e r) + θ s • w e r) ((1 : ℝ) • w e r) 0 :=
        (hθ1.smul_const _).const_add _
      rw [h5.deriv, one_smul]
      simp only [w, hr, id_eq, X]
  have h4 : ∀ s, ∫ P, planeJacobian g (fun x => Φ (s, x)) P ∂(∑ e, curveVarifold g (γ e)) =
      ∑ e, ∫ t in (0 : ℝ)..1, √(curveForm g (fun t => Φ (s, γ e t)) t) := by
    intro s
    have h5 : ContMDiff (𝓡 n) (𝓡 n) ∞ fun x => Φ (s, x) :=
      hΦ.comp (contMDiff_const.prodMk contMDiff_id)
    have h6 := fun e => integral_planeJacobian_curveVarifold hg (hγ e)
      (fun t ht => velocity_ne_zero_of_speed (hl e) (hspeed e t ht)) h5
    rw [integral_finsetSum_measure fun e _ => (h6 e).1]
    exact Finset.sum_congr rfl fun e _ => (h6 e).2
  have h5 : HasDerivAt (fun s => ∑ e, ∫ t in (0 : ℝ)..1,
      √(curveForm g (fun t => Φ (s, γ e t)) t)) (∑ e, D e / (2 * l e)) 0 := by
    refine HasDerivAt.fun_sum fun e _ => ?_
    refine hasDerivAt_length (Ψ := fun x => Φ (x.1, γ e x.2)) (hΨ e) (hl e) (fun t ht => ?_)
      (hD₂ e)
    simp only [hΦ0]
    exact hspeed e t ht
  rw [← hsum] at h5
  simp only [h4]
  exact h5

end Critical

/-- **Critical nets are stationary varifolds.** A critical net with edges in the image of `M` gives
a varifold that is zero or belongs to `S_1(g)`, with the same mass and the same derivatives. -/
theorem exists_varifold_of_critical (hg : g ∈ Met n M) {u₀ : Nets A T}
    (hu : metricGrad A g u₀ = 0) (hZ : ∀ z, u₀.pos z ∈ range A.e.1) :
    ∃ V : Measure (Plane n M), (V = 0 ∨ V ∈ stationaryClass g 1) ∧
      V.real univ = netEnergy (A.metric g) u₀ ∧
      ∀ k, massDerivative g k V = netForm (A.tensor k) u₀ := by
  obtain ⟨γ, l, hγ, hl, hspeed, h₀⟩ := exists_curves_of_critical hg hu hZ
  refine ⟨∑ e, curveVarifold g (γ e), ?_, mass_eq_netEnergy hg hγ hl hspeed h₀⟩
  by_cases hV : ∑ e, curveVarifold g (γ e) = 0
  · exact Or.inl hV
  · refine Or.inr ?_
    rw [stationaryClass, ite_eq_left rfl]
    exact ⟨hV, isIntegralVarifold_sum_of_speed hγ hl hspeed,
      isStationary_of_critical hg hγ hl hspeed h₀ hu⟩

end DistinctAreas
