/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Analysis.ParamIntegral
public import DistinctAreas.Network.NetCurve
public import DistinctAreas.Network.Model
public import DistinctAreas.Geometry.AmbientCurve
public import DistinctAreas.Geometry.CurveVarifold

/-!
# The gradient of the energy at a net of geodesic segments

The energy of the net of finitely many geodesic segments has a gradient that vanishes on variations
with fixed vertices and on changes of the lengths. If the varifold of the segments is stationary,
the gradient also vanishes on variations by vector fields, and so it is zero.
-/

@[expose] public section

open scoped Manifold ContDiff Topology
open MeasureTheory Set Filter Metric

namespace DistinctAreas

variable {n : ℕ} {M : ClosedManifold n}

/-! ### Smooth families of curves near the image of the embedding -/

namespace Ambient

variable (A : Ambient M)

/-- The retraction of a smooth family of points near the image of `M` is smooth. -/
theorem contMDiff_ρ_comp {E : ℝ × ℝ → Eu A.N} (hE : ContDiff ℝ ∞ E) (hmem : ∀ x, E x ∈ A.O₁) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 n) ∞ fun x => A.ρ (E x) := fun x =>
  (A.contMDiffAt_ρ (hmem x)).comp x hE.contMDiff.contMDiffAt

/-- The image of a smooth curve in the Euclidean space is smooth. -/
theorem contDiff_embedding_comp {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ) (𝓡 n) ∞ γ) :
    ContDiff ℝ ∞ fun t => A.e.1 (γ t) :=
  (A.e.2.1.comp hγ).contDiff

/-- The points of `M` are in the set where the cut-off function is one. -/
theorem embedding_mem (p : M) : A.e.1 p ∈ A.O₁ := A.range_subset (mem_range_self p)

/-- The field of a tensor on the velocity of a curve in `M`. -/
theorem bil_tensor_embedding (k : SymTensor n M) {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ) (𝓡 n) ∞ γ)
    (t : ℝ) : BForm.bil (A.tensor k (A.e.1 (γ t))) (deriv (fun t => A.e.1 (γ t)) t)
      (deriv (fun t => A.e.1 (γ t)) t) = curveForm k γ t := by
  have h1 := A.bil_tensor_curve k (c := fun t => A.e.1 (γ t))
    ((A.contDiff_embedding_comp hγ).differentiable (by simp) t) (A.embedding_mem _)
  simpa only [A.retract] using h1

/-- The field of a metric on the velocity of a curve in `M`. -/
theorem bil_metric_embedding (g : SymTensor n M) {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ) (𝓡 n) ∞ γ)
    (t : ℝ) : BForm.bil (A.metric g (A.e.1 (γ t))) (deriv (fun t => A.e.1 (γ t)) t)
      (deriv (fun t => A.e.1 (γ t)) t) = curveForm g γ t := by
  have h1 := A.bil_metric_curve g (c := fun t => A.e.1 (γ t))
    ((A.contDiff_embedding_comp hγ).differentiable (by simp) t) (A.embedding_mem _)
  simpa only [A.retract, A.q_embedding, deriv_const, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, add_zero] using h1

/-- For a smooth family of curves near the image of `M` that starts in `M`, the energy in the
Euclidean space and the energy of the retracted curves have the same derivative. -/
theorem exists_energy_variation (g : SymTensor n M) {E : ℝ × ℝ → Eu A.N} (hE : ContDiff ℝ ∞ E)
    (hmem : ∀ x, E x ∈ A.O₁) (h0 : ∀ t, A.q (E (0, t)) = 0) :
    ∃ D, HasDerivAt (fun s => ∫ t in (0 : ℝ)..1, curveForm g (fun t => A.ρ (E (s, t))) t) D 0 ∧
      HasDerivAt (fun s => ∫ t in (0 : ℝ)..1, BForm.bil (A.metric g (E (s, t)))
        (deriv (fun t => E (s, t)) t) (deriv (fun t => E (s, t)) t)) D 0 := by
  have h1 := contDiff_curveForm g (A.contMDiff_ρ_comp hE hmem)
  have hq : ContDiff ℝ ∞ fun x => A.q (E x) := contDiff_iff_contDiffAt.2 fun x =>
    (A.contDiffAt_q (hmem x)).comp x hE.contDiffAt
  obtain ⟨D, hD⟩ := exists_hasDerivAt_integral h1 0
  refine ⟨D, hD, ?_⟩
  have h2 := hasDerivAt_integral_add h1.continuous (contDiff_norm_deriv_sq hq).continuous hD
    (hasDerivAt_integral_norm_sq hq h0)
  refine h2.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  refine intervalIntegral.integral_congr fun t _ => ?_
  exact A.bil_metric_curve g (c := fun t => E (s, t)) (hasDerivAt_snd hE s t).differentiableAt
    (hmem (s, t))

end Ambient

/-- The velocity of a geodesic segment is never zero. -/
theorem IsGeodesicSegment.velocity_ne_zero {g : SymTensor n M} {γ : ℝ → M}
    (hγ : IsGeodesicSegment g γ) (t : ℝ) : mfderiv 𝓘(ℝ) (𝓡 n) γ t (1 : ℝ) ≠ 0 := by
  intro h0
  obtain ⟨l, hl, h1⟩ := hγ.speed
  have h2 : curveForm g γ t = 0 := by
    rw [curveForm, h0, map_zero]
  rw [h1 t] at h2
  exact (pow_pos hl 2).ne' h2

/-- The edges of a net start in their first vertices. -/
theorem NetSpace.pos_zero {T : NetType} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (u : NetSpace T V) (e : Fin T.r) :
    u.pos (e, 0) = NetPar.vertex (T.src e) (NetSpace.par u) := by
  have h1 : (Iic (0 : unitInterval)) = {0} := by
    ext τ
    simp only [mem_Iic, mem_singleton_iff]
    exact ⟨fun h => le_antisymm h unitInterval.nonneg', fun h => h.le⟩
  rw [NetSpace.pos_eq, h1, Measure.restrict_singleton, measure_singleton, zero_smul,
    integral_zero_measure, add_zero]

/-! ### The gradient at a net of geodesic segments -/

section Gradient

variable {A : Ambient M} {T : NetType} {g : SymTensor n M} {γ : Fin T.r → ℝ → M}
  {l : Fin T.r → ℝ} {u₀ : Nets A T} {y₀ : Fin T.k → Eu A.N}

/-- The field of a metric is smooth. -/
theorem contDiff_metric_const (A : Ambient M) (g : SymTensor n M) : ContDiff ℝ ∞ (A.metric g) :=
  (contDiff_tensor_const g).add A.contDiff_normal

/-- The gradient on a variation by smooth curves is a sum of derivatives of the energies of the
retracted curves. -/
theorem metricGrad_eq_sum (hγ : ∀ e, ContMDiff 𝓘(ℝ) (𝓡 n) ∞ (γ e)) (hl : ∀ e, 0 < l e)
    (h₀ : u₀.IsCurve (fun e t => A.e.1 (γ e t)) y₀ fun e => Real.log (l e)) {u : Nets A T}
    {w : Fin T.r → ℝ → Eu A.N} {y : Fin T.k → Eu A.N} (hw : ∀ e, ContDiff ℝ ∞ (w e))
    (hu : u.IsCurve w y 0) {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (hθ0 : θ 0 = 0)
    (hθ1 : HasDerivAt θ 1 0) (hmem : ∀ e s t, A.e.1 (γ e t) + θ s • w e t ∈ A.O₁) :
    ∃ D : Fin T.r → ℝ, (∀ e, HasDerivAt (fun s => ∫ t in (0 : ℝ)..1,
        curveForm g (fun t => A.ρ (A.e.1 (γ e t) + θ s • w e t)) t) (D e) 0) ∧
      metricGrad A g u₀ u = ∑ e, D e / (2 * l e) := by
  have hE₀ : ∀ e, ContDiff ℝ ∞ fun t => A.e.1 (γ e t) := fun e => A.contDiff_embedding_comp (hγ e)
  have hE : ∀ e, ContDiff ℝ ∞ fun x : ℝ × ℝ => A.e.1 (γ e x.2) + θ x.1 • w e x.2 := fun e =>
    ((hE₀ e).comp contDiff_snd).add ((hθ.comp contDiff_fst).smul ((hw e).comp contDiff_snd))
  choose D hD₁ hD₂ using fun e => A.exists_energy_variation g (hE e) (fun x => hmem e x.1 x.2)
    fun t => by rw [hθ0, zero_smul, add_zero, A.q_embedding]
  refine ⟨D, hD₁, ?_⟩
  have h1 : HasDerivAt (fun s => ∑ e, Real.exp (-Real.log (l e)) / 2 *
      (∫ t in (0 : ℝ)..1, BForm.bil (A.metric g (A.e.1 (γ e t) + θ s • w e t))
        (deriv (fun t => A.e.1 (γ e t) + θ s • w e t) t)
        (deriv (fun t => A.e.1 (γ e t) + θ s • w e t) t)) +
      ∑ e, Real.exp (Real.log (l e)) / 2)
      (∑ e, Real.exp (-Real.log (l e)) / 2 * D e) 0 :=
    (HasDerivAt.fun_sum fun e _ => (hD₂ e).const_mul _).add_const _
  have h2 : ∑ e, D e / (2 * l e) = ∑ e, Real.exp (-Real.log (l e)) / 2 * D e := by
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Real.exp_neg, Real.exp_log (hl e)]
    have := (hl e).ne'
    field_simp
  rw [h2]
  refine netGrad_eq_of_hasDerivAt (contDiff_metric_const A g) u₀ u hθ0 hθ1
    (h1.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_))
  have h3 := h₀.add_smul hu (fun e => (hE₀ e).differentiable (by simp))
    (fun e => (hw e).differentiable (by simp)) (θ s)
  have h4 : ∀ e, ContDiff ℝ 1 fun t => A.e.1 (γ e t) + θ s • w e t := fun e => by
    have h5 : ContDiff ℝ ∞ fun t => A.e.1 (γ e t) + θ s • w e t :=
      (hE₀ e).add ((hw e).const_smul (θ s))
    exact h5.of_le (by simp)
  simp only [netEnergy]
  rw [h3.netForm_eq h4 (contDiff_metric_const A g).continuous, h3.netLength_eq]
  simp only [Pi.zero_apply, mul_zero, add_zero]

/-- The gradient vanishes on the changes of the lengths. -/
theorem metricGrad_eq_zero_of_vel (hγ : ∀ e, ContMDiff 𝓘(ℝ) (𝓡 n) ∞ (γ e)) (hl : ∀ e, 0 < l e)
    (hspeed : ∀ e t, curveForm g (γ e) t = l e ^ 2)
    (h₀ : u₀.IsCurve (fun e t => A.e.1 (γ e t)) y₀ fun e => Real.log (l e)) {u : Nets A T}
    (h1 : NetSpace.vel u = 0) (h2 : ∀ j, NetPar.vertex j (NetSpace.par u) = 0) :
    metricGrad A g u₀ u = 0 := by
  have hu := NetSpace.isCurve_zero h1 h2
  have hE₀ : ∀ e, ContDiff ℝ ∞ fun t => A.e.1 (γ e t) := fun e => A.contDiff_embedding_comp (hγ e)
  have h3 : ∀ s : ℝ, netEnergy (A.metric g) (u₀ + s • u) =
      ∑ e, (Real.exp (-(Real.log (l e) + s * u.len e)) / 2 * l e ^ 2 +
        Real.exp (Real.log (l e) + s * u.len e) / 2) := by
    intro s
    have h4 := h₀.add_smul hu (fun e => (hE₀ e).differentiable (by simp))
      (fun e => differentiable_const _) s
    simp only [Pi.zero_apply, smul_zero, add_zero] at h4
    rw [netEnergy, h4.netForm_eq (fun e => (hE₀ e).of_le (by simp))
      (contDiff_metric_const A g).continuous, h4.netLength_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [A.bil_metric_embedding g (hγ e), hspeed e, intervalIntegral.integral_const, sub_zero,
      one_smul]
  refine netGrad_eq_of_hasDerivAt (θ := fun s => s) (contDiff_metric_const A g) u₀ u rfl
    (hasDerivAt_id 0) ?_
  have h5 : HasDerivAt (fun s : ℝ => ∑ e, (Real.exp (-(Real.log (l e) + s * u.len e)) / 2 *
      l e ^ 2 + Real.exp (Real.log (l e) + s * u.len e) / 2)) (∑ _e : Fin T.r, 0) 0 := by
    refine HasDerivAt.fun_sum fun e _ => ?_
    have h6 : HasDerivAt (fun s : ℝ => Real.log (l e) + s * u.len e) (u.len e) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (u.len e)).const_add (Real.log (l e))
    have h7 := ((h6.fun_neg.exp.div_const 2).mul_const (l e ^ 2)).add (h6.exp.div_const 2)
    convert h7 using 1
    rw [zero_mul, add_zero, Real.exp_neg, Real.exp_log (hl e)]
    have := (hl e).ne'
    field_simp
    ring
  rw [Finset.sum_const_zero] at h5
  exact h5.congr_of_eventuallyEq (Eventually.of_forall h3)

/-- The gradient vanishes on bounded variations with fixed vertices. -/
theorem metricGrad_eq_zero_of_ends (hγ : ∀ e, IsGeodesicSegment g (γ e)) (hl : ∀ e, 0 < l e)
    (h₀ : u₀.IsCurve (fun e t => A.e.1 (γ e t)) y₀ fun e => Real.log (l e)) {u : Nets A T}
    {w : Fin T.r → ℝ → Eu A.N} {y : Fin T.k → Eu A.N} (hw : ∀ e, ContDiff ℝ ∞ (w e))
    (hu : u.IsCurve w y 0) {C : ℝ} (hC : ∀ e t, ‖w e t‖ ≤ C) (h0 : ∀ e, w e 0 = 0)
    (h1 : ∀ e, w e 1 = 0) : metricGrad A g u₀ u = 0 := by
  obtain ⟨δ, hδ, hmem⟩ := A.exists_radius
  obtain ⟨θ, hθ, hθ0, hθ1, hθC⟩ := exists_bounded_time hδ (le_max_right C 0) (Eu A.N)
  have hmem' : ∀ e s t, A.e.1 (γ e t) + θ s • w e t ∈ A.O₁ := fun e s t =>
    hmem _ _ (hθC s _ ((hC e t).trans (le_max_left _ _)))
  obtain ⟨D, hD, hsum⟩ := metricGrad_eq_sum (g := g) (fun e => (hγ e).smooth) hl h₀ hw hu hθ hθ0
    hθ1 hmem'
  rw [hsum]
  refine Finset.sum_eq_zero fun e _ => ?_
  let Ψ : ℝ × ℝ → M := fun x => A.ρ (A.e.1 (γ e x.2) + θ x.1 • w e x.2)
  have hΨ : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 n) ∞ Ψ := by
    refine A.contMDiff_ρ_comp (E := fun x => A.e.1 (γ e x.2) + θ x.1 • w e x.2) ?_
      fun x => hmem' e x.1 x.2
    exact ((A.contDiff_embedding_comp (hγ e).smooth).comp contDiff_snd).add
      ((hθ.comp contDiff_fst).smul ((hw e).comp contDiff_snd))
  have h2 := (hγ e).critical Ψ hΨ
    (fun t => by simp only [Ψ, hθ0, zero_smul, add_zero, A.retract])
    (fun s => by simp only [Ψ, h0, h1, smul_zero, add_zero, A.retract, and_self])
  rw [(hD e).unique h2, zero_div]

/-- The gradient vanishes on the variation by a smooth vector field if the varifold of the segments
is stationary. -/
theorem metricGrad_eq_zero_of_field (hg : g ∈ Met n M) (hγ : ∀ e, IsGeodesicSegment g (γ e))
    (hl : ∀ e, 0 < l e) (hspeed : ∀ e t, curveForm g (γ e) t = l e ^ 2)
    (hV : IsStationary g (∑ e, curveVarifold g (γ e)))
    (h₀ : u₀.IsCurve (fun e t => A.e.1 (γ e t)) y₀ fun e => Real.log (l e)) {u : Nets A T}
    {X : Eu A.N → Eu A.N} (hX : ContDiff ℝ ∞ X) (hXc : HasCompactSupport X)
    {y : Fin T.k → Eu A.N} (hu : u.IsCurve (fun e t => X (A.e.1 (γ e t))) y 0) :
    metricGrad A g u₀ u = 0 := by
  obtain ⟨C, hC⟩ := hXc.exists_bound_of_continuous hX.continuous
  obtain ⟨δ, hδ, hmem⟩ := A.exists_radius
  obtain ⟨θ, hθ, hθ0, hθ1, hθC⟩ := exists_bounded_time hδ (le_max_right C 0) (Eu A.N)
  have hmem' : ∀ s (p : M), A.e.1 p + θ s • X (A.e.1 p) ∈ A.O₁ := fun s p =>
    hmem _ _ (hθC s _ ((hC _).trans (le_max_left _ _)))
  obtain ⟨D, hD, hsum⟩ := metricGrad_eq_sum (g := g) (fun e => (hγ e).smooth) hl h₀
    (fun e => hX.comp (A.contDiff_embedding_comp (hγ e).smooth)) hu hθ hθ0 hθ1
    fun e s t => hmem' s (γ e t)
  rw [hsum]
  let Φ : ℝ × M → M := fun x => A.ρ (A.e.1 x.2 + θ x.1 • X (A.e.1 x.2))
  have hΦ : ContMDiff (𝓘(ℝ).prod (𝓡 n)) (𝓡 n) ∞ Φ := by
    intro x
    have h1 : ContMDiff (𝓘(ℝ).prod (𝓡 n)) (𝓡 A.N) ∞ fun x : ℝ × M => A.e.1 x.2 :=
      A.e.2.1.comp contMDiff_snd
    have h2 : ContMDiff (𝓘(ℝ).prod (𝓡 n)) (𝓡 A.N) ∞
        fun x : ℝ × M => A.e.1 x.2 + θ x.1 • X (A.e.1 x.2) :=
      h1.add ((hθ.contMDiff.comp contMDiff_fst).smul (hX.contMDiff.comp h1))
    exact (A.contMDiffAt_ρ (hmem' x.1 x.2)).comp x h2.contMDiffAt
  have hΦ0 : ∀ x, Φ (0, x) = x := fun x => by
    simp only [Φ, hθ0, zero_smul, add_zero, A.retract]
  have h3 := hV.2 Φ hΦ hΦ0
  have h4 : ∀ s, ∫ P, planeJacobian g (fun x => Φ (s, x)) P ∂(∑ e, curveVarifold g (γ e)) =
      ∑ e, ∫ t in (0 : ℝ)..1, √(curveForm g (fun t => Φ (s, γ e t)) t) := by
    intro s
    have h5 : ContMDiff (𝓡 n) (𝓡 n) ∞ fun x => Φ (s, x) :=
      hΦ.comp (contMDiff_const.prodMk contMDiff_id)
    have h6 := fun e => integral_planeJacobian_curveVarifold hg (hγ e).smooth
      (fun t _ => (hγ e).velocity_ne_zero t) h5
    rw [integral_finsetSum_measure fun e _ => (h6 e).1]
    exact Finset.sum_congr rfl fun e _ => (h6 e).2
  have h7 : HasDerivAt (fun s => ∑ e, ∫ t in (0 : ℝ)..1, √(curveForm g (fun t => Φ (s, γ e t)) t))
      (∑ e, D e / (2 * l e)) 0 := by
    refine HasDerivAt.fun_sum fun e _ => ?_
    have h8 : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 n) ∞ fun x : ℝ × ℝ => Φ (x.1, γ e x.2) :=
      hΦ.comp (contDiff_fst.contMDiff.prodMk ((hγ e).smooth.comp contDiff_snd.contMDiff))
    refine hasDerivAt_length (Ψ := fun x => Φ (x.1, γ e x.2)) h8 (hl e) (fun t _ => ?_) (hD e)
    simp only [hΦ0]
    exact hspeed e t
  simp only [h4] at h3
  exact h7.unique h3

/-- **The gradient vanishes** at the net of finitely many geodesic segments with a stationary
varifold, for a Riemannian metric. Different vertices of the net are different points of `M`. -/
theorem metricGrad_eq_zero (hg : g ∈ Met n M) (hγ : ∀ e, IsGeodesicSegment g (γ e))
    (hl : ∀ e, 0 < l e) (hspeed : ∀ e t, curveForm g (γ e) t = l e ^ 2)
    (hV : IsStationary g (∑ e, curveVarifold g (γ e))) {pt : Fin T.k → M}
    (hpt : Function.Injective pt) (hsrc : ∀ e, pt (T.src e) = γ e 0)
    (htgt : ∀ e, pt (T.tgt e) = γ e 1)
    (h₀ : u₀.IsCurve (fun e t => A.e.1 (γ e t)) (fun j => A.e.1 (pt j))
      fun e => Real.log (l e)) : metricGrad A g u₀ = 0 := by
  refine NetSpace.eq_zero_of_isCurve _ (fun u w y hw hu => ?_) fun u h1 h2 =>
    metricGrad_eq_zero_of_vel (fun e => (hγ e).smooth) hl hspeed h₀ h1 h2
  obtain ⟨X, hX, hXc, hXy⟩ := exists_smooth_interpolation (A.e.2.2.1.comp hpt) y
  have hXE : ∀ e, ContDiff ℝ ∞ fun t => X (A.e.1 (γ e t)) := fun e =>
    hX.comp (A.contDiff_embedding_comp (hγ e).smooth)
  have hX0 : ∀ e, X (A.e.1 (γ e 0)) = y (T.src e) := fun e => by rw [← hsrc]; exact hXy _
  have hX1 : ∀ e, X (A.e.1 (γ e 1)) = y (T.tgt e) := fun e => by rw [← htgt]; exact hXy _
  obtain ⟨u₂, hu₂⟩ := NetSpace.exists_isCurve (T := T) (fun e t => X (A.e.1 (γ e t)))
    (fun e => (hXE e).of_le (by simp)) y hX0 hX1 0
  have h3 : metricGrad A g u₀ u₂ = 0 := metricGrad_eq_zero_of_field hg hγ hl hspeed hV h₀ hX hXc hu₂
  have hw0 : ∀ e, w e 0 = y (T.src e) := fun e => by
    rw [← hu.vertex, ← NetSpace.pos_zero, hu.pos]; rfl
  have hw1 : ∀ e, w e 1 = y (T.tgt e) := fun e => by
    rw [← hu.vertex, ← NetSpace.pos_one, hu.pos]; rfl
  have h4 := hu.add_smul hu₂ (fun e => (hw e).1.differentiable (by simp))
    (fun e => (hXE e).differentiable (by simp)) (-1)
  have h5 : (fun e => (0 : Fin T.r → ℝ) e + -1 * (0 : Fin T.r → ℝ) e) = 0 := by
    funext e; simp
  rw [h5] at h4
  obtain ⟨CX, hCX⟩ := hXc.exists_bound_of_continuous hX.continuous
  choose Cw hCw using fun e => (hw e).2.exists_bound_of_continuous (hw e).1.continuous
  have hw' : ∀ e, ContDiff ℝ ∞ fun t => w e t + (-1 : ℝ) • X (A.e.1 (γ e t)) := fun e =>
    (hw e).1.add ((hXE e).const_smul (-1 : ℝ))
  have h6 : metricGrad A g u₀ (u + (-1 : ℝ) • u₂) = 0 := by
    refine metricGrad_eq_zero_of_ends hγ hl h₀ hw' h4
      (C := (∑ e, |Cw e|) + CX) (fun e t => ?_) (fun e => ?_) fun e => ?_
    · refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · exact ((hCw e t).trans (le_abs_self _)).trans
          (Finset.single_le_sum (f := fun e => |Cw e|) (fun _ _ => abs_nonneg _)
            (Finset.mem_univ e))
      · rw [neg_one_smul, norm_neg]
        exact hCX _
    · rw [hw0, hX0, neg_one_smul, add_neg_cancel]
    · rw [hw1, hX1, neg_one_smul, add_neg_cancel]
  rw [map_add, map_smul, h3, smul_zero, add_zero] at h6
  exact h6

end Gradient

end DistinctAreas
