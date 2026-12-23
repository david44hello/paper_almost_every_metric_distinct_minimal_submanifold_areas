/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Network.Curves
public import DistinctAreas.Network.Energy

/-!
# The energy of a net of smooth curves

For a net of continuously differentiable curves the energy is a sum of integrals over the unit
interval, and linear combinations of such nets consist of the linear combinations of the curves.
-/

@[expose] public section

open scoped Topology BoundedContinuousFunction ENNReal ContDiff
open MeasureTheory Set ContinuousLinearMap

namespace DistinctAreas

variable {T : NetType} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- A function on the edges that is continuous on every edge is continuous. -/
theorem continuous_edges {r : ℕ} {W : Type*} [TopologicalSpace W] {h : Fin r → ℝ → W}
    (hh : ∀ e, Continuous (h e)) : Continuous fun z : Edges r => h z.1 z.2 :=
  continuous_prod_of_discrete_left.2 fun e => (hh e).comp continuous_subtype_val

/-- The integral of a function that is continuous on every edge. -/
theorem integral_edges_of_continuous {r : ℕ} {h : Fin r → ℝ → ℝ} (hh : ∀ e, Continuous (h e)) :
    ∫ z : Edges r, h z.1 z.2 ∂(edgeMeasure r) = ∑ e, ∫ t in (0 : ℝ)..1, h e t := by
  have h1 : Integrable (fun z : Edges r => h z.1 z.2) (edgeMeasure r) :=
    (continuous_edges hh).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_edges h1]
  exact Finset.sum_congr rfl fun e _ => integral_unitInterval (h e)

/-- The part of the energy that depends on the field, for a net of smooth curves. -/
theorem NetSpace.IsCurve.netForm_eq {u : NetSpace T V} {w : Fin T.r → ℝ → V} {y : Fin T.k → V}
    {a : Fin T.r → ℝ} (hu : u.IsCurve w y a) (hw : ∀ e, ContDiff ℝ 1 (w e)) {K : V → BForm V}
    (hK : Continuous K) : netForm K u = ∑ e, Real.exp (-a e) / 2 *
      ∫ t in (0 : ℝ)..1, BForm.bil (K (w e t)) (deriv (w e) t) (deriv (w e) t) := by
  let h : Fin T.r → ℝ → ℝ := fun e t =>
    Real.exp (-a e) / 2 * BForm.bil (K (w e t)) (deriv (w e) t) (deriv (w e) t)
  have hc : ∀ e, Continuous (h e) := by
    intro e
    have h1 : Continuous (deriv (w e)) := (hw e).continuous_deriv le_rfl
    have h2 : Continuous fun t => BForm.bil (K (w e t)) :=
      (BForm.bil (V := V)).continuous.comp (hK.comp (hw e).continuous)
    exact continuous_const.mul ((h2.clm_apply h1).clm_apply h1)
  have h3 : netForm K u = ∫ z : Edges T.r, h z.1 z.2 ∂(edgeMeasure T.r) := by
    refine integral_congr_ae ?_
    filter_upwards [hu.vel] with z hz
    obtain ⟨e, t⟩ := z
    simp only [hz, hu.len, hu.pos, h]
  rw [h3, integral_edges_of_continuous hc]
  exact Finset.sum_congr rfl fun e _ => intervalIntegral.integral_const_mul _ _

/-- The part of the energy that depends on the numbers of the edges only. -/
theorem NetSpace.IsCurve.netLength_eq {u : NetSpace T V} {w : Fin T.r → ℝ → V} {y : Fin T.k → V}
    {a : Fin T.r → ℝ} (hu : u.IsCurve w y a) : netLength u = ∑ e, Real.exp (a e) / 2 := by
  have h1 : netLength u = ∫ z : Edges T.r, (fun e (_ : ℝ) => Real.exp (a e) / 2) z.1 z.2
      ∂(edgeMeasure T.r) := by
    unfold netLength
    simp only [hu.len]
  rw [h1, integral_edges_of_continuous (h := fun e (_ : ℝ) => Real.exp (a e) / 2)
    fun e => continuous_const]
  simp

/-- A linear combination of nets of smooth curves consists of the linear combinations. -/
theorem NetSpace.IsCurve.add_smul {u u' : NetSpace T V} {w w' : Fin T.r → ℝ → V}
    {y y' : Fin T.k → V} {a a' : Fin T.r → ℝ} (hu : u.IsCurve w y a) (hu' : u'.IsCurve w' y' a')
    (hw : ∀ e, Differentiable ℝ (w e)) (hw' : ∀ e, Differentiable ℝ (w' e)) (s : ℝ) :
    (u + s • u').IsCurve (fun e t => w e t + s • w' e t) (fun j => y j + s • y' j)
      (fun e => a e + s * a' e) where
  vertex j := by simp only [map_add, map_smul, hu.vertex, hu'.vertex]
  len e := by
    have h1 : (u + s • u').len e = u.len e + s * u'.len e := by
      simp only [NetSpace.len, map_add, map_smul, smul_eq_mul]
    rw [h1, hu.len, hu'.len]
  pos e τ := by
    have h1 : (u + s • u').pos (e, τ) = u.pos (e, τ) + s • u'.pos (e, τ) := by
      simp only [NetSpace.pos, map_add, map_smul]
      rfl
    rw [h1, hu.pos, hu'.pos]
  vel := by
    have h1 : (NetSpace.vel (u + s • u')).fn =ᵐ[edgeMeasure T.r]
        fun z => (NetSpace.vel u).fn z + s • (NetSpace.vel u').fn z := by
      rw [map_add, map_smul]
      let v : Lp V 2 (edgeMeasure T.r) := NetSpace.vel u
      let v' : Lp V 2 (edgeMeasure T.r) := NetSpace.vel u'
      have h2 : ⇑(v + s • v') =ᵐ[edgeMeasure T.r] fun z => v z + s • v' z := by
        filter_upwards [Lp.coeFn_add v (s • v'), Lp.coeFn_smul s v'] with z h3 h4
        rw [h3, Pi.add_apply, h4, Pi.smul_apply]
      exact h2
    filter_upwards [h1, hu.vel, hu'.vel] with z h2 h3 h4
    rw [h2, h3, h4]
    exact (((hw z.1 _).hasDerivAt).add ((hw' z.1 _).hasDerivAt.const_smul s)).deriv.symm

/-- A net with velocity zero and vertices zero consists of the curves zero. -/
theorem NetSpace.isCurve_zero {u : NetSpace T V} (h1 : NetSpace.vel u = 0)
    (h2 : ∀ j, NetPar.vertex j (NetSpace.par u) = 0) : u.IsCurve 0 0 u.len where
  vertex := h2
  len _ := rfl
  pos e τ := by
    have h3 : u.pos (e, τ) = NetPar.vertex (T.src e) (NetSpace.par u) +
      primitive T.r V (NetSpace.vel u) (e, τ) := rfl
    rw [h3, h1, h2, map_zero]
    simp
  vel := by
    have h3 : (0 : Velocity (edgeMeasure T.r) V).fn =ᵐ[edgeMeasure T.r] 0 :=
      Lp.coeFn_zero V 2 (edgeMeasure T.r)
    rw [h1]
    filter_upwards [h3] with z hz
    rw [hz]
    simp

/-- The energy of a net is differentiable for a smooth field. -/
theorem differentiable_netEnergy {K : V → BForm V} (hK : ContDiff ℝ ∞ K) :
    Differentiable ℝ (netEnergy (T := T) K) := by
  have hΓ : ContDiff ℝ ∞ fun p : ℝ × V => K p.2 := hK.comp contDiff_snd
  have h1 : Differentiable ℝ (pathNetEnergy T hΓ) :=
    (contDiff_pathNetEnergy hΓ).differentiable (by simp)
  have h2 : netEnergy (T := T) K = fun u => pathNetEnergy T hΓ (0, u) := by
    funext u
    exact (pathNetEnergy_eq hΓ (0, u)).symm
  rw [h2]
  exact h1.comp ((differentiable_const _).prodMk differentiable_id)

/-- The gradient of the energy as the derivative along a curve of nets. -/
theorem netGrad_eq_of_hasDerivAt {K : V → BForm V} (hK : ContDiff ℝ ∞ K) (u₀ u : NetSpace T V)
    {θ : ℝ → ℝ} (h0 : θ 0 = 0) (h1 : HasDerivAt θ 1 0) {D : ℝ}
    (hD : HasDerivAt (fun s => netEnergy K (u₀ + θ s • u)) D 0) : netGrad K u₀ u = D := by
  have h2 : HasDerivAt (fun s => u₀ + θ s • u) ((1 : ℝ) • u) 0 :=
    (h1.smul_const u).const_add u₀
  have h3 : HasFDerivAt (netEnergy K) (netGrad K u₀) (u₀ + θ 0 • u) := by
    rw [h0, zero_smul, add_zero]
    exact (differentiable_netEnergy hK u₀).hasFDerivAt
  have h4 := h3.comp_hasDerivAt (0 : ℝ) h2
  rw [one_smul] at h4
  exact h4.unique hD

end DistinctAreas
