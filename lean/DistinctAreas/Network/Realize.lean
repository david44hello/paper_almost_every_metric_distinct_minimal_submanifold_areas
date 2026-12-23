/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Network.Variation

/-!
# Stationary integral 1-varifolds are critical nets

By the structure theorem a stationary integral 1-varifold is a finite sum of geodesic segments.
These segments form a net in the Euclidean space of the embedding, and this net is a critical point
of the energy.
-/

@[expose] public section

open scoped Manifold ContDiff Topology
open MeasureTheory Set Filter Metric

namespace DistinctAreas

variable {n : ℕ} {M : ClosedManifold n}

/-- A stationary integral 1-varifold is a finite sum of varifolds of geodesic segments, where a
segment can occur several times. -/
theorem exists_geodesics (hnet : StationaryNetworks) {g : SymTensor n M} (hg : g ∈ Met n M)
    {V : Measure (Plane n M)} (h1 : IsIntegralVarifold 1 g V) (h2 : IsStationary g V) :
    ∃ (r : ℕ) (γ : Fin r → ℝ → M), (∀ e, IsGeodesicSegment g (γ e)) ∧
      V = ∑ e, curveVarifold g (γ e) := by
  obtain ⟨r, q, γ, hγ, hV⟩ := hnet n M g hg V h1 h2
  let φ : (Σ e : Fin r, Fin (q e)) ≃ Fin (∑ e, q e) := finSigmaFinEquiv
  refine ⟨∑ e, q e, fun x => γ (φ.symm x).1, fun x => (hγ _).2, ?_⟩
  rw [φ.symm.sum_comp (fun y : Σ e : Fin r, Fin (q e) => curveVarifold g (γ y.1)),
    Fintype.sum_sigma, hV]
  refine Finset.sum_congr rfl fun e _ => ?_
  change _ = ∑ _y : Fin (q e), curveVarifold g (γ e)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]

/-- The mass of a finite sum of varifolds of geodesic segments is the sum of the speeds. -/
theorem real_univ_sum_curveVarifold {g : SymTensor n M} {r : ℕ} {γ : Fin r → ℝ → M}
    (hγ : ∀ e, IsGeodesicSegment g (γ e)) {l : Fin r → ℝ} (hl : ∀ e, 0 < l e)
    (hspeed : ∀ e t, curveForm g (γ e) t = l e ^ 2) :
    (∑ e, curveVarifold g (γ e)).real univ = ∑ e, l e := by
  have h1 := fun e => curveVarifold_univ (g := g) (hγ e).smooth
    fun t _ => (hγ e).velocity_ne_zero t
  rw [Measure.real, Measure.finsetSum_apply, ENNReal.toReal_sum fun e _ => (h1 e).1]
  refine Finset.sum_congr rfl fun e _ => (h1 e).2.trans ?_
  simp only [hspeed e, Real.sqrt_sq (hl e).le, intervalIntegral.integral_const, sub_zero, one_smul]

/-- The derivative of the mass of a finite sum of varifolds of geodesic segments. -/
theorem massDerivative_sum_curveVarifold {g : SymTensor n M} (hg : g ∈ Met n M) {r : ℕ}
    {γ : Fin r → ℝ → M} (hγ : ∀ e, IsGeodesicSegment g (γ e)) {l : Fin r → ℝ} (hl : ∀ e, 0 < l e)
    (hspeed : ∀ e t, curveForm g (γ e) t = l e ^ 2) (k : SymTensor n M) :
    massDerivative g k (∑ e, curveVarifold g (γ e)) =
      ∑ e, (l e)⁻¹ / 2 * ∫ t in (0 : ℝ)..1, curveForm k (γ e) t := by
  have h1 := fun e => massDerivative_curveVarifold hg k (hγ e).smooth
    fun t _ => (hγ e).velocity_ne_zero t
  rw [massDerivative, integral_finsetSum_measure fun e _ => (h1 e).1]
  refine Finset.sum_congr rfl fun e _ => (h1 e).2.trans ?_
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ => ?_
  have h2 := (hl e).ne'
  simp only [hspeed e, Real.sqrt_sq (hl e).le]
  field_simp

/-- **Every stationary integral 1-varifold is given by a critical net**, with the same mass and the
same derivatives of the mass, for a Riemannian metric. The structure theorem for stationary integral
1-varifolds is a hypothesis. -/
theorem exists_critical_net (hnet : StationaryNetworks) (A : Ambient M) {g : SymTensor n M}
    (hg : g ∈ Met n M) {V : Measure (Plane n M)} (hV : V ∈ stationaryClass g 1) :
    ∃ (T : NetType) (u : Nets A T), metricGrad A g u = 0 ∧
      V.real univ = netEnergy (A.metric g) u ∧
      ∀ k, massDerivative g k V = netForm (A.tensor k) u := by
  rw [stationaryClass, ite_eq_left rfl] at hV
  obtain ⟨-, hint, hstat⟩ := hV
  obtain ⟨r, γ, hγ, rfl⟩ := exists_geodesics hnet hg hint hstat
  choose l hl hspeed using fun e => (hγ e).speed
  obtain ⟨k, pt, src, tgt, hpt, hsrc, htgt⟩ := exists_graph (fun e => γ e 0) fun e => γ e 1
  let T : NetType := ⟨r, k, src, tgt⟩
  have hE : ∀ e : Fin T.r, ContDiff ℝ 1 fun t => A.e.1 (γ e t) := fun e =>
    (A.contDiff_embedding_comp (hγ e).smooth).of_le (by simp)
  obtain ⟨u, hu⟩ := NetSpace.exists_isCurve (T := T) (fun e t => A.e.1 (γ e t)) hE
    (fun j => A.e.1 (pt j)) (fun e => congrArg A.e.1 (hsrc e).symm)
    (fun e => congrArg A.e.1 (htgt e).symm) fun e => Real.log (l e)
  refine ⟨T, u, metricGrad_eq_zero (T := T) hg hγ hl hspeed hstat hpt hsrc htgt hu, ?_, fun k => ?_⟩
  · rw [real_univ_sum_curveVarifold hγ hl hspeed, netEnergy,
      hu.netForm_eq hE (contDiff_metric_const A g).continuous, hu.netLength_eq,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    have h1 := (hl e).ne'
    simp only [A.bil_metric_embedding g (hγ e).smooth, hspeed e, intervalIntegral.integral_const,
      sub_zero, one_smul, Real.exp_neg, Real.exp_log (hl e)]
    field_simp
    ring
  · rw [massDerivative_sum_curveVarifold hg hγ hl hspeed,
      hu.netForm_eq hE (contDiff_tensor_const k).continuous]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [A.bil_tensor_embedding k (hγ e).smooth, Real.exp_neg, Real.exp_log (hl e)]

end DistinctAreas
