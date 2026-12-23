/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Surface.FrameForm
public import DistinctAreas.Surface.MinimalZero
public import DistinctAreas.Surface.FirstVariation

/-!
# Smooth critical points are normal, and graphs in `M` are immersions

The tangential part of a smooth critical point changes only the penalty, so it vanishes. If the
graph of a small smooth function lies in `M`, then it is an immersion into `M`, and the functional
is its area.
-/

@[expose] public section

open scoped Manifold ContDiff Topology
open MeasureTheory Set Filter Metric

namespace DistinctAreas

namespace Base

variable {m n : ℕ} {M : ClosedManifold n} {S : ClosedManifold m} (𝓑 : Base M S)

/-- The projection onto the normal space is idempotent. -/
theorem P_P (x : S) (v : Eu 𝓑.A.N) : 𝓑.P x (𝓑.P x v) = 𝓑.P x v :=
  (𝓑.isNormalProj_P x).2.2 _ fun u => (𝓑.isNormalProj_P x).2.1 u v

theorem scal_nonneg (x : S) (v : Eu 𝓑.A.N) : 0 ≤ BForm.bil (𝓑.scal x) v v := by
  rcases eq_or_ne v 0 with rfl | h
  · rw [map_zero]
  · exact (𝓑.scal_symm_pos.2 x v h).le

/-- The penalty bounds the tangential part of the value. -/
theorem half_scal_rest_le_penalty (x : S) (ξ : 𝓑.J1) :
    BForm.bil (𝓑.scal x) (𝓑.rest (𝓑.B.e.1 x) ξ) (𝓑.rest (𝓑.B.e.1 x) ξ) / 2 ≤
      𝓑.penalty (𝓑.B.e.1 x) ξ := by
  have h1 := 𝓑.frameForm_nonneg x fun a => 𝓑.restD (𝓑.B.e.1 x) ξ a
  have h2 : 𝓑.penalty (𝓑.B.e.1 x) ξ =
      (BForm.bil (𝓑.scal x) (𝓑.rest (𝓑.B.e.1 x) ξ) (𝓑.rest (𝓑.B.e.1 x) ξ) +
        𝓑.frameForm x (fun a => 𝓑.restD (𝓑.B.e.1 x) ξ a) fun a => 𝓑.restD (𝓑.B.e.1 x) ξ a) / 2 := by
    rw [penalty, 𝓑.B.ext_apply]
    rfl
  rw [h2]
  linarith

/-- The quotient of the determinants depends only on the graph. -/
theorem quot_congr_graph (g : SymTensor n M) {u v : Smth S (Eu 𝓑.A.N)} (h : 𝓑.graph u = 𝓑.graph v)
    (x : S) : 𝓑.quot g x (𝓑.B.jet1 u x) = 𝓑.quot g x (𝓑.B.jet1 v x) := by
  rw [quot_jet1, quot_jet1, h]

/-- **Smooth critical points are normal,** if their first jets lie in the region where the
Lagrangian is the area density plus the penalty. -/
theorem normal_of_critical {g : SymTensor n M} {φ : Smth S (Eu 𝓑.A.N)}
    (hr : ∀ x, 1 / 2 < 𝓑.quot g x (𝓑.B.jet1 φ x))
    (hcrit : ∀ ψ : Smth S (Eu 𝓑.A.N), fderiv ℝ (𝓑.B.lagEnergy (𝓑.B.vol 𝓑.pull) (𝓑.lag g))
      (𝓑.B.toJet (Eu 𝓑.A.N) φ) (𝓑.B.toJet (Eu 𝓑.A.N) ψ) = 0) (x : S) : 𝓑.P x (φ x) = φ x := by
  have : IsFiniteMeasure (𝓑.B.vol 𝓑.pull) := isFiniteMeasure_area 𝓑.pull
  let J := 𝓑.B.toJet (Eu 𝓑.A.N)
  let E :=𝓑.B.lagEnergy (𝓑.B.vol 𝓑.pull) (𝓑.lag g)
  let w : Smth S (Eu 𝓑.A.N) := ⟨fun x => 𝓑.P x (φ x), 𝓑.P.contMDiff.clm_apply φ.contMDiff⟩
  let ψ : Smth S (Eu 𝓑.A.N) := φ - w
  have hw : ∀ x, 𝓑.P x (w x) = w x := fun x => 𝓑.P_P x _
  have hψ : ∀ x, 𝓑.P x (ψ x) = 0 := by
    intro x
    change 𝓑.P x (φ x - 𝓑.P x (φ x)) = 0
    rw [map_sub, P_P, sub_self]
  have hgr : ∀ c : ℝ, 𝓑.graph (w + c • ψ) = 𝓑.graph φ := by
    intro c
    funext x
    change 𝓑.F₀ x + 𝓑.P x (w x + c • ψ x) = 𝓑.F₀ x + 𝓑.P x (φ x)
    rw [map_add, map_smul, hψ, smul_zero, add_zero, hw]
    rfl
  let pen : ℝ := ∫ x : S, 𝓑.penalty (𝓑.B.e.1 x) (𝓑.B.jet1 ψ x) ∂(areaMeasure 𝓑.pull S id)
  let a₀ : ℝ := ∫ x : S, √(𝓑.quot g x (𝓑.B.jet1 φ x)) ∂(areaMeasure 𝓑.pull S id)
  have h1 : ∀ c : ℝ, E (J w + c • J ψ) = a₀ + c ^ 2 * pen := by
    intro c
    have hq : ∀ x, 𝓑.quot g x (𝓑.B.jet1 (w + c • ψ : Smth S (Eu 𝓑.A.N)) x) =
        𝓑.quot g x (𝓑.B.jet1 φ x) := 𝓑.quot_congr_graph g (hgr c)
    have h2 := 𝓑.lagEnergy_eq hw ψ c fun x => by rw [hq]; exact hr x
    simp only [hq] at h2
    rw [← map_smul, ← map_add]
    exact h2
  have h2 : J w + (1 : ℝ) • J ψ = J φ := by
    rw [one_smul, ← map_add]
    congr 1
    exact add_sub_cancel _ _
  have h3 : HasDerivAt (fun c : ℝ => E (J w + c • J ψ)) 0 1 := by
    have h4 := hasDerivAt_along_line (𝓑.B.contDiff_lagEnergy_const (𝓑.B.vol 𝓑.pull)
      (𝓑.contDiff_lag_const g)) (J w) (J ψ) 1
    rw [h2] at h4
    rw [← hcrit ψ]
    exact h4
  have h4 : HasDerivAt (fun c : ℝ => a₀ + c ^ 2 * pen) (2 * pen) 1 := by
    have h5 := (((hasDerivAt_id (1 : ℝ)).fun_pow 2).mul_const pen).const_add a₀
    simpa using h5
  have h5 : pen = 0 := by
    have h6 := (h3.congr_of_eventuallyEq (Eventually.of_forall fun c => (h1 c).symm)).unique h4
    linarith
  -- the penalty vanishes at every point
  have hpos : ∀ x : S, 0 ≤ 𝓑.penalty (𝓑.B.e.1 x) (𝓑.B.jet1 ψ x) := fun x =>
    (div_nonneg (𝓑.scal_nonneg x _) zero_le_two).trans (𝓑.half_scal_rest_le_penalty x _)
  have h6 : 𝓑.penalty (𝓑.B.e.1 x) (𝓑.B.jet1 ψ x) = 0 := by
    by_contra hne
    have hc : Continuous fun x : 𝓑.B.Pt => 𝓑.penalty (𝓑.B.e.1 x) (𝓑.B.jet1 ψ x) :=
      𝓑.continuous_penalty ψ
    have h7 := hc.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := 𝓑.μ) (x := x)
      (HasCompactSupport.of_compactSpace _) (fun x => hpos x) hne
    exact h7.ne' h5
  have h7 : 𝓑.rest (𝓑.B.e.1 x) (𝓑.B.jet1 ψ x) = ψ x := by
    rw [rest, 𝓑.B.ext_apply]
    change ψ x - 𝓑.P x (ψ x) = ψ x
    rw [hψ, sub_zero]
  have h8 := 𝓑.half_scal_rest_le_penalty x (𝓑.B.jet1 ψ x)
  rw [h6, h7] at h8
  have h9 : ψ x = 0 := by
    by_contra hne
    have := 𝓑.scal_symm_pos.2 x _ hne
    linarith
  exact (sub_eq_zero.1 h9).symm

/-! ### Graphs in `M` -/

theorem formMat_mulVec {k : ℕ} (a : Eu k →L[ℝ] Eu k →L[ℝ] ℝ) (v : Eu k) (i : Fin k) :
    (formMat a).mulVec v i = a (EuclideanSpace.single i (1 : ℝ)) v := by
  conv_rhs => rw [← sum_smul_single v]
  simp [Matrix.mulVec, dotProduct, formMat, mul_comm]

/-- **The immersion of a graph in `M`.** If the graph of a smooth function `φ` lies in `M` and the
first jet of `φ` lies in the region where the Lagrangian is the area density, then the graph is a
smooth immersion of `S` into `M`. -/
theorem exists_immersion_of_graph {g : SymTensor n M} {φ : Smth S (Eu 𝓑.A.N)}
    (hr : ∀ x, 1 / 2 < 𝓑.quot g x (𝓑.B.jet1 φ x)) (hO : ∀ x, 𝓑.graph φ x ∈ range 𝓑.A.e.1) :
    ∃ f : S → M, ContMDiff (𝓡 m) (𝓡 n) ∞ f ∧
      (∀ x, Function.Injective (mfderiv (𝓡 m) (𝓡 n) f x)) ∧ 𝓑.graph φ = 𝓑.A.e.1 ∘ f := by
  let f : S → M := 𝓑.A.ρ ∘ 𝓑.graph φ
  have hf : ContMDiff (𝓡 m) (𝓡 n) ∞ f := 𝓑.A.smooth.comp_contMDiff (𝓑.contMDiff_graph φ)
    fun x => 𝓑.A.subset_O (𝓑.A.range_subset (hO x))
  have hgr : 𝓑.graph φ = 𝓑.A.e.1 ∘ f := by
    funext x
    obtain ⟨p, hp⟩ := hO x
    change 𝓑.graph φ x = 𝓑.A.e.1 (𝓑.A.ρ (𝓑.graph φ x))
    rw [← hp, 𝓑.A.retract]
  refine ⟨f, hf, fun x => ?_, hgr⟩
  have h1 : (formMat (pullTensor g f x)).det ≠ 0 := by
    intro h0
    have h2 := hr x
    rw [𝓑.quot_embed g hf hgr, h0, zero_div] at h2
    linarith
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  by_contra hne
  let v' : Eu m := v
  refine h1 (Matrix.exists_mulVec_eq_zero_iff.1 ⟨v', fun h => hne ?_, funext fun i => ?_⟩)
  · exact WithLp.ofLp_injective 2 h
  · rw [formMat_mulVec, pullTensor_apply]
    have h2 : dMan f x v' = 0 := hv
    rw [h2, map_zero]
    rfl

/-- The functional at a normal function with a graph in `M` is the area. -/
theorem area_eq_lagEnergy {g : SymTensor n M} {φ : Smth S (Eu 𝓑.A.N)}
    (hφ : ∀ x, 𝓑.P x (φ x) = φ x) (hr : ∀ x, 1 / 2 < 𝓑.quot g x (𝓑.B.jet1 φ x)) {f : S → M}
    (hf : ContMDiff (𝓡 m) (𝓡 n) ∞ f) (hgr : 𝓑.graph φ = 𝓑.A.e.1 ∘ f) :
    (areaMeasure g S f).real univ =
      𝓑.B.lagEnergy (𝓑.B.vol 𝓑.pull) (𝓑.lag g) (𝓑.B.toJet (Eu 𝓑.A.N) φ) := by
  have h0 : φ + (0 : ℝ) • φ = φ := by simp
  have h2 := 𝓑.lagEnergy_eq (g := g) hφ φ 0 (by rw [h0]; exact hr)
  rw [h0] at h2
  rw [h2, area_eq_integral g 𝓑.pull_mem_Met hf (𝓑.continuous_sqrt_quot g φ)
    (fun x => Real.sqrt_nonneg _) (𝓑.relativeDensity_embed g hf hgr)]
  simp

end Base

end DistinctAreas
