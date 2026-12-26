/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Minimal.System
public import DistinctAreas.Minimal.Trace
public import DistinctAreas.Analysis.UniqueContinuation

/-!
# Minimal graphs that agree on an open set

A solution of the minimal surface equation that is a graph over `ℝ^m` solves a quasilinear system
with the scalar principal part `∑ g^{ij} ∂_i ∂_j`. The difference of two such graphs therefore
satisfies a linear elliptic inequality, and unique continuation applies.
-/

@[expose] public section

open scoped ContDiff Topology
open Set Filter

namespace DistinctAreas

variable {m n : ℕ}

/-- A continuous function that vanishes at points arbitrarily close to `x₀` vanishes at `x₀`. -/
theorem eq_of_frequently_eq {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {φ ψ : X → Y} {x₀ : X} (hφ : ContinuousAt φ x₀) (hψ : ContinuousAt ψ x₀)
    (h : ∃ᶠ x in 𝓝 x₀, φ x = ψ x) : φ x₀ = ψ x₀ := by
  by_contra h0
  have h1 : ∀ᶠ x in 𝓝 x₀, φ x ≠ ψ x := by
    have h2 := (hφ.prodMk hψ).eventually (isOpen_ne_fun continuous_fst continuous_snd |>.mem_nhds
      (show ((φ x₀, ψ x₀) : Y × Y).1 ≠ ((φ x₀, ψ x₀) : Y × Y).2 from h0))
    exact h2
  exact h (h1.mono fun x hx => hx)

/-- The first derivatives of a smooth map are smooth. -/
theorem contDiffAt_pd {F : Eu m → Eu n} {y : Eu m} (hF : ContDiffAt ℝ ∞ F y) :
    ContDiffAt ℝ ∞ (pd F) y :=
  contDiffAt_pi.2 fun _ => (hF.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

/-- **Two minimal graphs that agree on open sets close to `y₀` agree near `y₀`.** Let `b` be a
smooth field of scalar products on an open set of `ℝ^n`, and let `T : ℝ^n → ℝ^m` be linear. The maps
`F` and `G` are smooth near `y₀`, they satisfy the minimal surface equation, and `T (F y) = y`,
`T (G y) = y`. If every neighbourhood of `y₀` contains a nonempty open set on which `F = G`, then
`F = G` near `y₀`. -/
theorem eventuallyEq_of_minimal_graphs {b : Eu n → Bil n} (T : Eu n →L[ℝ] Eu m) {O : Set (Eu n)}
    (hO : IsOpen O) (hb : ContDiffOn ℝ ∞ b O) (hbs : ∀ z ∈ O, ∀ v w, b z v w = b z w v)
    (hbp : ∀ z ∈ O, ∀ v, v ≠ 0 → 0 < b z v v) {F G : Eu m → Eu n} {y₀ : Eu m}
    (hF : ∀ᶠ y in 𝓝 y₀, ContDiffAt ℝ ∞ F y ∧ F y ∈ O ∧ T (F y) = y ∧ IsMinimalAt b F y)
    (hG : ∀ᶠ y in 𝓝 y₀, ContDiffAt ℝ ∞ G y ∧ G y ∈ O ∧ T (G y) = y ∧ IsMinimalAt b G y)
    (h : ∀ N ∈ 𝓝 y₀, ∃ U ⊆ N, IsOpen U ∧ U.Nonempty ∧ ∀ y ∈ U, F y = G y) : F =ᶠ[𝓝 y₀] G := by
  -- the two maps have the same value and the same derivatives at `y₀`
  have hfr : ∃ᶠ y in 𝓝 y₀, F =ᶠ[𝓝 y] G := by
    rw [frequently_iff]
    intro N hN
    obtain ⟨U, hUN, hU, ⟨y, hy⟩, hFG⟩ := h N hN
    exact ⟨y, hUN hy, by filter_upwards [hU.mem_nhds hy] with z hz using hFG z hz⟩
  have hF0 := hF.self_of_nhds.1
  have hG0 := hG.self_of_nhds.1
  set JF : Eu m → Eu n × (Fin m → Eu n) := fun y => (F y, pd F y) with hJF
  set JG : Eu m → Eu n × (Fin m → Eu n) := fun y => (G y, pd G y) with hJG
  have hJFc : ∀ {y}, ContDiffAt ℝ ∞ F y → ContDiffAt ℝ ∞ JF y := fun h => h.prodMk (contDiffAt_pd h)
  have hJGc : ∀ {y}, ContDiffAt ℝ ∞ G y → ContDiffAt ℝ ∞ JG y := fun h => h.prodMk (contDiffAt_pd h)
  have hJ0 : JF y₀ = JG y₀ := by
    refine eq_of_frequently_eq (hJFc hF0).continuousAt (hJGc hG0).continuousAt
      (hfr.mono fun y hy => ?_)
    have h1 : pd F y = pd G y := by
      funext i
      unfold pd
      rw [hy.fderiv_eq]
    simp only [hJF, hJG, hy.self_of_nhds, h1]
  have hTF : ∀ᶠ y in 𝓝 y₀, ∀ᶠ z in 𝓝 y, T (F z) = z :=
    (hF.mono fun y hy => hy.2.2.1).eventually_nhds
  have hTG : ∀ᶠ y in 𝓝 y₀, ∀ᶠ z in 𝓝 y, T (G z) = z :=
    (hG.mono fun y hy => hy.2.2.1).eventually_nhds
  -- the coefficients of the system are Lipschitz near the common jet
  let α : Eu n × (Fin m → Eu n) → Fin m → Fin m → ℝ := fun q i j => (gramB (b q.1) q.2)⁻¹ i j
  have hcoef : ∀ y, ContDiffAt ℝ ∞ F y → F y ∈ O → (∀ᶠ z in 𝓝 y, T (F z) = z) →
      ContDiffAt ℝ ∞ (graphRhs b T) (JF y) ∧ ContDiffAt ℝ ∞ α (JF y) := by
    intro y h1 h2 h3
    have h4 := contDiffAt_graphRhs T hO hb hbs hbp h2
      (linearIndependent_pd T (graph_derivatives T h1 h3).1)
    exact ⟨h4.1, contDiffAt_pi.2 fun i => contDiffAt_pi.2 fun j => h4.2 i j⟩
  obtain ⟨hQ0, hα0⟩ := hcoef y₀ hF0 hF.self_of_nhds.2.1 hTF.self_of_nhds
  obtain ⟨K, t, ht, hK⟩ := (hQ0.of_le (m := 1) (by exact_mod_cast le_top)).exists_lipschitzOnWith
  obtain ⟨K', t', ht', hK'⟩ :=
    (hα0.of_le (m := 1) (by exact_mod_cast le_top)).exists_lipschitzOnWith
  have hD2 : ContinuousAt (fun y => ‖fderiv ℝ (fderiv ℝ G) y‖) y₀ :=
    ((hG0.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)).continuousAt.norm
  set C₁ : ℝ := ‖fderiv ℝ (fderiv ℝ G) y₀‖ + 1 with hC₁
  have hall : ∀ᶠ y in 𝓝 y₀, (ContDiffAt ℝ ∞ F y ∧ F y ∈ O ∧ T (F y) = y ∧ IsMinimalAt b F y) ∧
      (ContDiffAt ℝ ∞ G y ∧ G y ∈ O ∧ T (G y) = y ∧ IsMinimalAt b G y) ∧
      (∀ᶠ z in 𝓝 y, T (F z) = z) ∧ (∀ᶠ z in 𝓝 y, T (G z) = z) ∧
      JF y ∈ t ∩ t' ∧ JG y ∈ t ∩ t' ∧ ‖fderiv ℝ (fderiv ℝ G) y‖ < C₁ :=
    hF.and (hG.and (hTF.and (hTG.and
      (((hJFc hF0).continuousAt.eventually_mem (inter_mem ht ht')).and
        (((hJGc hG0).continuousAt.eventually_mem (by rw [← hJ0]; exact inter_mem ht ht')).and
          (hD2.eventually_lt_const (lt_add_one _)))))))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hall
  set w : Eu m → Eu n := fun y => F y - G y with hw
  have hwc : ∀ y ∈ Metric.ball y₀ r, ContDiffAt ℝ ∞ w y := fun y hy =>
    (hball y hy).1.1.sub (hball y hy).2.1.1
  have hdw : ∀ y ∈ Metric.ball y₀ r, fderiv ℝ w y = fderiv ℝ F y - fderiv ℝ G y := fun y hy =>
    fderiv_fun_sub ((hball y hy).1.1.differentiableAt (by simp))
      ((hball y hy).2.1.1.differentiableAt (by simp))
  have hddw : ∀ y ∈ Metric.ball y₀ r, fderiv ℝ (fderiv ℝ w) y =
      fderiv ℝ (fderiv ℝ F) y - fderiv ℝ (fderiv ℝ G) y := by
    intro y hy
    have h1 : fderiv ℝ w =ᶠ[𝓝 y] fun z => fderiv ℝ F z - fderiv ℝ G z := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz using hdw z hz
    rw [h1.fderiv_eq]
    exact fderiv_fun_sub
      (((hball y hy).1.1.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp))
      (((hball y hy).2.1.1.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp))
  have hpos : ∀ y ∈ Metric.ball y₀ r, (gramB (b (F y)) (pd F y)).PosDef := fun y hy =>
    posDef_gramB (hbs _ (hball y hy).1.2.1) (hbp _ (hball y hy).1.2.1)
      (linearIndependent_pd T (graph_derivatives T (hball y hy).1.1 (hball y hy).2.2.1).1)
  obtain ⟨U, hUN, hU, hUne, hFG⟩ := h _ (Metric.ball_mem_nhds y₀ hr)
  have hzero := unique_continuation (Ω := Metric.ball y₀ r) (O := U) (w := w)
    (a := fun y => α (JF y)) (C := K + m * (m * (K' * C₁)))
    Metric.isOpen_ball (convex_ball y₀ r).isPreconnected
    (fun y hy => (((hcoef y (hball y hy).1.1 (hball y hy).1.2.1 (hball y hy).2.2.1).2).comp y
      (hJFc (hball y hy).1.1)).contDiffWithinAt)
    (fun y hy i j => by
      have h1 := (hpos y hy).inv.isHermitian.apply i j
      simpa using h1.symm)
    (fun y hy ξ hξ => by
      have h1 := (hpos y hy).inv.dotProduct_mulVec_pos hξ
      rw [star_trivial, ← sum_sum_eq_dotProduct] at h1
      exact h1)
    (fun y hy => (hwc y hy).contDiffWithinAt)
    (fun y hy => by
      obtain ⟨⟨hF1, hF2, -, hF4⟩, ⟨hG1, hG2, -, hG4⟩, hF3, hG3, hFt, hGt, hC⟩ := hball y hy
      have e1 := graph_system T (hbs _ hF2) (hbp _ hF2) hF1 hF3 hF4
      have e2 := graph_system T (hbs _ hG2) (hbp _ hG2) hG1 hG3 hG4
      have hJ : ‖JF y - JG y‖ ≤ ‖w y‖ + ‖fderiv ℝ w y‖ := by
        refine max_le (le_add_of_nonneg_right (norm_nonneg _)) ?_
        refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
        have h1 : pd F y i - pd G y i = fderiv ℝ w y (stdE i) := by
          rw [hdw y hy]; rfl
        change ‖pd F y i - pd G y i‖ ≤ _
        rw [h1]
        refine ((fderiv ℝ w y).le_opNorm _).trans ?_
        simp [stdE]
      have hQ : ‖graphRhs b T (JF y) - graphRhs b T (JG y)‖ ≤ K * ‖JF y - JG y‖ := by
        simpa [dist_eq_norm] using hK.dist_le_mul _ hFt.1 _ hGt.1
      have hA : ∀ i j, |α (JG y) i j - α (JF y) i j| ≤ K' * ‖JF y - JG y‖ := by
        intro i j
        have h1 : ‖α (JG y) - α (JF y)‖ ≤ K' * ‖JF y - JG y‖ := by
          rw [norm_sub_rev]
          simpa [dist_eq_norm] using hK'.dist_le_mul _ hFt.2 _ hGt.2
        exact ((norm_le_pi_norm ((α (JG y) - α (JF y)) i) j).trans
          (norm_le_pi_norm (α (JG y) - α (JF y)) i)).trans h1
      have hsum : ∑ i, ∑ j, α (JF y) i j • fderiv ℝ (fderiv ℝ w) y
          (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) =
          (graphRhs b T (JF y) - graphRhs b T (JG y)) +
            ∑ i, ∑ j, (α (JG y) i j - α (JF y) i j) •
              fderiv ℝ (fderiv ℝ G) y (stdE i) (stdE j) := by
        rw [← e1, ← e2, hddw y hy, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        change α (JF y) i j • (fderiv ℝ (fderiv ℝ F) y (stdE i) (stdE j) -
          fderiv ℝ (fderiv ℝ G) y (stdE i) (stdE j)) =
          α (JF y) i j • fderiv ℝ (fderiv ℝ F) y (stdE i) (stdE j) -
            α (JG y) i j • fderiv ℝ (fderiv ℝ G) y (stdE i) (stdE j) + _
        rw [smul_sub, sub_smul]
        abel
      have hD : ∀ i j : Fin m, ‖fderiv ℝ (fderiv ℝ G) y (stdE i) (stdE j)‖ ≤ C₁ := by
        intro i j
        have h1 := (fderiv ℝ (fderiv ℝ G) y).le_opNorm₂ (stdE i) (stdE j)
        have h2 : ‖(stdE i : Eu m)‖ = 1 := by simp [stdE]
        have h3 : ‖(stdE j : Eu m)‖ = 1 := by simp [stdE]
        rw [h2, h3, mul_one, mul_one] at h1
        exact h1.trans hC.le
      set δ := ‖JF y - JG y‖ with hδ
      have hC₁0 : 0 ≤ C₁ := by positivity
      have hterm : ∀ i j : Fin m, ‖(α (JG y) i j - α (JF y) i j) •
          fderiv ℝ (fderiv ℝ G) y (stdE i) (stdE j)‖ ≤ K' * δ * C₁ := fun i j => by
        rw [norm_smul]
        exact mul_le_mul (hA i j) (hD i j) (norm_nonneg _) (by positivity)
      have hS : ‖∑ i, ∑ j, (α (JG y) i j - α (JF y) i j) •
          fderiv ℝ (fderiv ℝ G) y (stdE i) (stdE j)‖ ≤ m * (m * (K' * δ * C₁)) := by
        refine (norm_sum_le _ _).trans ?_
        refine (Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun j _ => hterm i j)).trans ?_
        simp
      rw [hsum]
      calc _ ≤ K * δ + m * (m * (K' * δ * C₁)) := (norm_add_le _ _).trans (add_le_add hQ hS)
        _ = (K + m * (m * (K' * C₁))) * δ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hJ (by positivity))
  have h1 := hzero hU hUne hUN fun y hy => by simp only [hw, hFG y hy, sub_self]
  filter_upwards [Metric.ball_mem_nhds y₀ hr] with y hy
  exact sub_eq_zero.1 (h1 y hy)

end DistinctAreas
