/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Network.Energy
public import DistinctAreas.Geometry.AmbientSmooth
public import DistinctAreas.Geometry.AmbientPos
public import DistinctAreas.Analysis.Reduction
public import DistinctAreas.Analysis.Proper
public import DistinctAreas.Main.Assembly

/-!
# Local models for geodesic nets

For a fixed combinatorial type the critical points of the energy of nets give local models.
Countably many of them contain all critical points for all metrics.
-/

@[expose] public section

open scoped Manifold ContDiff Topology
open MeasureTheory Set Filter Metric ContinuousLinearMap

namespace DistinctAreas

instance firstCountable_symTensor {n : ℕ} {M : ClosedManifold n} :
    FirstCountableTopology (SymTensor n M) :=
  @TopologicalSpace.SecondCountableTopology.to_firstCountableTopology _ _ secondCountable_symTensor

instance regularSpace_symTensor {n : ℕ} {M : ClosedManifold n} : RegularSpace (SymTensor n M) :=
  @IsTopologicalAddGroup.regularSpace _ _ _ isTopologicalAddGroup_symTensor

variable {n : ℕ} {M : ClosedManifold n} (A : Ambient M) (T : NetType)

/-- The nets of the type `T` in the Euclidean space of the embedding. -/
abbrev Nets : Type := NetSpace T (Eu A.N)

variable {T}

/-- The gradient of the energy of a net for the metric `g`. -/
noncomputable def metricGrad (g : SymTensor n M) (u : Nets A T) : Nets A T →L[ℝ] ℝ :=
  netGrad (A.metric g) u

section Paths

variable {A} {γ : ℝ → SymTensor n M}

/-- The field of a smooth path of metrics is smooth in the time and the point together. -/
theorem contDiff_metric (hγ : IsSmoothPath γ) :
    ContDiff ℝ ∞ fun p : ℝ × Eu A.N => A.metric (γ p.1) p.2 :=
  (A.contDiff_tensor hγ).add (A.contDiff_normal.comp contDiff_snd)

theorem contDiff_tensor_const (k : SymTensor n M) : ContDiff ℝ ∞ (A.tensor k) := by
  have h1 : IsSmoothPath fun t : ℝ => k + t • (0 : SymTensor n M) := isSmoothPath_line k 0
  have h2 := (A.contDiff_tensor h1).comp (contDiff_prodMk_right (𝕜 := ℝ) (n := ∞) (0 : ℝ))
  simpa [Function.comp_def] using h2

/-- Along a smooth path of metrics the gradient of the energy at the time `t` is the gradient for
the metric at this time. -/
theorem uGrad_metric (hγ : IsSmoothPath γ) (p : ℝ × Nets A T) :
    uGrad (pathNetEnergy T (contDiff_metric (A := A) hγ)) p = metricGrad A (γ p.1) p.2 :=
  uGrad_pathNetEnergy _ p

/-- The part of the energy that a tensor gives is continuous in the time and the net along a smooth
path of tensors. -/
theorem continuous_netForm_path (hγ : IsSmoothPath γ) :
    Continuous fun p : ℝ × Nets A T => netForm (A.tensor (γ p.1)) p.2 := by
  have h1 := (contDiff_formField (T := T) (A.contDiff_tensor hγ)).continuous
  have h2 : Continuous fun p : ℝ × Nets A T => formField T (A.contDiff_tensor hγ)
      (p.1, NetSpace.base p.2) := h1.comp (by fun_prop)
  have h3 : Continuous fun p : ℝ × Nets A T => quadForm (edgeMeasure T.r)
      (formField T (A.contDiff_tensor hγ) (p.1, NetSpace.base p.2)) (NetSpace.vel p.2)
      (NetSpace.vel p.2) := by
    have h4 : Continuous fun p : ℝ × Nets A T => quadForm (edgeMeasure T.r)
        (formField T (A.contDiff_tensor hγ) (p.1, NetSpace.base p.2)) :=
      (quadForm (edgeMeasure T.r)).continuous.comp h2
    have h5 : Continuous fun p : ℝ × Nets A T => NetSpace.vel p.2 := by fun_prop
    exact (h4.clm_apply h5).clm_apply h5
  refine h3.congr fun p => ?_
  exact quadForm_formField (A.contDiff_tensor hγ) p

end Paths

/-- A real function of a tensor and a further variable is continuous if it is continuous along all
smooth paths of tensors. -/
theorem continuous_of_paths {U : Type*} [TopologicalSpace U] [FirstCountableTopology U]
    {F : SymTensor n M × U → ℝ}
    (hF : ∀ γ : ℝ → SymTensor n M, IsSmoothPath γ → Continuous fun p : ℝ × U => F (γ p.1, p.2)) :
    Continuous F := by
  have h0 : FirstCountableTopology (SymTensor n M × U) := inferInstance
  rw [continuous_iff_seqContinuous]
  intro x a hx
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  have h1 : Tendsto (fun j => (x (ns j)).1) atTop (𝓝 a.1) :=
    (continuous_fst.tendsto a).comp (hx.comp hns)
  have h2 : Tendsto (fun j => (x (ns j)).2) atTop (𝓝 a.2) :=
    (continuous_snd.tendsto a).comp (hx.comp hns)
  obtain ⟨ν, hν⟩ := exists_smoothPath h1
  let φ : ℕ → ℕ := fun j => max (ν j) j
  obtain ⟨γ, hγ, hγ1, hγ0⟩ := hν φ fun j => le_max_left _ _
  have hφ : Tendsto φ atTop atTop := tendsto_atTop_mono (fun j => le_max_right _ _) tendsto_id
  refine ⟨φ, ?_⟩
  have h3 : Tendsto (fun j : ℕ => ((1 / 2 : ℝ) ^ j, (x (ns (φ j))).2)) atTop (𝓝 (0, a.2)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).prodMk_nhds (h2.comp hφ)
  have h4 := ((hF γ hγ).tendsto (0, a.2)).comp h3
  have h5 : F (γ 0, a.2) = F a := by rw [hγ0]
  simp only [Function.comp_def, hγ1] at h4
  rw [h5] at h4
  exact h4

/-- The part of the energy that a tensor gives depends continuously on the tensor and the net. -/
theorem continuous_netForm_tensor :
    Continuous fun p : SymTensor n M × Nets A T => netForm (A.tensor p.1) p.2 :=
  continuous_of_paths fun _ hγ => continuous_netForm_path hγ

/-- The energy depends continuously on the metric and the net. -/
theorem continuous_metricEnergy :
    Continuous fun p : SymTensor n M × Nets A T => netEnergy (A.metric p.1) p.2 :=
  continuous_of_paths fun γ hγ => by
    refine (contDiff_pathNetEnergy (T := T) (contDiff_metric (A := A) hγ)).continuous.congr
      fun p => ?_
    exact pathNetEnergy_eq _ p

/-- The gradient of the energy is regular near every net, in the sense of `Analysis/Proper`. -/
theorem isRegularNear_metricGrad (u₀ : Nets A T) :
    IsRegularNear (fun g : SymTensor n M => metricGrad A g) univ u₀ 1 := by
  intro g _ s hs
  obtain ⟨ν, hν⟩ := exists_smoothPath hs
  let φ : ℕ → ℕ := fun j => (∑ i ∈ Finset.range (j + 1), ν i) + j
  have hφν : ∀ j, ν j ≤ φ j := fun j =>
    (Finset.single_le_sum (f := ν) (fun _ _ => Nat.zero_le _) (Finset.self_mem_range_succ j)).trans
      (Nat.le_add_right _ _)
  have hφ : StrictMono φ := strictMono_nat_of_lt_succ fun j => by
    change (∑ i ∈ Finset.range (j + 1), ν i) + j < (∑ i ∈ Finset.range (j + 1 + 1), ν i) + (j + 1)
    rw [Finset.sum_range_succ _ (j + 1)]
    omega
  obtain ⟨γ, hγ, hγ1, hγ0⟩ := hν φ hφν
  let E := pathNetEnergy T (contDiff_metric (A := A) hγ)
  have hE : ContDiff ℝ ∞ E := contDiff_pathNetEnergy _
  have hgrad : ∀ p, uGrad E p = metricGrad A (γ p.1) p.2 := uGrad_metric hγ
  obtain ⟨C, hC, -, h2⟩ := blip_uGrad (c1lip_pathNetEnergy (T := T) (contDiff_metric (A := A) hγ)
    (max 1 (‖u₀‖ + 1)))
  have hmem : ∀ a ∈ ball (0 : ℝ) 1, ∀ u ∈ ball u₀ 1, ((a, u) : ℝ × Nets A T) ∈
      closedBall (0 : ℝ × Nets A T) (max 1 (‖u₀‖ + 1)) := by
    intro a ha u hu
    rw [mem_closedBall, dist_zero_right]
    have h3 : ‖a‖ < 1 := by simpa using ha
    have h4 : ‖u‖ ≤ ‖u₀‖ + 1 := by
      have h5 : ‖u - u₀‖ < 1 := by simpa [dist_eq_norm] using hu
      calc ‖u‖ = ‖u₀ + (u - u₀)‖ := by congr 1; abel
        _ ≤ ‖u₀‖ + ‖u - u₀‖ := norm_add_le _ _
        _ ≤ _ := by linarith
    exact max_le (h3.le.trans (le_max_left _ _)) (h4.trans (le_max_right _ _))
  exact ⟨{
    sub := φ
    sub_strictMono := hφ
    time := fun j => (1 / 2 : ℝ) ^ j
    time_tendsto := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    lift := uGrad E
    lift_time := fun j u _ => by rw [hgrad, hγ1]
    lift_zero := fun u _ => by rw [hgrad, hγ0]
    eps := 1
    eps_pos := one_pos
    contDiffOn := ((contDiff_uGrad hE).of_le (by simp)).contDiffOn
    lip := C
    lipschitz := fun a ha b hb u hu => by
      refine (h2 _ (hmem a ha u hu) _ (hmem b hb u hu)).trans ?_
      have h6 : ‖((a, u) : ℝ × Nets A T) - (b, u)‖ = |a - b| := by simp [Prod.norm_def]
      rw [h6] }⟩

/-- The derivative of the gradient at a net is a Fredholm operator. -/
theorem isFredholm_metricGrad {γ : ℝ → SymTensor n M} (hγ : IsSmoothPath γ) {t : ℝ}
    (ht : γ t ∈ Met n M) (u : Nets A T) :
    (fderiv ℝ (uGrad (pathNetEnergy T (contDiff_metric (A := A) hγ))) (t, u) ∘L
      inr ℝ ℝ (Nets A T)).IsFredholm := by
  obtain ⟨c, hc, hpos⟩ := A.exists_metric_pos ht
  exact isFredholm_netGrad _ (t, u) (fun x a b => A.bil_metric_symm _ _ _ _) hc fun x a => hpos x a

/-- Along a smooth path of metrics the critical nets near a critical net are given by the critical
points of a smooth function of finitely many parameters. -/
theorem exists_net_chart {γ γ' : ℝ → SymTensor n M} (hγ : HasPathDeriv γ γ') {t₀ : ℝ}
    (ht₀ : γ t₀ ∈ Met n M) {u : Nets A T} (hu : metricGrad A (γ t₀) u = 0) :
    ∃ C : SmoothChart, ∀ᶠ p in 𝓝 (t₀, u), metricGrad A (γ p.1) p.2 = 0 →
      C.Represents p.1 (netEnergy (A.metric (γ p.1)) p.2) (netForm (A.tensor (γ' p.1)) p.2) := by
  let E := pathNetEnergy T (contDiff_metric (A := A) hγ.smooth)
  have hE : ContDiff ℝ ∞ E := contDiff_pathNetEnergy _
  have hgrad : ∀ p, uGrad E p = metricGrad A (γ p.1) p.2 := uGrad_metric hγ.smooth
  obtain ⟨q, W, L, hW, hL, hrep⟩ := exists_finite_reduction E (uGrad E)
    (ContinuousLinearMap.id ℝ (Nets A T →L[ℝ] ℝ)) isOpen_univ hE.contDiffOn
    (contDiff_uGrad hE).contDiffOn (fun p _ v => rfl) (mem_univ (t₀, u))
    ((hgrad _).trans hu) (isFredholm_metricGrad A hγ.smooth ht₀ u)
  refine ⟨⟨q, W, L, hW, hL⟩, ?_⟩
  filter_upwards [hrep] with p hp hpz
  obtain ⟨x, h1, h2, h3, h4⟩ := hp ((hgrad p).trans hpz)
  refine ⟨x, h1, h2.trans (pathNetEnergy_eq _ p), h3, h4.trans ?_⟩
  refine fderiv_pathNetEnergy_time (T := T) (contDiff_metric (A := A) hγ.smooth)
    (Γ' := fun x => A.tensor (γ' x.1) x.2) (fun t c => ?_) p
  exact (A.hasDerivAt_tensor hγ t c).add_const (A.normal c)

theorem tendsto_of_continuous_pair {P U : Type*} [TopologicalSpace P] [TopologicalSpace U]
    {F : P × U → ℝ} (hF : Continuous F) {s : ℕ → P} {g : P} {u : ℕ → U} {v : U}
    (hs : Tendsto s atTop (𝓝 g)) (hu : Tendsto u atTop (𝓝 v)) :
    Tendsto (fun j => F (s j, u j)) atTop (𝓝 (F (g, v))) :=
  (hF.tendsto (g, v)).comp (hs.prodMk_nhds hu)

/-- The energy and its derivative converge along convergent sequences of metrics, tensors and
nets. -/
theorem tendsto_net {s : ℕ → SymTensor n M} {g : SymTensor n M} {u : ℕ → Nets A T} {v : Nets A T}
    (hs : Tendsto s atTop (𝓝 g)) (hu : Tendsto u atTop (𝓝 v)) :
    Tendsto (fun j => netEnergy (A.metric (s j)) (u j)) atTop (𝓝 (netEnergy (A.metric g) v)) ∧
      Tendsto (fun j => netForm (A.tensor (s j)) (u j)) atTop (𝓝 (netForm (A.tensor g) v)) :=
  ⟨tendsto_of_continuous_pair (continuous_metricEnergy A) hs hu,
    tendsto_of_continuous_pair (continuous_netForm_tensor A) hs hu⟩

/-- The critical nets in a small ball have a compactness property. -/
theorem exists_net_proper {g₀ : SymTensor n M} (hg₀ : g₀ ∈ Met n M) (u₀ : Nets A T) :
    ∃ B ∈ 𝓝 g₀, ∃ r, 0 < r ∧ ∀ g ∈ B, ∀ s : ℕ → SymTensor n M, (∀ j, s j ∈ B) →
      Tendsto s atTop (𝓝 g) → ∀ u : ℕ → Nets A T, (∀ j, u j ∈ closedBall u₀ r) →
      (∀ j, metricGrad A (s j) (u j) = 0) →
      ∃ (φ : ℕ → ℕ) (v : Nets A T), StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 v) ∧
        v ∈ closedBall u₀ r ∧ metricGrad A g v = 0 := by
  have hγ₀ : IsSmoothPath fun t : ℝ => g₀ + t • (0 : SymTensor n M) := isSmoothPath_line g₀ 0
  let E₀ := pathNetEnergy T (contDiff_metric (A := A) hγ₀)
  have hE₀ : ContDiff ℝ ∞ E₀ := contDiff_pathNetEnergy _
  let J := fderiv ℝ (uGrad E₀) (0, u₀) ∘L inr ℝ ℝ (Nets A T)
  have hJ : HasFDerivAt (metricGrad A g₀) J u₀ := by
    have h1 : HasFDerivAt (fun u => uGrad E₀ (0, u)) J u₀ :=
      ((contDiff_uGrad hE₀).differentiable (by simp) (0, u₀)).hasFDerivAt.comp u₀
        (hasFDerivAt_prodMk_right (0 : ℝ) u₀)
    refine h1.congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)
    have h2 := uGrad_metric (A := A) hγ₀ (0, u)
    simpa using h2.symm
  have hfred : J.IsFredholm := isFredholm_metricGrad A hγ₀ (t := 0) (by simpa using hg₀) u₀
  obtain ⟨B, hB, r, hr, -, h⟩ := exists_proper_neighbourhood one_pos univ_mem
    (isRegularNear_metricGrad A u₀) hJ hfred
  exact ⟨B, hB, r, hr, h⟩

/-- The local model of nets on a closed set of metrics and a closed ball of nets. -/
noncomputable def netModel (B : Set (SymTensor n M)) (hB : IsClosed B) (u₀ : Nets A T) (r : ℝ)
    (h : ∀ g ∈ B, ∀ s : ℕ → SymTensor n M, (∀ j, s j ∈ B) →
      Tendsto s atTop (𝓝 g) → ∀ u : ℕ → Nets A T, (∀ j, u j ∈ closedBall u₀ r) →
      (∀ j, metricGrad A (s j) (u j) = 0) →
      ∃ (φ : ℕ → ℕ) (v : Nets A T), StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 v) ∧
        v ∈ closedBall u₀ r ∧ metricGrad A g v = 0) : Model M where
  U := Nets A T
  domain := B ∩ Met n M
  domain_closed := ⟨B, hB, rfl⟩
  zeros := fun g => {u | u ∈ closedBall u₀ r ∧ metricGrad A g u = 0}
  value := fun g u => netEnergy (A.metric g) u
  deriv := fun _ k u => netForm (A.tensor k) u
  compact := by
    intro s g hs hsd hg u hu
    obtain ⟨φ, v, hφ, hv, hvb, hvz⟩ := h g hg.1 s (fun j => (hsd j).1) hs u
      (fun j => (hu j).1) fun j => (hu j).2
    exact ⟨φ, v, hφ, hv, ⟨hvb, hvz⟩, (tendsto_net A (hs.comp hφ.tendsto_atTop) hv).1,
      fun k k₀ hk => (tendsto_net A (hk.comp hφ.tendsto_atTop) hv).2⟩
  chart := by
    intro γ γ' hγ t₀ ht₀ u hu
    obtain ⟨C, hC⟩ := exists_net_chart A hγ ht₀.2 hu.2
    exact ⟨C, hC.mono fun p hp _ hpz => hp hpz.2⟩

/-- **Countably many models contain all critical nets of all metrics.** -/
theorem exists_net_models (T : NetType) :
    ∃ 𝓜 : ℕ → Model M, ∀ g ∈ Met n M, ∀ u : Nets A T, metricGrad A g u = 0 →
      ∃ j, (𝓜 j).Realizes g (netEnergy (A.metric g) u) fun k => netForm (A.tensor k) u := by
  classical
  have h0 : ∀ p : Met n M × Nets A T, ∃ B, B ∈ 𝓝 (p.1 : SymTensor n M) ∧ ∃ r, 0 < r ∧
      ∃ 𝓜 : Model M, ∀ g ∈ B ∩ Met n M, ∀ u ∈ closedBall p.2 r, metricGrad A g u = 0 →
        𝓜.Realizes g (netEnergy (A.metric g) u) fun k => netForm (A.tensor k) u := by
    intro p
    obtain ⟨B₀, hB₀, r, hr, h⟩ := exists_net_proper A p.1.2 p.2
    obtain ⟨B, hB, hBc, hBB⟩ := exists_mem_nhds_isClosed_subset hB₀
    refine ⟨B, hB, r, hr,
      netModel A B hBc p.2 r fun g hg s hs => h g (hBB hg) s fun j => hBB (hs j),
      fun g hg u hu hz => ⟨hg, u, ⟨hu, hz⟩, rfl, fun k => rfl⟩⟩
  choose B hB r hr 𝓜 h𝓜 using h0
  obtain ⟨S, hS, hcov⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun p : Met n M × Nets A T => interior (B p) ×ˢ ball p.2 (r p))
    fun p => isOpen_interior.prod isOpen_ball
  rcases (Met n M).eq_empty_or_nonempty with hZ | ⟨g₀, hg₀⟩
  · refine ⟨fun _ => netModel A ∅ isClosed_empty (0 : Nets A T) 0 fun g hg => hg.elim,
      fun g hg => ?_⟩
    rw [hZ] at hg
    exact hg.elim
  · obtain ⟨f, hf⟩ := (hS.insert (⟨g₀, hg₀⟩, 0)).exists_eq_range (insert_nonempty _ _)
    refine ⟨fun j => 𝓜 (f j), fun g hg u hu => ?_⟩
    have h1 : ((g, u) : SymTensor n M × Nets A T) ∈
        ⋃ p ∈ S, interior (B p) ×ˢ ball p.2 (r p) := by
      rw [hcov]
      exact mem_iUnion.2 ⟨(⟨g, hg⟩, u), mem_interior_iff_mem_nhds.2 (hB (⟨g, hg⟩, u)),
        mem_ball_self (hr (⟨g, hg⟩, u))⟩
    obtain ⟨p, hpS, hp⟩ := mem_iUnion₂.1 h1
    have h2 : p ∈ range f := hf ▸ mem_insert_of_mem _ hpS
    obtain ⟨j, rfl⟩ := h2
    exact ⟨j, h𝓜 (f j) g ⟨interior_subset hp.1, hg⟩ u (ball_subset_closedBall hp.2) hu⟩

end DistinctAreas
