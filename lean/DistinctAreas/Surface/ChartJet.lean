/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Surface.Divergence
public import DistinctAreas.Surface.GraphEnergy

/-!
# Jets of functions that are not smooth, in charts

An element `u` of the space of jets is a limit of jets of smooth functions. Its first component is a
function `u₀` that is `C²` in every chart, and the other components are the derivatives of `u₀`. If
`u₀` is smooth, then `u` is the jet of `u₀`.
-/

@[expose] public section

open scoped Manifold ContDiff Topology
open MeasureTheory Set Filter Metric

namespace DistinctAreas

namespace Ambient

variable {m : ℕ} {S : ClosedManifold m} (B : Ambient S) {W : Type} [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- The embedding of `S` in the chart at `p`. -/
noncomputable def chartE (p : S) (y : Eu m) : Eu B.N := B.e.1 ((chartAt (Eu m) p).symm y)

theorem contDiffOn_chartE (p : S) : ContDiffOn ℝ ∞ (B.chartE p) (chartAt (Eu m) p).target :=
  fun _ hy => (contDiffAt_comp_chart_symm S B.e.2.1 p hy).contDiffWithinAt

/-- The derivatives `X_a φ` in a chart, for a function that is differentiable in the chart. -/
theorem D_chart_of_differentiableAt {φ : S → W} (p : S) {y : Eu m}
    (hy : y ∈ (chartAt (Eu m) p).target)
    (hφ : DifferentiableAt ℝ (fun y => φ ((chartAt (Eu m) p).symm y)) y) (a : Fin B.N) :
    B.D φ ((chartAt (Eu m) p).symm y) a =
      fderiv ℝ (fun y => φ ((chartAt (Eu m) p).symm y)) y (B.chartX p a y) := by
  set x := (chartAt (Eu m) p).symm y with hx
  have hxs : x ∈ (chartAt (Eu m) p).source := (chartAt (Eu m) p).map_target hy
  have hxy : chartAt (Eu m) p x = y := (chartAt (Eu m) p).right_inv hy
  have h1 := (B.contDiffAt_chart_ρ p hxs).differentiableAt (by simp)
  have h2 : DifferentiableAt ℝ (φ ∘ (chartAt (Eu m) p).symm)
      ((chartAt (Eu m) p ∘ B.ρ) (B.e.1 x)) := by
    rw [Function.comp_apply, B.retract, hxy]
    exact hφ
  have hρ : ContinuousAt B.ρ (B.e.1 x) :=
    (B.smooth.contMDiffAt (B.isOpen.mem_nhds (B.mem_O x))).continuousAt
  have h3 : φ ∘ B.ρ =ᶠ[𝓝 (B.e.1 x)]
      (φ ∘ (chartAt (Eu m) p).symm) ∘ (chartAt (Eu m) p ∘ B.ρ) := by
    have h4 : ∀ᶠ z in 𝓝 (B.e.1 x), B.ρ z ∈ (chartAt (Eu m) p).source :=
      hρ.eventually ((chartAt (Eu m) p).open_source.mem_nhds (by rwa [B.retract]))
    filter_upwards [h4] with z hz
    simp [(chartAt (Eu m) p).left_inv hz]
  have h5 := fderiv_comp (B.e.1 x) h2 h1
  have h6 : B.D φ x a = fderiv ℝ (φ ∘ B.ρ) (B.e.1 x) (EuclideanSpace.single a (1 : ℝ)) := rfl
  rw [h6, h3.fderiv_eq, h5, Function.comp_apply, B.retract, hxy]
  rfl

/-- The derivative in the chart as a linear combination of the derivatives `X_a φ`. -/
noncomputable def chartDer (p : S) (y : Eu m) (C : Fin B.N → W) : Eu m →L[ℝ] W :=
  ∑ a, ((EuclideanSpace.proj a : Eu B.N →L[ℝ] ℝ) ∘L fderiv ℝ (B.chartE p) y).smulRight (C a)

/-- The formula for the derivative in the chart. -/
theorem chartDer_apply (p : S) (y : Eu m) (C : Fin B.N → W) (v : Eu m) :
    B.chartDer p y C v = ∑ a, fderiv ℝ (B.chartE p) y v a • C a := by
  simp [chartDer, _root_.sum_apply]

theorem chartDer_sub (p : S) (y : Eu m) (C C' : Fin B.N → W) :
    B.chartDer p y C - B.chartDer p y C' = B.chartDer p y (C - C') := by
  ext v
  simp only [_root_.sub_apply, chartDer_apply, ← Finset.sum_sub_distrib, Pi.sub_apply, smul_sub]

/-- The derivative in the chart is bounded by the derivatives `X_a φ`. -/
theorem norm_chartDer_le (p : S) (y : Eu m) (C : Fin B.N → W) :
    ‖B.chartDer p y C‖ ≤ ((B.N : ℝ) * ‖fderiv ℝ (B.chartE p) y‖) * ‖C‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [chartDer_apply]
  have h1 : ∀ a, ‖fderiv ℝ (B.chartE p) y v a • C a‖ ≤ ‖fderiv ℝ (B.chartE p) y‖ * ‖v‖ * ‖C‖ := by
    intro a
    rw [norm_smul]
    exact mul_le_mul ((PiLp.norm_apply_le _ a).trans (ContinuousLinearMap.le_opNorm _ _))
      (norm_le_pi_norm C a) (norm_nonneg _) (by positivity)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun a _ => h1 a).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact le_of_eq (by ring)

/-- The derivative of a smooth function in a chart. -/
theorem hasFDerivAt_chart (φ : Smth S W) (p : S) {y : Eu m} (hy : y ∈ (chartAt (Eu m) p).target) :
    HasFDerivAt (fun y => φ ((chartAt (Eu m) p).symm y))
      (B.chartDer p y (B.D φ ((chartAt (Eu m) p).symm y))) y := by
  have h1 := (B.differentiableAt_comp_retraction φ ((chartAt (Eu m) p).symm y)).hasFDerivAt
  have h2 : HasFDerivAt (B.chartE p) (fderiv ℝ (B.chartE p) y) y :=
    ((B.contDiffOn_chartE p).contDiffAt
      ((chartAt (Eu m) p).open_target.mem_nhds hy)).differentiableAt (by simp) |>.hasFDerivAt
  have h3 := HasFDerivAt.comp (g := φ ∘ B.ρ) (f := B.chartE p) y h1 h2
  have h4 : (φ ∘ B.ρ) ∘ B.chartE p = fun y => φ ((chartAt (Eu m) p).symm y) := by
    funext z
    simp [chartE, B.retract]
  rw [h4] at h3
  refine h3.congr_fderiv ?_
  ext v
  rw [chartDer_apply]
  exact AreaAux.map_sum_single (fderiv ℝ (φ ∘ B.ρ) (B.e.1 ((chartAt (Eu m) p).symm y))) _

section Limits

variable {h : ℕ → Smth S W} {h₀ : S → W} {h₁ : S → Fin B.N → W}

/-- If smooth functions converge and their derivatives converge uniformly, then the limit is
differentiable in every chart. -/
theorem hasFDerivAt_chart_of_limit (H0 : ∀ x, Tendsto (fun j => h j x) atTop (𝓝 (h₀ x)))
    (H1 : TendstoUniformly (fun j x => B.D (h j) x) h₁ atTop) (p : S) {y : Eu m}
    (hy : y ∈ (chartAt (Eu m) p).target) :
    HasFDerivAt (fun y => h₀ ((chartAt (Eu m) p).symm y))
      (B.chartDer p y (h₁ ((chartAt (Eu m) p).symm y))) y := by
  refine hasFDerivAt_of_tendstoLocallyUniformlyOn (l := atTop)
    (f := fun j y => h j ((chartAt (Eu m) p).symm y))
    (f' := fun j y => B.chartDer p y (B.D (h j) ((chartAt (Eu m) p).symm y)))
    (g' := fun y => B.chartDer p y (h₁ ((chartAt (Eu m) p).symm y)))
    (chartAt (Eu m) p).open_target ?_ (fun j z hz => B.hasFDerivAt_chart (h j) p hz)
    (fun z _ => H0 _) hy
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε z hz
  have hc : ContinuousAt (fun y => (B.N : ℝ) * ‖fderiv ℝ (B.chartE p) y‖) z :=
    continuousAt_const.mul (((B.contDiffOn_chartE p).continuousOn_fderiv_of_isOpen
      (chartAt (Eu m) p).open_target (by simp)).continuousAt
        ((chartAt (Eu m) p).open_target.mem_nhds hz)).norm
  set C := (B.N : ℝ) * ‖fderiv ℝ (B.chartE p) z‖ + 1 with hC
  have hC0 : 0 < C := by positivity
  refine ⟨_, mem_nhdsWithin_of_mem_nhds (hc.eventually (gt_mem_nhds (lt_add_one _))), ?_⟩
  filter_upwards [Metric.tendstoUniformly_iff.1 H1 (ε / C) (by positivity)] with j hj w hw
  have hw' : (B.N : ℝ) * ‖fderiv ℝ (B.chartE p) w‖ < C := hw
  have h2 := hj ((chartAt (Eu m) p).symm w)
  rw [dist_eq_norm] at h2 ⊢
  rw [chartDer_sub]
  refine (B.norm_chartDer_le _ _ _).trans_lt ?_
  calc _ ≤ C * ‖h₁ ((chartAt (Eu m) p).symm w) - B.D (h j) ((chartAt (Eu m) p).symm w)‖ := by
        gcongr
    _ < C * (ε / C) := by gcongr
    _ = ε := by field_simp

/-- The limit of the derivatives consists of the derivatives of the limit. -/
theorem D_eq_of_limit (H0 : ∀ x, Tendsto (fun j => h j x) atTop (𝓝 (h₀ x)))
    (H1 : TendstoUniformly (fun j x => B.D (h j) x) h₁ atTop) (x : S) : B.D h₀ x = h₁ x := by
  funext a
  set p := x
  set y := chartAt (Eu m) p x with hy'
  have hy : y ∈ (chartAt (Eu m) p).target := mem_chart_target _ x
  have hx : (chartAt (Eu m) p).symm y = x := (chartAt (Eu m) p).left_inv (mem_chart_source _ x)
  have h2 := B.hasFDerivAt_chart_of_limit H0 H1 p hy
  have h3 := B.D_chart_of_differentiableAt p hy h2.differentiableAt a
  rw [h2.fderiv, hx, chartDer_apply] at h3
  have h4 : ∀ j, B.D (h j) x a =
      ∑ b, fderiv ℝ (B.chartE p) y (B.chartX p a y) b • B.D (h j) x b := by
    intro j
    have h5 := B.D_chart (h j) p hy a
    rw [(B.hasFDerivAt_chart (h j) p hy).fderiv, hx, chartDer_apply] at h5
    exact h5
  have h5 : ∀ b, Tendsto (fun j => B.D (h j) x b) atTop (𝓝 (h₁ x b)) :=
    tendsto_pi_nhds.1 (H1.tendsto_at x)
  refine h3.trans (tendsto_nhds_unique ?_ (h5 a))
  refine Tendsto.congr (fun j => (h4 j).symm) ?_
  exact tendsto_finsetSum _ fun b _ => (h5 b).const_smul _

end Limits

/-! ### Elements of the space of jets -/

/-- The function of an element of the space of jets. -/
noncomputable def jetFun (u : B.JetSpace W) (x : S) : W := (B.jetAt u x).1

theorem norm_jetAt_sub_le (u v : B.JetSpace W) (x : S) : ‖B.jetAt u x - B.jetAt v x‖ ≤ ‖u - v‖ := by
  have h1 : B.jetAt u x - B.jetAt v x = B.jetAt (u - v) x := by
    unfold jetAt
    rw [map_sub, map_sub]
    rfl
  rw [h1]
  exact ((B.jetIncl W (u - v)).1.1.norm_coe_le_norm x).trans (norm_fst_le (B.jetIncl W (u - v)).1)

/-- An element of the space of jets is a limit of jets of smooth functions, uniformly on `S`. -/
theorem exists_jet_limit (u : B.JetSpace W) : ∃ φ : ℕ → Smth S W,
    TendstoUniformly (fun j x => B.jet2 (φ j) x) (fun x => B.jetAt u x) atTop := by
  obtain ⟨v, hv, hlim⟩ := mem_closure_iff_seq_limit.1 (B.denseRange_toJet (W := W) u)
  choose φ hφ using hv
  refine ⟨φ, Metric.tendstoUniformly_iff.2 fun ε hε => ?_⟩
  filter_upwards [Metric.tendsto_nhds.1 hlim ε hε] with j hj x
  rw [dist_comm, dist_eq_norm, ← B.jetAt_toJet, hφ]
  rw [dist_eq_norm] at hj
  exact (B.norm_jetAt_sub_le _ _ x).trans_lt hj

/-- A continuous linear map preserves uniform convergence. -/
theorem tendstoUniformly_clm {α V V' : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V'] {f : ℕ → α → V} {g : α → V}
    (h : TendstoUniformly f g atTop) (L : V →L[ℝ] V') :
    TendstoUniformly (fun j x => L (f j x)) (fun x => L (g x)) atTop :=
  L.uniformContinuous.comp_tendstoUniformly h

/-- The components of a jet are the derivatives of its function, and they give the first and second
derivatives in the charts. -/
theorem jetAt_eq (u : B.JetSpace W) (x : S) : B.jetAt u x = B.jet2 (B.jetFun u) x ∧
    ∀ p, ∀ y ∈ (chartAt (Eu m) p).target,
      HasFDerivAt (fun y => B.jetFun u ((chartAt (Eu m) p).symm y))
        (B.chartDer p y (B.D (B.jetFun u) ((chartAt (Eu m) p).symm y))) y ∧
      HasFDerivAt (fun y => B.D (B.jetFun u) ((chartAt (Eu m) p).symm y))
        (B.chartDer p y (B.D (B.D (B.jetFun u)) ((chartAt (Eu m) p).symm y))) y := by
  obtain ⟨φ, hφ⟩ := B.exists_jet_limit u
  let L₀ : Jet2 B.N W →L[ℝ] W := ContinuousLinearMap.fst ℝ _ _
  let L₁ : Jet2 B.N W →L[ℝ] (Fin B.N → W) :=
    ContinuousLinearMap.fst ℝ _ _ ∘L ContinuousLinearMap.snd ℝ _ _
  let L₂ : Jet2 B.N W →L[ℝ] (Fin B.N → Fin B.N → W) :=
    ContinuousLinearMap.snd ℝ _ _ ∘L ContinuousLinearMap.snd ℝ _ _
  have e0 : ∀ x, Tendsto (fun j => φ j x) atTop (𝓝 (B.jetFun u x)) := fun x =>
    (tendstoUniformly_clm hφ L₀).tendsto_at x
  have e1 : TendstoUniformly (fun j x => B.D (φ j) x) (fun x => (B.jetAt u x).2.1) atTop :=
    tendstoUniformly_clm hφ L₁
  have e2 : TendstoUniformly (fun j x => B.D (B.DS (W := W) (φ j)) x)
      (fun x => (B.jetAt u x).2.2) atTop := tendstoUniformly_clm hφ L₂
  have h1 : B.D (B.jetFun u) = fun x => (B.jetAt u x).2.1 := funext (B.D_eq_of_limit e0 e1)
  have e1' : ∀ x, Tendsto (fun j => B.DS (W := W) (φ j) x) atTop (𝓝 (B.D (B.jetFun u) x)) := by
    intro x
    rw [h1]
    exact e1.tendsto_at x
  have h2 : B.D (B.D (B.jetFun u)) = fun x => (B.jetAt u x).2.2 := funext (B.D_eq_of_limit e1' e2)
  refine ⟨Prod.ext rfl (Prod.ext (congrFun h1 x).symm (congrFun h2 x).symm), fun p y hy => ⟨?_, ?_⟩⟩
  · have h3 := B.hasFDerivAt_chart_of_limit e0 e1 p hy
    rw [h1]
    exact h3
  · have h3 := B.hasFDerivAt_chart_of_limit e1' e2 p hy
    rw [h2]
    exact h3

/-- The first jet of an element of the space of jets is the first jet of its function. -/
theorem jet1At_eq_jet1 (u : B.JetSpace W) (x : S) : B.jet1At u x = B.jet1 (B.jetFun u) x := by
  unfold jet1At
  rw [(B.jetAt_eq u x).1]
  rfl

/-- The jet is a continuous function of the point. -/
theorem continuous_jetAt (u : B.JetSpace W) : Continuous fun x : S => B.jetAt u x := by
  have h1 : Continuous fun x : B.Pt => B.jetAt u x := (B.holFun _ (B.jetIncl W u)).continuous
  exact h1

/-- If the function of a jet is smooth, then the jet is the jet of this function. -/
theorem eq_toJet_of_smooth (u : B.JetSpace W) {φ : Smth S W} (hφ : ∀ x, φ x = B.jetFun u x) :
    u = B.toJet W φ := by
  have h1 : ⇑φ = B.jetFun u := funext hφ
  have h2 : ∀ x : S, B.jetAt u x = B.jetAt (B.toJet W φ) x := by
    intro x
    rw [(B.jetAt_eq u x).1, B.jetAt_toJet, h1]
  exact Subtype.ext (B.hol_ext h2)

theorem contDiffOn_chartDer (p : S) {C : Eu m → Fin B.N → W} {l : ℕ}
    (hC : ContDiffOn ℝ l C (chartAt (Eu m) p).target) :
    ContDiffOn ℝ l (fun y => B.chartDer p y (C y)) (chartAt (Eu m) p).target := by
  have h1 : ContDiffOn ℝ l (fderiv ℝ (B.chartE p)) (chartAt (Eu m) p).target :=
    (B.contDiffOn_chartE p).fderiv_of_isOpen (chartAt (Eu m) p).open_target
      (by exact_mod_cast le_top)
  refine ContDiffOn.sum fun a _ => ?_
  exact ContDiffOn.smulRight (contDiffOn_const.clm_comp h1) (contDiffOn_pi.1 hC a)

/-- The function of a jet is of class `C²` in the charts. -/
theorem contDiffOn_jetFun_chart (u : B.JetSpace W) (p : S) :
    ContDiffOn ℝ 2 (fun y => B.jetFun u ((chartAt (Eu m) p).symm y)) (chartAt (Eu m) p).target := by
  have ho := (chartAt (Eu m) p).open_target
  have hs : ContinuousOn (chartAt (Eu m) p).symm (chartAt (Eu m) p).target :=
    (chartAt (Eu m) p).continuousOn_symm
  have key : ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] (f : S → V)
      (C : S → Fin B.N → V) (l : ℕ), (∀ y ∈ (chartAt (Eu m) p).target,
        HasFDerivAt (fun y => f ((chartAt (Eu m) p).symm y))
          (B.chartDer p y (C ((chartAt (Eu m) p).symm y))) y) →
      ContDiffOn ℝ l (fun y => C ((chartAt (Eu m) p).symm y)) (chartAt (Eu m) p).target →
      ContDiffOn ℝ (l + 1) (fun y => f ((chartAt (Eu m) p).symm y)) (chartAt (Eu m) p).target := by
    intro V _ _ f C l h1 h2
    rw [contDiffOn_succ_iff_fderiv_of_isOpen ho]
    refine ⟨fun y hy => (h1 y hy).differentiableAt.differentiableWithinAt, fun h => ?_, ?_⟩
    · exact absurd h (by simp)
    · exact (B.contDiffOn_chartDer p h2).congr fun y hy => (h1 y hy).fderiv
  have h2 : B.D (B.D (B.jetFun u)) = fun x => (B.jetAt u x).2.2 := by
    funext x
    rw [(B.jetAt_eq u x).1]
    rfl
  have h0 : ContDiffOn ℝ (0 : ℕ) (fun y => B.D (B.D (B.jetFun u)) ((chartAt (Eu m) p).symm y))
      (chartAt (Eu m) p).target := by
    rw [h2]
    simp only [Nat.cast_zero, contDiffOn_zero]
    exact (B.continuous_jetAt u).snd.snd.comp_continuousOn hs
  have hx := (B.jetAt_eq u p).2 p
  have h1 := key _ (B.D (B.jetFun u)) _ 0 (fun y hy => (hx y hy).2) h0
  have h3 := key _ (B.jetFun u) _ 1 (fun y hy => (hx y hy).1) (by simpa using h1)
  exact_mod_cast h3

end Ambient

end DistinctAreas
