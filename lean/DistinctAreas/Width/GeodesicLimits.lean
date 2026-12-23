/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Inputs.Widths
public import DistinctAreas.Main.Geodesics
public import DistinctAreas.Width.CurveLimits
public import DistinctAreas.Width.SolutionLimits

/-!
# Limits of closed geodesics for converging metrics

Closed geodesics of bounded length for metrics that converge smoothly have a subsequence that
converges to a closed geodesic of the limit metric, together with the varifolds.

We parametrize the geodesics by arc length. Then they solve differential equations that depend
smoothly on one parameter, and their positions and velocities stay in a compact set, so a
subsequence converges to a geodesic of unit speed for the limit metric. The lengths are periods. If
they tended to zero, the limit would be constant. So they converge to a positive period of the
limit.
-/

@[expose] public section

open scoped Manifold ContDiff Topology
open MeasureTheory Set Filter

namespace DistinctAreas

variable {n : ℕ} {M : ClosedManifold n}

namespace Geodesics

/-! ### A path of metrics -/

/-- A sequence of tensors that converges to a metric has a subsequence that lies on a smooth path of
metrics, at the times `2^{-j}`, with the limit at the time `0`. -/
theorem exists_metric_path {s : ℕ → SymTensor n M} {g : SymTensor n M} (hg : g ∈ Met n M)
    (hs : Tendsto s atTop (𝓝 g)) : ∃ (φ : ℕ → ℕ) (Γ : ℝ → SymTensor n M), StrictMono φ ∧
      IsSmoothPath Γ ∧ (∀ t, Γ t ∈ Met n M) ∧ (∀ j, Γ ((1 / 2) ^ j) = s (φ j)) ∧ Γ 0 = g := by
  obtain ⟨ν, hν⟩ := exists_smoothPath hs
  obtain ⟨φ, hφ, hνφ⟩ := extraction_forall_of_eventually fun j => eventually_ge_atTop (ν j)
  obtain ⟨γ, hγ, hγj, hγ0⟩ := hν φ hνφ
  have hc : Continuous γ := isRep_symTensor.continuous_path rfl ((isSmoothPath_iff γ).1 hγ)
  have h0 : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ Met n M :=
    (hc.tendsto 0).eventually (isOpen_Met.mem_nhds (hγ0 ▸ hg))
  obtain ⟨ε, hε, hεM⟩ := Metric.eventually_nhds_iff.1 h0
  obtain ⟨J, hJ⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨θ, hθ, hθU, hθ1⟩ := exists_smooth_clamp (U := Ioo (-1) 2) isOpen_Ioo fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hθ' : ∀ t ∈ Icc (0 : ℝ) 1, θ t = t := fun t ht => (hθ1 t ht).eq_of_nhds
  have hJ0 : (0 : ℝ) < (1 / 2) ^ J := by positivity
  refine ⟨fun j => φ (J + j), fun t => γ ((1 / 2) ^ J * θ t), fun i j hij => hφ (by omega), ?_,
    fun t => hεM ?_, fun j => ?_, ?_⟩
  · have h1 : ContMDiff (𝓘(ℝ).prod (𝓡 n)) (𝓘(ℝ).prod (𝓡 n)) ∞
        fun p : ℝ × M => ((1 / 2 : ℝ) ^ J * θ p.1, p.2) :=
      ((contDiff_const.mul hθ).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
    exact ContMDiff.comp hγ h1
  · have h2 := hθU t
    rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos hJ0]
    have h3 : |θ t| < 2 := abs_lt.2 ⟨by linarith [h2.1], h2.2⟩
    nlinarith [abs_nonneg (θ t)]
  · beta_reduce
    rw [hθ' _ ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩, ← pow_add, hγj]
  · beta_reduce
    rw [hθ' 0 (by simp), mul_zero, hγ0]

/-- The metrics of a smooth path are uniformly positive on `M` for the times in the unit
interval. -/
theorem exists_uniform_pos (A : Ambient M) {Γ : ℝ → SymTensor n M} (hΓ : IsSmoothPath Γ)
    (hΓM : ∀ t, Γ t ∈ Met n M) : ∃ c : ℝ, 0 < c ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ range A.e.1,
      ∀ v : Eu A.N, c * ‖v‖ ^ 2 ≤ BForm.bil (A.metric (Γ t) z) v v := by
  have hK : Continuous fun p : ℝ × Eu A.N => BForm.bil (A.metric (Γ p.1) p.2) :=
    (contDiff_bil_comp (contDiff_metric (A := A) hΓ)).continuous
  have hcont : Continuous fun x : (ℝ × Eu A.N) × Eu A.N =>
      BForm.bil (A.metric (Γ x.1.1) x.1.2) x.2 x.2 :=
    ((hK.comp continuous_fst).clm_apply continuous_snd).clm_apply continuous_snd
  obtain ⟨c, hc, hle⟩ := ((isCompact_Icc.prod (isCompact_range A.e.2.1.continuous)).prod
    (isCompact_sphere (0 : Eu A.N) 1) :
      IsCompact ((Icc (0 : ℝ) 1 ×ˢ range A.e.1) ×ˢ Metric.sphere (0 : Eu A.N) 1)).exists_forall_le'
        (a := 0) hcont.continuousOn fun x hx => by
    obtain ⟨c, hc, hp⟩ := A.exists_metric_pos (hΓM x.1.1)
    have h1 : ‖x.2‖ = 1 := by simpa using hx.2
    have h2 := hp x.1.2 x.2
    rw [h1, one_pow, mul_one] at h2
    exact hc.trans_le h2
  refine ⟨c, hc, fun t ht z hz v => ?_⟩
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv
    have h1 := hle ((t, z), ‖v‖⁻¹ • v) ⟨⟨ht, hz⟩, by simp [norm_smul, hvn.ne']⟩
    simp only [map_smul, smul_apply, smul_eq_mul] at h1
    calc c * ‖v‖ ^ 2 ≤ ‖v‖⁻¹ * (‖v‖⁻¹ * BForm.bil (A.metric (Γ t) z) v v) * ‖v‖ ^ 2 := by gcongr
      _ = BForm.bil (A.metric (Γ t) z) v v := by field_simp

/-! ### The limit in the parametrization by arc length -/

/-- **Compactness for geodesics of unit speed.** Let `γ j` be closed geodesics with the speeds `l j`
for the metrics at the times `τ j → 0` of a smooth path. In the parametrization by arc length a
subsequence converges, together with the velocities and uniformly on bounded sets of times, to a
curve in `M` of unit speed that solves the geodesic equation of the metric at the time `0`. -/
theorem exists_unit_speed_limit (A : Ambient M) {Γ : ℝ → SymTensor n M} (hΓ : IsSmoothPath Γ)
    (hΓM : ∀ t, Γ t ∈ Met n M) {τ : ℕ → ℝ} (hτ : Tendsto τ atTop (𝓝 0))
    (hτI : ∀ j, τ j ∈ Icc (0 : ℝ) 1) {γ : ℕ → ℝ → M} {l : ℕ → ℝ}
    (hγ : ∀ j, IsClosedGeodesic (Γ (τ j)) (γ j)) (hl : ∀ j, 0 < l j)
    (hspeed : ∀ j t, curveForm (Γ (τ j)) (γ j) t = l j ^ 2) :
    ∃ (φ : ℕ → ℕ) (W : ℝ → Eu A.N), StrictMono φ ∧ IsExtremalCurve (A.metric (Γ 0)) W ∧
      (∀ r, W r ∈ range A.e.1) ∧
      (∀ r, BForm.bil (A.metric (Γ 0) (W r)) (deriv W r) (deriv W r) = 1) ∧
      ∀ (r : ℕ → ℝ) (r₀ : ℝ), Tendsto r atTop (𝓝 r₀) →
        Tendsto (fun j => A.e.1 (γ (φ j) ((l (φ j))⁻¹ * r j))) atTop (𝓝 (W r₀)) ∧
        Tendsto (fun j => (l (φ j))⁻¹ • deriv (fun t => A.e.1 (γ (φ j) t)) ((l (φ j))⁻¹ * r j))
          atTop (𝓝 (deriv W r₀)) := by
  obtain ⟨c, hc, hpos⟩ := exists_uniform_pos A hΓ hΓM
  -- the field of forms and the curves in the Euclidean space, known only by their values
  obtain ⟨K, hKe⟩ : ∃ K : ℝ × Eu A.N → BForm (Eu A.N), ∀ t z, K (t, z) = A.metric (Γ t) z :=
    ⟨fun p => A.metric (Γ p.1) p.2, fun _ _ => rfl⟩
  obtain ⟨y, hye⟩ : ∃ y : ℕ → ℝ → Eu A.N, ∀ j, y j = fun t => A.e.1 (γ j t) := ⟨_, fun _ => rfl⟩
  have hK : ContDiff ℝ ∞ K := by
    have h1 : K = fun p : ℝ × Eu A.N => A.metric (Γ p.1) p.2 := funext fun p => hKe p.1 p.2
    rw [h1]
    exact contDiff_metric (A := A) hΓ
  have hKt : ∀ t, (fun z => K (t, z)) = A.metric (Γ t) := fun t => funext fun z => hKe t z
  have h1 : ∀ t, ∃ c : ℝ, 0 < c ∧ ∀ z a, c * ‖a‖ ^ 2 ≤ BForm.bil (K (t, z)) a a := fun t => by
    simp only [hKe]
    exact A.exists_metric_pos (hΓM t)
  have h2 : ∀ j, IsExtremalCurve (fun z => K (τ j, z)) (y j) := fun j => by
    rw [hKt, hye]
    exact (hγ j).isExtremalCurve A
  have h3 : ∀ j t, y j t ∈ range A.e.1 := fun j t => by
    rw [hye]
    exact mem_range_self _
  have h4 : ∀ j t, BForm.bil (K (τ j, y j t)) (deriv (y j) t) (deriv (y j) t) = l j ^ 2 :=
    fun j t => by
      rw [hKe, hye, ← hspeed j t]
      exact A.bil_metric_embedding (Γ (τ j)) (hγ j).smooth t
  have h5 : ∀ j, ∀ z ∈ range A.e.1, ∀ a, c * ‖a‖ ^ 2 ≤ BForm.bil (K (τ j, z)) a a :=
    fun j z hz a => by
      rw [hKe]
      exact hpos (τ j) (hτI j) z hz a
  have h6 := exists_subseq_unit_speed hK h1 hτ (isCompact_range A.e.2.1.continuous) hc h5 hl h2 h3
    h4
  simp only [hKe, hye] at h6
  exact h6

/-- **The lengths do not tend to zero.** If curves `y j` of period `1` converge in the
parametrization by `l j` times the time, uniformly on bounded sets of times, and `l j → 0`, then the
limit is constant. -/
theorem eq_of_period_tendsto_zero {V : Type*} [TopologicalSpace V] [T2Space V] {y : ℕ → ℝ → V}
    (hy : ∀ j t, y j (t + 1) = y j t) {l : ℕ → ℝ} (hl : ∀ j, 0 < l j)
    (hl0 : Tendsto l atTop (𝓝 0)) {W : ℝ → V}
    (hlim : ∀ (r : ℕ → ℝ) (r₀ : ℝ), Tendsto r atTop (𝓝 r₀) →
      Tendsto (fun j => y j ((l j)⁻¹ * r j)) atTop (𝓝 (W r₀))) (t : ℝ) : W t = W 0 := by
  have h1 : Tendsto (fun j => l j * Int.fract ((l j)⁻¹ * t)) atTop (𝓝 0) :=
    squeeze_zero (fun j => mul_nonneg (hl j).le (Int.fract_nonneg _))
      (fun j => mul_le_of_le_one_right (hl j).le (Int.fract_lt_one _).le) hl0
  refine tendsto_nhds_unique (hlim (fun _ => t) t tendsto_const_nhds) ((hlim _ 0 h1).congr ?_)
  intro j
  have h2 := Function.Periodic.sub_int_mul_eq (f := y j) (c := 1) (x := (l j)⁻¹ * t) (hy j)
    ⌊(l j)⁻¹ * t⌋
  rw [inv_mul_cancel_left₀ (hl j).ne', Int.fract, ← h2, mul_one]

end Geodesics

open Geodesics in
/-- **Closed geodesics of bounded length** for the metrics `s j → g` have a subsequence whose
varifolds converge to the varifold of a closed geodesic of `g`. -/
theorem exists_tendsto_closedGeodesic {s : ℕ → SymTensor n M} {g : SymTensor n M}
    (_ : ∀ j, s j ∈ Met n M) (hg : g ∈ Met n M) (hs : Tendsto s atTop (𝓝 g)) {γ : ℕ → ℝ → M}
    (hγ : ∀ j, IsClosedGeodesic (s j) (γ j)) {Λ : ℝ} (hΛ : ∀ j, curveLength (s j) (γ j) ≤ Λ) :
    ∃ (φ : ℕ → ℕ) (σ : ℝ → M), StrictMono φ ∧ IsClosedGeodesic g σ ∧
      VarifoldTendsto (fun j => curveVarifold (s (φ j)) (γ (φ j))) (curveVarifold g σ) := by
  obtain ⟨A⟩ := nonempty_ambient M
  obtain ⟨φ₁, Γ, hφ₁, hΓ, hΓM, hΓs, hΓ0⟩ := exists_metric_path hg hs
  choose l hl hspeed using fun j => (hγ j).speed
  have hlΛ : ∀ j, l j ∈ Icc 0 Λ := fun j =>
    ⟨(hl j).le, (curveLength_eq_of_speed (hl j) (hspeed j)).symm.trans_le (hΛ j)⟩
  -- a subsequence with converging lengths, and then one with converging curves
  obtain ⟨l₀, -, φ₂, hφ₂, hl₀⟩ := isCompact_Icc.tendsto_subseq fun j => hlΛ (φ₁ j)
  have hτ : Tendsto (fun j => (1 / 2 : ℝ) ^ φ₂ j) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp hφ₂.tendsto_atTop
  obtain ⟨φ₃, W, hφ₃, hW, hWM, hW1, hlim⟩ := exists_unit_speed_limit A hΓ hΓM hτ
    (fun j => ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩)
    (γ := fun j => γ (φ₁ (φ₂ j))) (l := fun j => l (φ₁ (φ₂ j)))
    (fun j => by rw [hΓs]; exact hγ _) (fun j => hl _) (fun j t => by rw [hΓs]; exact hspeed _ t)
  rw [hΓ0] at hW hW1
  let φ : ℕ → ℕ := fun j => φ₁ (φ₂ (φ₃ j))
  have hlφ : Tendsto (fun j => l (φ j)) atTop (𝓝 l₀) := hl₀.comp hφ₃.tendsto_atTop
  have hyper : ∀ j t, A.e.1 (γ (φ j) (t + 1)) = A.e.1 (γ (φ j) t) := fun j t => by
    rw [(hγ _).periodic]
  -- the length of the limit is positive
  have hl₀pos : 0 < l₀ := by
    refine lt_of_le_of_ne (ge_of_tendsto' hlφ fun j => (hl _).le) fun h0 => ?_
    have h1 : W = fun _ => W 0 := funext fun t =>
      eq_of_period_tendsto_zero (y := fun j t => A.e.1 (γ (φ j) t)) hyper (fun j => hl (φ j))
        (h0 ▸ hlφ) (fun r r₀ hr => (hlim r r₀ hr).1) t
    have h2 := hW1 0
    have h3 : deriv W 0 = 0 := by rw [h1, deriv_const]
    rw [h3, map_zero] at h2
    exact zero_ne_one h2
  -- the curves converge in the parametrization with period one
  have hlim' : ∀ t, Tendsto (fun j => A.e.1 (γ (φ j) t)) atTop (𝓝 (W (l₀ * t))) ∧
      Tendsto (fun j => deriv (fun t => A.e.1 (γ (φ j) t)) t) atTop
        (𝓝 (l₀ • deriv W (l₀ * t))) := fun t => by
    obtain ⟨h1, h2⟩ := hlim (fun j => l (φ j) * t) (l₀ * t) (hlφ.mul_const t)
    refine ⟨h1.congr fun j => ?_, (hlφ.smul h2).congr fun j => ?_⟩
    · rw [inv_mul_cancel_left₀ (hl (φ j)).ne']
    · change l (φ j) • (l (φ j))⁻¹ • deriv (fun t => A.e.1 (γ (φ j) t))
        ((l (φ j))⁻¹ * (l (φ j) * t)) = _
      rw [inv_mul_cancel_left₀ (hl (φ j)).ne', smul_inv_smul₀ (hl (φ j)).ne']
  -- the limit as a curve in `M`
  let σ : ℝ → M := fun t => A.ρ (W (l₀ * t))
  have hσW : ∀ t, A.e.1 (σ t) = W (l₀ * t) := fun t => by
    obtain ⟨p, hp⟩ := hWM (l₀ * t)
    simp only [σ, ← hp, A.retract]
  obtain ⟨hE, hE'⟩ := hW.rescale 0 l₀
  simp only [zero_add] at hE hE'
  have hσ : ContMDiff 𝓘(ℝ) (𝓡 n) ∞ σ := fun t =>
    ContMDiffAt.comp (g := A.ρ) (f := fun t => W (l₀ * t)) t
      (A.contMDiffAt_ρ (A.range_subset (hWM (l₀ * t)))) hE.smooth.contMDiff.contMDiffAt
  have hσE : (fun t => A.e.1 (σ t)) = fun t => W (l₀ * t) := funext hσW
  have hσper : ∀ t, σ (t + 1) = σ t := fun t => A.e.2.2.1 (by
    rw [hσW, hσW]
    exact tendsto_nhds_unique (hlim' (t + 1)).1
      ((hlim' t).1.congr fun j => (hyper j t).symm))
  have hσspeed : ∀ t, curveForm g σ t = l₀ ^ 2 := fun t => by
    rw [← A.bil_metric_embedding g hσ t, hσE, hE']
    simp only [hσW, map_smul, smul_apply, smul_eq_mul, hW1]
    ring
  refine ⟨φ, σ, hφ₁.comp (hφ₂.comp hφ₃), ?_, ?_⟩
  · exact isClosedGeodesic_of_extremal A hσ hσper hl₀pos hσspeed (hσE ▸ hE)
  · refine varifoldTendsto_of_tendsto A (fun j => (hγ _).smooth) hσ (fun j => hl (φ j)) hl₀pos
      (fun j => hspeed (φ j)) hσspeed hlφ (fun t => ?_) fun t => ?_
    · rw [hσW]
      exact (hlim' t).1
    · rw [hσE, hE']
      exact (hlim' t).2

end DistinctAreas
