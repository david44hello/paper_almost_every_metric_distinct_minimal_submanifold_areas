/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.General.Statements
public import DistinctAreas.General.CurveCycles
public import DistinctAreas.Width.Sums
public import DistinctAreas.Surface.Divergence
public import DistinctAreas.Surface.MinimalGraph
public import DistinctAreas.Surface.NormalZero
public import DistinctAreas.Minimal.Images
public import DistinctAreas.Network.EnergyVariation
public import MinimalEquidistribution.Proofs.HomotopyInvariance
public import MinimalEquidistribution.Proofs.VarifoldHelpers

/-!
# Bridge from optimal regularity / stationary networks to `stationaryClass` and finite cycle sets

For `ValidWidthDim n m` (`m = 1` with `n ≥ 2`, or `m = n - 1` with `3 ≤ n ≤ 7`):
1. Every `V ∈ admissibleVarifolds m b g` belongs to `stationaryClass g m` (trivial for `m = 1`;
   for `m = n - 1`, `3 ≤ n ≤ 7`, from `HasOptimalRegularity g V` and `VarifoldConstancy`).
2. For every `V ∈ admissibleVarifolds m b g`, the set `{T : Mod2Cycle m M | T.1.support ⊆
   varifoldSupport V}` is finite (from `Mod2CycleConstancy`, using `HasOptimalRegularity` for
   `m = n - 1`, `3 ≤ n ≤ 7`, and `StationaryNetworks` via `CurveCycles` for `m = 1`).
-/

@[expose] public section

open scoped Manifold ContDiff Topology ENNReal
open MeasureTheory Set Filter

namespace DistinctAreas

open MinimalEquidistribution

/-- Smooth homeomorphism from `Eu m` onto the open Euclidean ball `Metric.ball y₀ r` (`r > 0`),
given by `v ↦ y₀ + (r / √(1 + ‖v‖^2)) • v`. -/
private noncomputable def euToBall {m : ℕ} (y₀ : Eu m) (r : ℝ) (v : Eu m) : Eu m :=
  y₀ + (r / √(1 + ‖v‖ ^ 2)) • v

private noncomputable def ballToEu {m : ℕ} (y₀ : Eu m) (r : ℝ) (w : Eu m) : Eu m :=
  (1 / √(r ^ 2 - ‖w - y₀‖ ^ 2)) • (w - y₀)

private theorem norm_euToBall_sub_lt {m : ℕ} (y₀ : Eu m) {r : ℝ} (hr : 0 < r) (v : Eu m) :
    ‖euToBall y₀ r v - y₀‖ < r := by
  have hpos : 0 < 1 + ‖v‖ ^ 2 := by positivity
  have hsqrt : 0 < √(1 + ‖v‖ ^ 2) := Real.sqrt_pos.mpr hpos
  have hlt : ‖v‖ < √(1 + ‖v‖ ^ 2) := by
    calc ‖v‖ = √(‖v‖ ^ 2) := (Real.sqrt_sq (norm_nonneg v)).symm
      _ < √(1 + ‖v‖ ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg _) (lt_add_of_pos_left _ one_pos)
  simp only [euToBall, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_pos (div_pos hr hsqrt), div_mul_eq_mul_div]
  exact (div_lt_iff₀ hsqrt).mpr (mul_lt_mul_of_pos_left hlt hr)

private theorem euToBall_mem_ball {m : ℕ} (y₀ : Eu m) {r : ℝ} (hr : 0 < r) (v : Eu m) :
    euToBall y₀ r v ∈ Metric.ball y₀ r := by
  rw [Metric.mem_ball, dist_eq_norm]
  exact norm_euToBall_sub_lt y₀ hr v

private theorem ballToEu_euToBall {m : ℕ} (y₀ : Eu m) {r : ℝ} (hr : 0 < r) (v : Eu m) :
    ballToEu y₀ r (euToBall y₀ r v) = v := by
  have hpos : 0 < 1 + ‖v‖ ^ 2 := by positivity
  have hsqrt : 0 < √(1 + ‖v‖ ^ 2) := Real.sqrt_pos.mpr hpos
  have hsub : euToBall y₀ r v - y₀ = (r / √(1 + ‖v‖ ^ 2)) • v := add_sub_cancel_left _ _
  have hnorm_sq : ‖euToBall y₀ r v - y₀‖ ^ 2 = r ^ 2 * ‖v‖ ^ 2 / (1 + ‖v‖ ^ 2) := by
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr hsqrt), mul_pow, div_pow,
      Real.sq_sqrt hpos.le, mul_div_right_comm]
  have hdiff : r ^ 2 - ‖euToBall y₀ r v - y₀‖ ^ 2 = r ^ 2 / (1 + ‖v‖ ^ 2) := by
    rw [hnorm_sq]
    field_simp
    ring
  have hsqrt_diff : √(r ^ 2 - ‖euToBall y₀ r v - y₀‖ ^ 2) = r / √(1 + ‖v‖ ^ 2) := by
    rw [hdiff, Real.sqrt_div (sq_nonneg r), Real.sqrt_sq hr.le]
  rw [ballToEu, hsqrt_diff, hsub, smul_smul]
  have hne : r / √(1 + ‖v‖ ^ 2) ≠ 0 := ne_of_gt (div_pos hr hsqrt)
  rw [one_div_mul_cancel hne, one_smul]

private theorem euToBall_ballToEu {m : ℕ} (y₀ : Eu m) {r : ℝ} (hr : 0 < r) {w : Eu m}
    (hw : w ∈ Metric.ball y₀ r) :
    euToBall y₀ r (ballToEu y₀ r w) = w := by
  rw [Metric.mem_ball, dist_eq_norm] at hw
  have hdiff_pos : 0 < r ^ 2 - ‖w - y₀‖ ^ 2 := by
    nlinarith [norm_nonneg (w - y₀)]
  have hsqrt_diff : 0 < √(r ^ 2 - ‖w - y₀‖ ^ 2) := Real.sqrt_pos.mpr hdiff_pos
  have hball_norm_sq : ‖ballToEu y₀ r w‖ ^ 2 = ‖w - y₀‖ ^ 2 / (r ^ 2 - ‖w - y₀‖ ^ 2) := by
    rw [ballToEu, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hsqrt_diff),
      mul_pow, div_pow, one_pow, Real.sq_sqrt hdiff_pos.le, one_div_mul_eq_div]
  have hnorm_sq : 1 + ‖ballToEu y₀ r w‖ ^ 2 = r ^ 2 / (r ^ 2 - ‖w - y₀‖ ^ 2) := by
    rw [hball_norm_sq]
    have hne : r ^ 2 - ‖w - y₀‖ ^ 2 ≠ 0 := ne_of_gt hdiff_pos
    field_simp
    ring
  have hsqrt_one : √(1 + ‖ballToEu y₀ r w‖ ^ 2) = r / √(r ^ 2 - ‖w - y₀‖ ^ 2) := by
    rw [hnorm_sq, Real.sqrt_div (sq_nonneg r), Real.sqrt_sq hr.le]
  rw [euToBall, hsqrt_one, ballToEu, smul_smul]
  have hcoef : (r / (r / √(r ^ 2 - ‖w - y₀‖ ^ 2))) * (1 / √(r ^ 2 - ‖w - y₀‖ ^ 2)) = 1 := by
    have hr_ne : r ≠ 0 := ne_of_gt hr
    have hs_ne : √(r ^ 2 - ‖w - y₀‖ ^ 2) ≠ 0 := ne_of_gt hsqrt_diff
    field_simp
  rw [hcoef, one_smul, add_sub_cancel]

private theorem contDiff_euToBall {m : ℕ} (y₀ : Eu m) (r : ℝ) :
    ContDiff ℝ ∞ (euToBall y₀ r) := by
  unfold euToBall
  have hnorm2 : ContDiff ℝ ∞ (fun v : Eu m => 1 + ‖v‖ ^ 2) :=
    contDiff_const.add (contDiff_norm_sq ℝ)
  have hsqrt : ContDiff ℝ ∞ (fun v : Eu m => √(1 + ‖v‖ ^ 2)) :=
    hnorm2.sqrt fun v => by positivity
  have hdiv : ContDiff ℝ ∞ (fun v : Eu m => r / √(1 + ‖v‖ ^ 2)) :=
    contDiff_const.div hsqrt fun v => ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  exact contDiff_const.add (hdiv.smul contDiff_id)

private theorem contDiffOn_ballToEu {m : ℕ} (y₀ : Eu m) {r : ℝ} (hr : 0 < r) :
    ContDiffOn ℝ ∞ (ballToEu y₀ r) (Metric.ball y₀ r) := by
  unfold ballToEu
  have hdiff : ContDiff ℝ ∞ (fun w : Eu m => r ^ 2 - ‖w - y₀‖ ^ 2) :=
    contDiff_const.sub ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const))
  have hpos : ∀ w ∈ Metric.ball y₀ r, r ^ 2 - ‖w - y₀‖ ^ 2 ≠ 0 := by
    intro w hw
    rw [Metric.mem_ball, dist_eq_norm] at hw
    exact ne_of_gt (by nlinarith [norm_nonneg (w - y₀)])
  have hsqrt : ContDiffOn ℝ ∞ (fun w : Eu m => √(r ^ 2 - ‖w - y₀‖ ^ 2)) (Metric.ball y₀ r) := by
    intro w hw
    exact (ContDiffAt.sqrt (hdiff.contDiffAt) (hpos w hw)).contDiffWithinAt
  have hdiv : ContDiffOn ℝ ∞ (fun w : Eu m => 1 / √(r ^ 2 - ‖w - y₀‖ ^ 2)) (Metric.ball y₀ r) :=
    contDiffOn_const.div hsqrt fun w hw => by
      rw [Metric.mem_ball, dist_eq_norm] at hw
      exact ne_of_gt (Real.sqrt_pos.mpr (by nlinarith [norm_nonneg (w - y₀)]))
  exact hdiv.smul (contDiff_id.sub contDiff_const).contDiffOn

private theorem range_euToBall {m : ℕ} (y₀ : Eu m) {r : ℝ} (hr : 0 < r) :
    range (euToBall y₀ r) = Metric.ball y₀ r := by
  ext w
  constructor
  · rintro ⟨v, rfl⟩
    exact euToBall_mem_ball y₀ hr v
  · intro hw
    exact ⟨ballToEu y₀ r w, euToBall_ballToEu y₀ hr hw⟩

private theorem isOpenEmbedding_euToBall {m : ℕ} (y₀ : Eu m) {r : ℝ} (hr : 0 < r) :
    Topology.IsOpenEmbedding (euToBall y₀ r) := by
  have hcont : Continuous (euToBall y₀ r) := (contDiff_euToBall y₀ r).continuous
  have hcont_inv : ContinuousOn (ballToEu y₀ r) (Metric.ball y₀ r) :=
    (contDiffOn_ballToEu y₀ hr).continuousOn
  let e : Eu m ≃ₜ Metric.ball y₀ r :=
    { toFun := fun v => ⟨euToBall y₀ r v, euToBall_mem_ball y₀ hr v⟩
      invFun := fun w => ballToEu y₀ r w.1
      left_inv := ballToEu_euToBall y₀ hr
      right_inv := fun w => Subtype.ext (euToBall_ballToEu y₀ hr w.2)
      continuous_toFun := hcont.subtype_mk _
      continuous_invFun := hcont_inv.comp_continuous continuous_subtype_val fun w => w.2 }
  have hcomp : euToBall y₀ r = Subtype.val ∘ e := rfl
  rw [hcomp]
  exact Metric.isOpen_ball.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding

/-- Given `HasOptimalRegularity g V` in dimensions `3 ≤ n ≤ 7`, every `x ∈ varifoldSupport V`
has an open neighborhood `W` and a smooth embedding and immersion `φ : Eu (n - 1) → M` with
`varifoldSupport V ∩ W = range φ` and vanishing first variation on compactly supported variations. -/
private theorem optimal_regularity_chart {n : ℕ} {M : ClosedManifold n}
    (hn7 : n ≤ 7) {g : SymTensor n M} {V : Measure (Plane n M)}
    (hreg : HasOptimalRegularity g V) {x : M} (hx : x ∈ varifoldSupport V) :
    ∃ (W : Set M) (φ : Eu (n - 1) → M),
      IsOpen W ∧ x ∈ W ∧
      ContMDiff (𝓡 (n - 1)) (𝓡 n) ∞ φ ∧
      Topology.IsEmbedding φ ∧
      (∀ y, Function.Injective (mfderiv (𝓡 (n - 1)) (𝓡 n) φ y)) ∧
      varifoldSupport V ∩ W = range φ ∧
      ∀ (F : ℝ × Eu (n - 1) → M) (K : Set (Eu (n - 1))),
        ContMDiff (𝓘(ℝ).prod (𝓡 (n - 1))) (𝓡 n) ∞ F →
        (∀ y, F (0, y) = φ y) →
        IsCompact K → (∀ s y, y ∉ K → F (s, y) = φ y) →
        HasDerivAt (fun s => ∫ y in K, areaDensity g (fun z => F (s, z)) y) 0 0 := by
  rcases hreg with ⟨Sing, _, _, hSing7, _, hpts⟩
  have hSing : Sing = ∅ := hSing7 hn7
  have hx' : x ∈ (varifoldSupport V ∩ univ) \ Sing := by
    rw [hSing]
    exact ⟨⟨hx, trivial⟩, notMem_empty x⟩
  rcases hpts x hx' with ⟨W, φ, hW, _, hxW, hφ_diff, hφ_emb, hφ_imm, hrange, hcrit⟩
  exact ⟨W, φ, hW, hxW, hφ_diff, hφ_emb, hφ_imm, hrange, hcrit⟩

/-- Under `HasOptimalRegularity g V` (`3 ≤ n ≤ 7`), `varifoldSupport V` is covered by finitely many
pairwise disjoint nonempty compact connected sets `C : Fin K → Set M` with
`varifoldSupport V = ⋃ k, C k`, together with pairwise disjoint open sets `O : Fin K → Set M`
such that `C k ⊆ O k` and `varifoldSupport V ∩ O k = C k`. -/
private theorem finite_components_of_optimalRegularity {n : ℕ} {M : ClosedManifold n}
    (hn7 : n ≤ 7) {g : SymTensor n M} {V : Measure (Plane n M)}
    (hreg : HasOptimalRegularity g V) :
    ∃ (K : ℕ) (C O : Fin K → Set M),
      (∀ k, IsClosed (C k)) ∧
      (∀ k, IsConnected (C k)) ∧
      (∀ k, IsOpen (O k)) ∧
      (∀ k, C k ⊆ O k) ∧
      (∀ j k, j ≠ k → Disjoint (O j) (O k)) ∧
      varifoldSupport V = ⋃ k, C k ∧
      ∀ k, varifoldSupport V ∩ O k = C k := by
  let S0 : Set M := varifoldSupport V
  have hS0_closed : IsClosed S0 := isClosed_varifoldSupport V
  have hS0_compact : IsCompact S0 := hS0_closed.isCompact
  have hopen_comp : ∀ z : S0, IsOpen (connectedComponent z) := by
    intro z
    rw [isOpen_iff_forall_mem_open]
    intro w hw
    rcases optimal_regularity_chart hn7 hreg w.2 with ⟨W, φ, hW, hwW, hφ_diff, _, _, hrange, _⟩
    let Usub : Set S0 := Subtype.val ⁻¹' W
    have hU_open : IsOpen Usub := hW.preimage continuous_subtype_val
    have hwU : w ∈ Usub := hwW
    refine ⟨Usub, ?_, hU_open, hwU⟩
    have hφ_sub : ∀ y : Eu (n - 1), φ y ∈ S0 := by
      intro y
      have : φ y ∈ S0 ∩ W := by rw [hrange]; exact mem_range_self y
      exact this.1
    let φ_sub : Eu (n - 1) → S0 := fun y => ⟨φ y, hφ_sub y⟩
    have hφ_sub_cont : Continuous φ_sub := hφ_diff.continuous.subtype_mk _
    have hU_eq : Usub = range φ_sub := by
      ext u
      constructor
      · intro hu
        have hu_inter : u.1 ∈ S0 ∩ W := ⟨u.2, hu⟩
        rw [hrange] at hu_inter
        rcases hu_inter with ⟨y, hy⟩
        exact ⟨y, Subtype.ext hy⟩
      · rintro ⟨y, rfl⟩
        have : φ y ∈ S0 ∩ W := by rw [hrange]; exact mem_range_self y
        exact this.2
    have hU_preconn : IsPreconnected Usub := by
      rw [hU_eq]
      exact isPreconnected_range hφ_sub_cont
    have hsub_w : Usub ⊆ connectedComponent w :=
      hU_preconn.subset_connectedComponent hwU
    have heq_comp : connectedComponent z = connectedComponent w :=
      connectedComponent_eq hw
    rwa [← heq_comp] at hsub_w
  have : CompactSpace S0 := isCompact_iff_compactSpace.mp hS0_compact
  rcases CompactSpace.elim_nhds_subcover (fun z : S0 => connectedComponent z)
      (fun z => (hopen_comp z).mem_nhds mem_connectedComponent) with ⟨s, hs_cov⟩
  classical
  let comps : Finset (Set S0) := s.image connectedComponent
  let K : ℕ := Fintype.card comps
  let ev : Fin K ≃ comps := (Fintype.equivFin comps).symm
  let Csub : Fin K → Set S0 := fun k => (ev k).1
  have hCsub_mem : ∀ k, ∃ z ∈ s, Csub k = connectedComponent z := by
    intro k
    rcases Finset.mem_image.mp (ev k).2 with ⟨z, hzs, hEq⟩
    exact ⟨z, hzs, hEq.symm⟩
  have hCsub_cl : ∀ k, IsClosed (Csub k) := by
    intro k
    rcases hCsub_mem k with ⟨z, _, hEq⟩
    rw [hEq]
    exact isClosed_connectedComponent
  have hCsub_conn : ∀ k, IsConnected (Csub k) := by
    intro k
    rcases hCsub_mem k with ⟨z, _, hEq⟩
    rw [hEq]
    exact isConnected_connectedComponent
  have hCsub_disj : ∀ j k, j ≠ k → Disjoint (Csub j) (Csub k) := by
    intro j k hjk
    rcases hCsub_mem j with ⟨zj, _, hEj⟩
    rcases hCsub_mem k with ⟨zk, _, hEk⟩
    rw [Set.disjoint_iff_inter_eq_empty]
    by_contra hne
    rcases Set.nonempty_iff_ne_empty.mpr hne with ⟨w, hwj, hwk⟩
    rw [hEj] at hwj
    rw [hEk] at hwk
    have heq1 : connectedComponent zj = connectedComponent w := connectedComponent_eq hwj
    have heq2 : connectedComponent zk = connectedComponent w := connectedComponent_eq hwk
    have hEq_set : Csub j = Csub k := by rw [hEj, hEk, heq1, heq2]
    exact hjk (ev.injective (Subtype.ext hEq_set))
  have hCsub_iUnion : (⋃ k, Csub k) = univ := by
    ext u
    simp only [mem_iUnion, mem_univ, iff_true]
    have hu : u ∈ ⋃ z ∈ s, connectedComponent z := by
      rw [hs_cov]
      trivial
    rcases mem_iUnion₂.mp hu with ⟨z, hzs, huz⟩
    have hmem : connectedComponent z ∈ comps := Finset.mem_image_of_mem _ hzs
    let c : comps := ⟨connectedComponent z, hmem⟩
    refine ⟨ev.symm c, ?_⟩
    change u ∈ (ev (ev.symm c)).1
    rw [Equiv.apply_symm_apply]
    exact huz
  let C : Fin K → Set M := fun k => Subtype.val '' Csub k
  have hC_closed : ∀ k, IsClosed (C k) := by
    intro k
    exact hS0_closed.isClosedEmbedding_subtypeVal.isClosedMap _ (hCsub_cl k)
  have hC_conn : ∀ k, IsConnected (C k) := by
    intro k
    exact (hCsub_conn k).image Subtype.val continuous_subtype_val.continuousOn
  have hC_disj : ∀ j k, j ≠ k → Disjoint (C j) (C k) := by
    intro j k hjk
    exact Disjoint.image (hCsub_disj j k hjk) Subtype.val_injective.injOn (subset_univ _) (subset_univ _)
  have hS0_eq : S0 = ⋃ k, C k := by
    ext x
    constructor
    · intro hx
      have : (⟨x, hx⟩ : S0) ∈ ⋃ k, Csub k := by rw [hCsub_iUnion]; trivial
      rcases mem_iUnion.mp this with ⟨k, hk⟩
      exact mem_iUnion.mpr ⟨k, ⟨⟨x, hx⟩, hk, rfl⟩⟩
    · intro hx
      rcases mem_iUnion.mp hx with ⟨k, ⟨u, _, rfl⟩⟩
      exact u.2
  have : NormalSpace M := normalSpace_closedManifold M
  have hex_sep : ∀ j k : Fin K, j ≠ k → ∃ U V : Set M,
      IsOpen U ∧ IsOpen V ∧ C j ⊆ U ∧ C k ⊆ V ∧ Disjoint U V := by
    intro j k hjk
    exact normal_separation (hC_closed j) (hC_closed k) (hC_disj j k hjk)
  let U_pair : Fin K → Fin K → Set M := fun j k =>
    if h : j ≠ k then (hex_sep j k h).choose else univ
  let V_pair : Fin K → Fin K → Set M := fun j k =>
    if h : j ≠ k then (hex_sep j k h).choose_spec.choose else univ
  have hU_pair_spec : ∀ j k : Fin K, ∀ h : j ≠ k,
      IsOpen (U_pair j k) ∧ IsOpen (V_pair j k) ∧
      C j ⊆ U_pair j k ∧ C k ⊆ V_pair j k ∧ Disjoint (U_pair j k) (V_pair j k) := by
    intro j k h
    dsimp only [U_pair, V_pair]
    rw [dite_eq_left h, dite_eq_left h]
    exact (hex_sep j k h).choose_spec.choose_spec
  let O : Fin K → Set M := fun j =>
    (⋂ k : Fin K, U_pair j k) ∩ (⋂ k : Fin K, V_pair k j)
  have hO_open : ∀ j, IsOpen (O j) := by
    intro j
    refine IsOpen.inter (isOpen_iInter_of_finite fun k => ?_) (isOpen_iInter_of_finite fun k => ?_)
    · by_cases h : j ≠ k
      · exact (hU_pair_spec j k h).1
      · dsimp only [U_pair]; rw [dite_eq_right h]; exact isOpen_univ
    · by_cases h : k ≠ j
      · exact (hU_pair_spec k j h).2.1
      · dsimp only [V_pair]; rw [dite_eq_right h]; exact isOpen_univ
  have hCO : ∀ j, C j ⊆ O j := by
    intro j x hx
    refine ⟨mem_iInter.mpr fun k => ?_, mem_iInter.mpr fun k => ?_⟩
    · by_cases h : j ≠ k
      · exact (hU_pair_spec j k h).2.2.1 hx
      · dsimp only [U_pair]; rw [dite_eq_right h]; exact mem_univ x
    · by_cases h : k ≠ j
      · exact (hU_pair_spec k j h).2.2.2.1 hx
      · dsimp only [V_pair]; rw [dite_eq_right h]; exact mem_univ x
  have hO_disj : ∀ j k, j ≠ k → Disjoint (O j) (O k) := by
    intro j k hjk
    have h1 : O j ⊆ U_pair j k := inter_subset_left.trans (iInter_subset _ k)
    have h2 : O k ⊆ V_pair j k := inter_subset_right.trans (iInter_subset _ j)
    exact ((hU_pair_spec j k hjk).2.2.2.2).mono h1 h2
  have hS0_inter_O : ∀ k, S0 ∩ O k = C k := by
    intro k
    ext x
    constructor
    · rintro ⟨hxS, hxO⟩
      rw [hS0_eq] at hxS
      rcases mem_iUnion.mp hxS with ⟨j, hxj⟩
      by_cases hjk : j = k
      · rwa [← hjk]
      · exfalso
        exact Set.disjoint_left.mp (hO_disj j k hjk) (hCO j hxj) hxO
    · intro hxC
      refine ⟨?_, hCO k hxC⟩
      rw [hS0_eq]
      exact mem_iUnion.mpr ⟨k, hxC⟩
  exact ⟨K, C, O, hC_closed, hC_conn, hO_open, hCO, hO_disj, hS0_eq, hS0_inter_O⟩

/-- Given a local optimal-regularity chart `(W, φ)` at `x ∈ C ⊆ O` where `S0 ∩ O = C`, `O` is open,
and `S0 ∩ W = range φ`, we can shrink `(W, φ)` to `(U', ψ)` with `U' ⊆ O`, `x ∈ U'`, and
`C ∩ U' = range ψ` where `ψ = φ ∘ euToBall y₀ r`. -/
private theorem shrink_chart_to_open {n : ℕ} {M : ClosedManifold n}
    {S0 C O : Set M} (hO : IsOpen O) (hSO : S0 ∩ O = C)
    {x : M} (hxC : x ∈ C)
    {W : Set M} {φ : Eu (n - 1) → M}
    (hW : IsOpen W) (hxW : x ∈ W)
    (hφ_diff : ContMDiff (𝓡 (n - 1)) (𝓡 n) ∞ φ)
    (hφ_emb : Topology.IsEmbedding φ)
    (hφ_imm : ∀ y, Function.Injective (mfderiv (𝓡 (n - 1)) (𝓡 n) φ y))
    (hrange : S0 ∩ W = range φ) :
    ∃ (U' : Set M) (ψ : Eu (n - 1) → M),
      IsOpen U' ∧ U' ⊆ O ∧ x ∈ U' ∧
      ContMDiff (𝓡 (n - 1)) (𝓡 n) ∞ ψ ∧
      Topology.IsEmbedding ψ ∧
      (∀ y, Function.Injective (mfderiv (𝓡 (n - 1)) (𝓡 n) ψ y)) ∧
      C ∩ U' = range ψ := by
  have hxS : x ∈ S0 := by
    have : x ∈ S0 ∩ O := by rwa [hSO]
    exact this.1
  have hxO : x ∈ O := by
    have : x ∈ S0 ∩ O := by rwa [hSO]
    exact this.2
  have hx_range : x ∈ range φ := by
    rw [← hrange]
    exact ⟨hxS, hxW⟩
  rcases hx_range with ⟨y₀, rfl⟩
  have hpre_open : IsOpen (φ ⁻¹' (W ∩ O)) := (hW.inter hO).preimage hφ_diff.continuous
  have hy₀_pre : y₀ ∈ φ ⁻¹' (W ∩ O) := ⟨hxW, hxO⟩
  rcases Metric.isOpen_iff.mp hpre_open y₀ hy₀_pre with ⟨r, hr, hball_sub⟩
  have hball_open_in_range : IsOpen ((fun z : range φ => (z : M)) ⁻¹' (φ '' Metric.ball y₀ r)) := by
    let f_range : Eu (n - 1) → range φ := fun y => ⟨φ y, mem_range_self y⟩
    have hf_emb : Topology.IsEmbedding f_range :=
      Topology.IsEmbedding.of_comp (Continuous.subtype_mk hφ_diff.continuous _)
        continuous_subtype_val hφ_emb
    have hf_surj : Function.Surjective f_range := fun z => ⟨z.2.choose, Subtype.ext z.2.choose_spec⟩
    have hf_open : IsOpenMap f_range := hf_emb.toHomeomorphOfSurjective hf_surj |>.isOpenMap
    have hpre_eq : (fun z : range φ => (z : M)) ⁻¹' (φ '' Metric.ball y₀ r) =
        f_range '' Metric.ball y₀ r := by
      ext z
      constructor
      · rintro ⟨y, hy, hyz⟩
        exact ⟨y, hy, Subtype.ext hyz⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y, hy, rfl⟩
    rw [hpre_eq]
    exact hf_open _ Metric.isOpen_ball
  rcases isOpen_induced_iff.mp hball_open_in_range with ⟨U₀, hU₀_open, hU₀_eq⟩
  let U' : Set M := U₀ ∩ W ∩ O
  have hU'_open : IsOpen U' := (hU₀_open.inter hW).inter hO
  have hU'_sub_O : U' ⊆ O := inter_subset_right
  have hφy₀_in_U₀ : φ y₀ ∈ U₀ := by
    have : (⟨φ y₀, mem_range_self y₀⟩ : range φ) ∈ Subtype.val ⁻¹' U₀ := by
      rw [hU₀_eq]
      exact ⟨y₀, Metric.mem_ball_self hr, rfl⟩
    exact this
  have hxU' : φ y₀ ∈ U' := ⟨⟨hφy₀_in_U₀, hxW⟩, hxO⟩
  let ψ : Eu (n - 1) → M := φ ∘ euToBall y₀ r
  have heu_mdiff : ContMDiff (𝓡 (n - 1)) (𝓡 (n - 1)) ∞ (euToBall y₀ r) :=
    (contDiff_euToBall y₀ r).contMDiff
  have hψ_diff : ContMDiff (𝓡 (n - 1)) (𝓡 n) ∞ ψ := hφ_diff.comp heu_mdiff
  have hψ_emb : Topology.IsEmbedding ψ :=
    hφ_emb.comp (isOpenEmbedding_euToBall y₀ hr).isEmbedding
  have hψ_imm : ∀ v, Function.Injective (mfderiv (𝓡 (n - 1)) (𝓡 n) ψ v) := by
    intro v
    have hcomp_mf : mfderiv (𝓡 (n - 1)) (𝓡 n) ψ v =
        (mfderiv (𝓡 (n - 1)) (𝓡 n) φ (euToBall y₀ r v)).comp
          (mfderiv (𝓡 (n - 1)) (𝓡 (n - 1)) (euToBall y₀ r) v) :=
      mfderiv_comp v (hφ_diff.mdifferentiableAt (by simp))
        (heu_mdiff.mdifferentiableAt (by simp))
    rw [hcomp_mf]
    refine (hφ_imm _).comp ?_
    have hball_mdiff : MDifferentiableAt (𝓡 (n - 1)) (𝓡 (n - 1))
        (ballToEu y₀ r) (euToBall y₀ r v) :=
      (((contDiffOn_ballToEu y₀ hr).contDiffAt
        (Metric.isOpen_ball.mem_nhds (euToBall_mem_ball y₀ hr v))).contMDiffAt).mdifferentiableAt
        (by simp)
    have hcomp_inv : mfderiv (𝓡 (n - 1)) (𝓡 (n - 1)) (ballToEu y₀ r ∘ euToBall y₀ r) v =
        (mfderiv (𝓡 (n - 1)) (𝓡 (n - 1)) (ballToEu y₀ r) (euToBall y₀ r v)).comp
          (mfderiv (𝓡 (n - 1)) (𝓡 (n - 1)) (euToBall y₀ r) v) :=
      mfderiv_comp v hball_mdiff (heu_mdiff.mdifferentiableAt (by simp))
    have hid : ballToEu y₀ r ∘ euToBall y₀ r = id := funext (ballToEu_euToBall y₀ hr)
    rw [hid, mfderiv_id] at hcomp_inv
    intro u₁ u₂ hu
    have h1 : ((mfderiv (𝓡 (n - 1)) (𝓡 (n - 1)) (ballToEu y₀ r) (euToBall y₀ r v)).comp
        (mfderiv (𝓡 (n - 1)) (𝓡 (n - 1)) (euToBall y₀ r) v)) u₁ = u₁ :=
      (congrArg (fun L : Eu (n - 1) →L[ℝ] Eu (n - 1) => L u₁) hcomp_inv).symm
    have h2 : ((mfderiv (𝓡 (n - 1)) (𝓡 (n - 1)) (ballToEu y₀ r) (euToBall y₀ r v)).comp
        (mfderiv (𝓡 (n - 1)) (𝓡 (n - 1)) (euToBall y₀ r) v)) u₂ = u₂ :=
      (congrArg (fun L : Eu (n - 1) →L[ℝ] Eu (n - 1) => L u₂) hcomp_inv).symm
    change (mfderiv (𝓡 (n - 1)) (𝓡 (n - 1)) (ballToEu y₀ r) (euToBall y₀ r v))
      ((mfderiv (𝓡 (n - 1)) (𝓡 (n - 1)) (euToBall y₀ r) v) u₁) = u₁ at h1
    change (mfderiv (𝓡 (n - 1)) (𝓡 (n - 1)) (ballToEu y₀ r) (euToBall y₀ r v))
      ((mfderiv (𝓡 (n - 1)) (𝓡 (n - 1)) (euToBall y₀ r) v) u₂) = u₂ at h2
    exact h1.symm.trans ((congrArg (mfderiv (𝓡 (n - 1)) (𝓡 (n - 1)) (ballToEu y₀ r) (euToBall y₀ r v)) hu).trans h2)
  have hC_inter_U' : C ∩ U' = range ψ := by
    have hrange_ψ : range ψ = φ '' Metric.ball y₀ r := by
      rw [Set.range_comp, range_euToBall y₀ hr]
    rw [hrange_ψ, ← hSO]
    ext z
    constructor
    · rintro ⟨⟨hzS, hzO⟩, ⟨⟨hzU₀, hzW⟩, _⟩⟩
      have hz_range : z ∈ range φ := by rw [← hrange]; exact ⟨hzS, hzW⟩
      have : (⟨z, hz_range⟩ : range φ) ∈ Subtype.val ⁻¹' U₀ := hzU₀
      rw [hU₀_eq] at this
      exact this
    · rintro ⟨y, hy_ball, rfl⟩
      have hy_WO : φ y ∈ W ∩ O := hball_sub hy_ball
      have hφy_S : φ y ∈ S0 := by
        have : φ y ∈ S0 ∩ W := by rw [hrange]; exact mem_range_self y
        exact this.1
      have hφy_U₀ : φ y ∈ U₀ := by
        have : (⟨φ y, mem_range_self y⟩ : range φ) ∈ Subtype.val ⁻¹' U₀ := by
          rw [hU₀_eq]
          exact ⟨y, hy_ball, rfl⟩
        exact this
      exact ⟨⟨hφy_S, hy_WO.2⟩, ⟨⟨hφy_U₀, hy_WO.1⟩, hy_WO.2⟩⟩
  exact ⟨U', ψ, hU'_open, hU'_sub_O, hxU', hψ_diff, hψ_emb, hψ_imm, hC_inter_U'⟩

/-- Every integral `m`-varifold is an `m`-varifold (`IsMVarifold m V`). -/
private theorem isMVarifold_of_isIntegralVarifold {n m : ℕ} {M : ClosedManifold n}
    {g : SymTensor n M} {V : Measure (Plane n M)}
    (hV : IsIntegralVarifold m g V) : IsMVarifold m V := by
  refine ⟨hV.1, ?_⟩
  rcases hV.2 with ⟨F, K, hFK, rfl⟩
  let A := canonicalAmbient M
  have htr_cont : Continuous fun P : Plane n M =>
      LinearMap.trace ℝ (Eu A.N) (A.e.image P).starProjection.toLinearMap := by
    have hproj : Continuous fun P : Plane n M => (A.e.image P).starProjection :=
      continuous_snd.comp (continuous_planeEmbed A)
    have hclm : Continuous fun L : Eu A.N →L[ℝ] Eu A.N =>
        LinearMap.trace ℝ (Eu A.N) L.toLinearMap :=
      LinearMap.continuous_of_finiteDimensional
        ((LinearMap.trace ℝ (Eu A.N)).comp (ContinuousLinearMap.coeLM ℝ))
    exact hclm.comp hproj
  have htr_eq : ∀ P : Plane n M,
      LinearMap.trace ℝ (Eu A.N) (A.e.image P).starProjection.toLinearMap =
        (Module.finrank ℝ P.dir : ℝ) := by
    intro P
    have h1 : LinearMap.trace ℝ (Eu A.N) (A.e.image P).starProjection.toLinearMap =
        (Module.finrank ℝ (A.e.image P) : ℝ) := by
      let W : Submodule ℝ (Eu A.N) := A.e.image P
      have hcompl : IsCompl W Wᗮ :=
        ⟨disjoint_iff.mpr (Submodule.inf_orthogonal_eq_bot W),
         codisjoint_iff.mpr (Submodule.sup_orthogonal_of_hasOrthogonalProjection)⟩
      let bW := Module.finBasis ℝ W
      let bO := Module.finBasis ℝ Wᗮ
      let b : Module.Basis (Fin (Module.finrank ℝ W) ⊕ Fin (Module.finrank ℝ Wᗮ)) ℝ (Eu A.N) :=
        (bW.prod bO).map (Submodule.prodEquivOfIsCompl W Wᗮ hcompl)
      rw [LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace, Fintype.sum_sum_type]
      have hL : ∀ i : Fin (Module.finrank ℝ W),
          (LinearMap.toMatrix b b W.starProjection.toLinearMap) (Sum.inl i) (Sum.inl i) = 1 := by
        intro i
        rw [LinearMap.toMatrix_apply]
        have hbi : b (Sum.inl i) = (bW i : Eu A.N) := by
          simp [b, Module.Basis.prod_apply]
        have hproj : W.starProjection.toLinearMap (b (Sum.inl i)) = b (Sum.inl i) := by
          rw [hbi]
          exact Submodule.starProjection_eq_self_iff.mpr (bW i).2
        rw [hproj, b.repr_self, Finsupp.single_eq_same]
      have hR : ∀ j : Fin (Module.finrank ℝ Wᗮ),
          (LinearMap.toMatrix b b W.starProjection.toLinearMap) (Sum.inr j) (Sum.inr j) = 0 := by
        intro j
        rw [LinearMap.toMatrix_apply]
        have hbj : b (Sum.inr j) = (bO j : Eu A.N) := by
          simp [b, Module.Basis.prod_apply]
        have hproj : W.starProjection.toLinearMap (b (Sum.inr j)) = 0 := by
          rw [hbj]
          have hmemO : (bO j : Eu A.N) - 0 ∈ Wᗮ := by simp [(bO j).2]
          exact Submodule.eq_starProjection_of_mem_orthogonal (Submodule.zero_mem W) hmemO
        rw [hproj, map_zero, Finsupp.zero_apply]
      change ∑ a₁, (LinearMap.toMatrix b b W.starProjection.toLinearMap) (Sum.inl a₁) (Sum.inl a₁) +
          ∑ a₂, (LinearMap.toMatrix b b W.starProjection.toLinearMap) (Sum.inr a₂) (Sum.inr a₂) =
        (Module.finrank ℝ W : ℝ)
      simp [hL, hR]
    rw [h1]
    congr 1
    exact (P.dir.equivMapOfInjective (mfderiv (𝓡 n) (𝓡 A.N) A.e.1 P.pt).toLinearMap
      (A.e.2.2.2 P.pt)).finrank_eq.symm
  have hmeas_bad : MeasurableSet ({P : Plane n M | Module.finrank ℝ P.dir ≠ m}) := by
    have heq : {P : Plane n M | Module.finrank ℝ P.dir ≠ m} =
        (fun P : Plane n M => LinearMap.trace ℝ (Eu A.N) (A.e.image P).starProjection.toLinearMap) ⁻¹'
          ({(m : ℝ)}ᶜ) := by
      ext P
      simp [htr_eq P, Nat.cast_inj]
    rw [heq]
    exact (isClosed_singleton.isOpen_compl.preimage htr_cont).measurableSet
  rw [Measure.sum_apply _ hmeas_bad]
  refine ENNReal.tsum_eq_zero.mpr fun j => ?_
  rcases hFK j with ⟨hKj, hinjOn, O, hO, hKO, hF1, hinj⟩
  have hcl : closure (K j) = K j := hKj.isClosed.closure_eq
  have hpiece : IsC1Piece m M (F j) (K j) :=
    ⟨hKj.isClosed.measurableSet,
      (hKj.image_of_continuousOn (hF1.continuousOn.mono hKO)).isClosed.measurableSet,
      hinjOn, O, hO, hcl.symm ▸ hKO, hcl.symm ▸ hKj, hF1, hcl.symm ▸ hinj⟩
  change (Measure.map (tangentPlaneMap (F j))
      ((volume.restrict (K j)).withDensity fun y => ENNReal.ofReal (areaDensity g (F j) y)))
      {P : Plane n M | Module.finrank ℝ P.dir ≠ m} = 0
  rw [Measure.map_apply_of_aemeasurable (hpiece.aemeasurable_tangentPlaneMap g) hmeas_bad]
  have hnull : (volume.restrict (K j))
      ((fun y : Eu m => (⟨F j y, (mfderiv (𝓡 m) (𝓡 n) (F j) y).range⟩ : Plane n M)) ⁻¹'
        {P : Plane n M | Module.finrank ℝ P.dir ≠ m}) = 0 := by
    have hempty : ((fun y : Eu m => (⟨F j y, (mfderiv (𝓡 m) (𝓡 n) (F j) y).range⟩ : Plane n M)) ⁻¹'
        {P : Plane n M | Module.finrank ℝ P.dir ≠ m}) ∩ K j = ∅ := by
      ext y
      simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      intro hne hyK
      apply hne
      have h1 : Module.finrank ℝ (mfderiv (𝓡 m) (𝓡 n) (F j) y).range = Module.finrank ℝ (Eu m) :=
        LinearMap.finrank_range_of_inj (hinj y hyK)
      simpa [finrank_euclideanSpace_fin] using h1
    rw [Measure.restrict_apply' hKj.isClosed.measurableSet, hempty, measure_empty]
  exact withDensity_absolutelyContinuous _ _ hnull

/-- Restricting an integral `m`-varifold `V` to an open neighborhood `O` isolating a closed
subset `C = varifoldSupport V ∩ O` yields an integral `m`-varifold. -/
private theorem isIntegralVarifold_restrict_component {n m : ℕ} {M : ClosedManifold n}
    {g : SymTensor n M} {V : Measure (Plane n M)}
    (hV : IsIntegralVarifold m g V) {C O : Set M}
    (hC : IsClosed C) (hO : IsOpen O) (hSO : varifoldSupport V ∩ O = C) :
    IsIntegralVarifold m g (V.restrict (Plane.pt ⁻¹' O)) := by
  have hO_meas : MeasurableSet (Plane.pt (n := n) (M := M) ⁻¹' O) :=
    (hO.preimage continuous_plane_pt).measurableSet
  have hC_meas : MeasurableSet (Plane.pt (n := n) (M := M) ⁻¹' C) :=
    (hC.preimage continuous_plane_pt).measurableSet
  have hdiff_zero : V (Plane.pt ⁻¹' (O \ C)) = 0 := by
    have hsub : O \ C ⊆ (varifoldSupport V)ᶜ := by
      intro x ⟨hxO, hxC⟩ hxS
      exact hxC (by rw [← hSO]; exact ⟨hxS, hxO⟩)
    have hw0 : V (Plane.pt ⁻¹' (varifoldSupport V)ᶜ) = 0 := by
      have h1 := varifoldWeight_compl_support_eq_zero V
      rw [varifoldWeight, Measure.map_apply continuous_plane_pt.measurable
        (isClosed_varifoldSupport V).isOpen_compl.measurableSet] at h1
      exact h1
    exact le_antisymm ((measure_mono (preimage_mono hsub)).trans hw0.le) bot_le
  have hrest_eq : V.restrict (Plane.pt ⁻¹' O) = V.restrict (Plane.pt ⁻¹' C) := by
    have hCO : C ⊆ O := by rw [← hSO]; exact inter_subset_right
    have hae : (Plane.pt (n := n) (M := M) ⁻¹' C : Set (Plane n M)) =ᵐ[V] Plane.pt ⁻¹' O := by
      refine Filter.eventuallyEqSet_iff.mpr ?_
      have hsymm : symmDiff (Plane.pt (n := n) (M := M) ⁻¹' C) (Plane.pt ⁻¹' O) =
          Plane.pt ⁻¹' (O \ C) := by
        ext P
        simp only [mem_symmDiff, mem_preimage, Set.mem_sdiff]
        exact ⟨fun h => h.elim (fun h1 => absurd (hCO h1.1) h1.2) id, Or.inr⟩
      rw [MeasureTheory.ae_iff]
      have hset : {P : Plane n M | ¬ (P ∈ Plane.pt ⁻¹' C ↔ P ∈ Plane.pt ⁻¹' O)} =
          Plane.pt ⁻¹' (O \ C) := by
        ext P
        simp only [mem_ofPred_eq, mem_preimage, Set.mem_sdiff]
        tauto
      rw [hset]
      exact hdiff_zero
    exact Measure.restrict_congr_set hae.symm
  rw [hrest_eq]
  refine ⟨ne_top_of_le_ne_top hV.1 (Measure.restrict_le_self univ), ?_⟩
  rcases hV.2 with ⟨F, K, hFK, rfl⟩
  refine ⟨F, fun j => K j ∩ F j ⁻¹' C, fun j => ?_, ?_⟩
  · rcases hFK j with ⟨hKj, hinjOn, U, hU, hKU, hF1, himm⟩
    have hcontOn : ContinuousOn (F j) (K j) := hF1.continuousOn.mono hKU
    have hK'_cl : IsClosed {y : K j | F j y.1 ∈ C} :=
      hC.preimage (continuousOn_iff_continuous_domRestrict.mp hcontOn)
    have hK'_comp : IsCompact (K j ∩ F j ⁻¹' C) := by
      have heq : K j ∩ F j ⁻¹' C = Subtype.val '' {y : K j | F j y.1 ∈ C} := by
        ext y
        simp only [mem_inter_iff, mem_preimage, mem_image, mem_ofPred_eq, Subtype.exists]
        exact ⟨fun ⟨hyK, hyC⟩ => ⟨y, hyK, hyC, rfl⟩, fun ⟨_, hyK, hyC, hEq⟩ => hEq ▸ ⟨hyK, hyC⟩⟩
      rw [heq]
      have : CompactSpace (K j) := isCompact_iff_compactSpace.mp hKj
      exact hK'_cl.isCompact.image continuous_subtype_val
    exact ⟨hK'_comp, hinjOn.mono inter_subset_left, U, hU, inter_subset_left.trans hKU,
      hF1, fun y hy => himm y hy.1⟩
  · ext A hA
    rw [Measure.restrict_apply hA, Measure.sum_apply _ (hA.inter hC_meas),
      Measure.sum_apply _ hA]
    refine tsum_congr fun j => ?_
    rcases hFK j with ⟨hKj, hinjOn, U, hU, hKU, hF1, himm⟩
    have hcl : closure (K j) = K j := hKj.isClosed.closure_eq
    have hpiece : IsC1Piece m M (F j) (K j) :=
      ⟨hKj.isClosed.measurableSet,
        (hKj.image_of_continuousOn (hF1.continuousOn.mono hKU)).isClosed.measurableSet,
        hinjOn, U, hU, hcl.symm ▸ hKU, hcl.symm ▸ hKj, hF1, hcl.symm ▸ himm⟩
    have hrest := pieceVarifold_restrict_pt g hpiece hC.measurableSet
    rw [← hrest, Measure.restrict_apply hA]

/-- Restricting a stationary varifold `V` to an open neighborhood `O` isolating a closed
subset `C = varifoldSupport V ∩ O` preserves stationarity. -/
private theorem isStationary_restrict_component {n : ℕ} {M : ClosedManifold n}
    {g : SymTensor n M} (hg : g ∈ Met n M) {V : Measure (Plane n M)}
    (hV : IsStationary g V) {C O : Set M}
    (hC : IsClosed C) (hO : IsOpen O) (hSO : varifoldSupport V ∩ O = C) :
    IsStationary g (V.restrict (Plane.pt ⁻¹' O)) := by
  classical
  have hO_meas : MeasurableSet (Plane.pt (n := n) (M := M) ⁻¹' O) :=
    (hO.preimage continuous_plane_pt).measurableSet
  have hC_meas : MeasurableSet (Plane.pt (n := n) (M := M) ⁻¹' C) :=
    (hC.preimage continuous_plane_pt).measurableSet
  refine ⟨ne_top_of_le_ne_top hV.1 (Measure.restrict_le_self univ), fun Φ hΦ hΦ0 => ?_⟩
  -- Smooth cutoff `χ : M → ℝ` equal to `1` near `C` and `0` near `Oᶜ` via `Ambient.exists_partition M`
  let Ucov : M → Set M := fun p => if p ∈ C then O else Cᶜ
  have hUcov_open : ∀ p, IsOpen (Ucov p) := fun p => by
    dsimp only [Ucov]; split_ifs; exact hO; exact hC.isOpen_compl
  have hUcov_mem : ∀ p, p ∈ Ucov p := fun p => by
    dsimp only [Ucov]; split_ifs with hp
    · rw [← hSO] at hp; exact hp.2
    · exact hp
  obtain ⟨t, ρ, hρ_supp, hρ_sum⟩ := Ambient.exists_partition M Ucov hUcov_open hUcov_mem
  let χ : M → ℝ := fun x => ∑ j ∈ t.attach.filter (fun j => j.1 ∈ C), ρ j x
  have hχ_smooth : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ χ :=
    contMDiff_finsetSum fun j _ => (ρ j).contMDiff
  have hχ_one_nhd : ∀ x ∈ C, ∀ᶠ y in 𝓝 x, χ y = 1 := by
    intro x hxC
    have hzero : ∀ j ∈ t.attach.filter (fun j => j.1 ∉ C), ∀ᶠ y in 𝓝 x, ρ j y = 0 := by
      intro j hj
      have hjC : j.1 ∉ C := (Finset.mem_filter.mp hj).2
      have hsub : tsupport (ρ j) ⊆ Cᶜ := by
        have h1 := hρ_supp j
        dsimp only [Ucov] at h1
        rwa [ite_eq_right hjC] at h1
      exact notMem_tsupport_iff_eventuallyEq.mp fun hx' => hsub hx' hxC
    have hall : ∀ᶠ y in 𝓝 x, ∀ j ∈ t.attach.filter (fun j => j.1 ∉ C), ρ j y = 0 :=
      (Filter.eventually_all_finset _).2 hzero
    filter_upwards [hall] with y hy
    have hsplit : ∑ j : t, ρ j y =
        (∑ j ∈ t.attach.filter (fun j => j.1 ∈ C), ρ j y) +
        (∑ j ∈ t.attach.filter (fun j => j.1 ∉ C), ρ j y) := by
      simpa using (Finset.sum_filter_add_sum_filter_not t.attach (fun j : t => j.1 ∈ C)
        (fun j => ρ j y)).symm
    have hsum2 : ∑ j ∈ t.attach.filter (fun j => j.1 ∉ C), ρ j y = 0 :=
      Finset.sum_eq_zero hy
    have htot := hρ_sum y
    linarith
  have hχ_zero_nhd : ∀ x ∈ Oᶜ, ∀ᶠ y in 𝓝 x, χ y = 0 := by
    intro x hxO
    have hzero : ∀ j ∈ t.attach.filter (fun j => j.1 ∈ C), ∀ᶠ y in 𝓝 x, ρ j y = 0 := by
      intro j hj
      have hjC : j.1 ∈ C := (Finset.mem_filter.mp hj).2
      have hsub : tsupport (ρ j) ⊆ O := by
        have h1 := hρ_supp j
        dsimp only [Ucov] at h1
        rwa [ite_eq_left hjC] at h1
      exact notMem_tsupport_iff_eventuallyEq.mp fun hx' => hxO (hsub hx')
    have hall : ∀ᶠ y in 𝓝 x, ∀ j ∈ t.attach.filter (fun j => j.1 ∈ C), ρ j y = 0 :=
      (Filter.eventually_all_finset _).2 hzero
    filter_upwards [hall] with y hy
    exact Finset.sum_eq_zero hy
  let Ψ : ℝ × M → M := fun p => Φ (χ p.2 * p.1, p.2)
  have hΨ_smooth : ContMDiff (𝓘(ℝ).prod (𝓡 n)) (𝓡 n) ∞ Ψ :=
    hΦ.comp (((hχ_smooth.comp contMDiff_snd).mul contMDiff_fst).prodMk contMDiff_snd)
  have hΨ0 : ∀ x, Ψ (0, x) = x := fun x => by simp [Ψ, hΦ0]
  have hstat := hV.2 Ψ hΨ_smooth hΨ0
  -- Compare `∫ planeJacobian Ψ ∂V` with `∫ planeJacobian Φ ∂(V.restrict (Plane.pt ⁻¹' O)) + const`
  have hjac_congr : ∀ {f₁ f₂ : M → M} {P : Plane n M}, f₁ =ᶠ[𝓝 P.pt] f₂ →
      planeJacobian g f₁ P = planeJacobian g f₂ P := by
    intro f₁ f₂ P hev
    have hpt : f₁ P.pt = f₂ P.pt := hev.self_of_nhds
    have hmf : mfderiv (𝓡 n) (𝓡 n) f₁ P.pt = mfderiv (𝓡 n) (𝓡 n) f₂ P.pt := hev.mfderiv_eq
    have hgram : ∀ {x y : M} (hxy : x = y)
        {L₁ : TangentSpace (𝓡 n) P.pt →L[ℝ] TangentSpace (𝓡 n) x}
        {L₂ : TangentSpace (𝓡 n) P.pt →L[ℝ] TangentSpace (𝓡 n) y},
        HEq L₁ L₂ →
        gram g x (fun i => L₁ (Module.finBasis ℝ P.dir i)) =
          gram g y (fun i => L₂ (Module.finBasis ℝ P.dir i)) := by
      rintro x _ rfl L₁ _ rfl; rfl
    unfold planeJacobian
    congr 1; congr 1; congr 1
    exact hgram hpt (by rw [hmf]; rfl)
  have hjac_C : ∀ (s : ℝ) (P : Plane n M), P.pt ∈ C →
      planeJacobian g (fun x => Ψ (s, x)) P = planeJacobian g (fun x => Φ (s, x)) P := by
    intro s P hPC
    refine hjac_congr ?_
    filter_upwards [hχ_one_nhd P.pt hPC] with y hy
    simp [Ψ, hy]
  have hjac_Oc : ∀ (s : ℝ) (P : Plane n M), P.pt ∈ Oᶜ →
      planeJacobian g (fun x => Ψ (s, x)) P = 1 := by
    intro s P hPO
    rw [← Sums.planeJacobian_of_eq_id hg (fun _ => rfl) P]
    refine hjac_congr ?_
    filter_upwards [hχ_zero_nhd P.pt hPO] with y hy
    simp [Ψ, hy, hΦ0]
  have hdiff_zero : V (Plane.pt ⁻¹' (O \ C)) = 0 := by
    have hsub : O \ C ⊆ (varifoldSupport V)ᶜ := by
      intro x ⟨hxO, hxC⟩ hxS
      exact hxC (by rw [← hSO]; exact ⟨hxS, hxO⟩)
    have hw0 : V (Plane.pt ⁻¹' (varifoldSupport V)ᶜ) = 0 := by
      have h1 := varifoldWeight_compl_support_eq_zero V
      rw [varifoldWeight, Measure.map_apply continuous_plane_pt.measurable
        (isClosed_varifoldSupport V).isOpen_compl.measurableSet] at h1
      exact h1
    exact le_antisymm ((measure_mono (preimage_mono hsub)).trans hw0.le) bot_le
  have : IsFiniteMeasure V := ⟨hV.1.lt_top⟩
  by_cases hV0 : V = 0
  · subst hV0
    simp only [Measure.restrict_zero, integral_zero_measure]
    exact hasDerivAt_const 0 0
  have hsplit : ∀ᶠ s in 𝓝 (0 : ℝ),
      (∫ P, planeJacobian g (fun x => Ψ (s, x)) P ∂V) =
      (∫ P, planeJacobian g (fun x => Φ (s, x)) P ∂(V.restrict (Plane.pt ⁻¹' O))) +
        V.real (Plane.pt ⁻¹' Oᶜ) := by
    filter_upwards [Sums.eventually_integrable hg hV0 hV hΨ_smooth hΨ0] with s hΨ_int
    have h1 := integral_add_compl hO_meas hΨ_int
    rw [← h1]
    congr 1
    · refine setIntegral_congr_ae hO_meas ?_
      have hae : ∀ᵐ P ∂V, P ∉ Plane.pt ⁻¹' (O \ C) :=
        compl_mem_ae_iff.mpr (by simpa using hdiff_zero)
      filter_upwards [hae] with P hP hPO
      have hPC : P.pt ∈ C := by
        by_contra hnot
        exact hP ⟨hPO, hnot⟩
      exact hjac_C s P hPC
    · have h2 : ∫ P in (Plane.pt ⁻¹' O)ᶜ, planeJacobian g (fun x => Ψ (s, x)) P ∂V =
          ∫ P in (Plane.pt ⁻¹' O)ᶜ, (1 : ℝ) ∂V :=
        setIntegral_congr_fun hO_meas.compl fun P hP => hjac_Oc s P hP
      rw [h2, setIntegral_const, smul_eq_mul, mul_one]
      rfl
  have hconst : HasDerivAt (fun _ : ℝ => V.real (Plane.pt ⁻¹' Oᶜ)) 0 0 := hasDerivAt_const 0 _
  have hsub := hstat.sub hconst
  rw [sub_zero] at hsub
  refine hsub.congr_of_eventuallyEq ?_
  filter_upwards [hsplit] with s hs
  dsimp only [Pi.sub_apply]
  rw [hs, add_sub_cancel_right]

/-- Given an injective linear map `L : Eu m →L[ℝ] Eu N`, there is a continuous linear left inverse
`P : Eu N →L[ℝ] Eu m` with `P.comp L = id`. -/
private theorem exists_clm_left_inverse {m N : ℕ} (L : Eu m →L[ℝ] Eu N)
    (hL : Function.Injective L) :
    ∃ P : Eu N →L[ℝ] Eu m, P.comp L = ContinuousLinearMap.id ℝ (Eu m) := by
  have hker : LinearMap.ker L.toLinearMap = ⊥ := LinearMap.ker_eq_bot.mpr hL
  obtain ⟨P0, hP0⟩ := L.toLinearMap.exists_leftInverse_of_injective hker
  refine ⟨P0.toContinuousLinearMap, ?_⟩
  apply ContinuousLinearMap.ext
  intro v
  exact LinearMap.congr_fun hP0 v

/-- Smooth `ClosedManifold (n - 1)` structure and embedded minimal immersion `f : S → M`
on a single connected component `C` of `varifoldSupport V` under `HasOptimalRegularity g V`
(`3 ≤ n ≤ 7`). -/
private theorem exists_embeddedMinimal_of_component {n : ℕ} {M : ClosedManifold n}
    (_hn3 : 3 ≤ n) (hn7 : n ≤ 7)
    {g : SymTensor n M} (hg : g ∈ Met n M) {V : Measure (Plane n M)}
    (hreg : HasOptimalRegularity g V)
    {C O : Set M} (hC_closed : IsClosed C) (hC_conn : IsConnected C)
    (hO_open : IsOpen O) (hCO : C ⊆ O) (hSO : varifoldSupport V ∩ O = C) :
    ∃ (S : ClosedManifold (n - 1)) (f : S → M),
      IsEmbeddedMinimal g S f ∧ range f = C := by
  let m : ℕ := n - 1
  have hC_sub_S0 : C ⊆ varifoldSupport V := by rw [← hSO]; exact inter_subset_left
  -- For each `x : C`, choose an optimal regularity chart `(W_x, φ_x)` at `x.1`
  have hchart_ex : ∀ x : C, ∃ (W : Set M) (φ : Eu m → M),
      IsOpen W ∧ x.1 ∈ W ∧
      ContMDiff (𝓡 m) (𝓡 n) ∞ φ ∧
      Topology.IsEmbedding φ ∧
      (∀ y, Function.Injective (mfderiv (𝓡 m) (𝓡 n) φ y)) ∧
      varifoldSupport V ∩ W = range φ ∧
      (range φ ⊆ C) ∧
      ∀ (F : ℝ × Eu m → M) (K : Set (Eu m)),
        ContMDiff (𝓘(ℝ).prod (𝓡 m)) (𝓡 n) ∞ F →
        (∀ y, F (0, y) = φ y) →
        IsCompact K → (∀ s y, y ∉ K → F (s, y) = φ y) →
        HasDerivAt (fun s => ∫ y in K, areaDensity g (fun z => F (s, z)) y) 0 0 := by
    intro x
    rcases optimal_regularity_chart hn7 hreg (hC_sub_S0 x.2) with
      ⟨W, φ, hW, hxW, hφ_diff, hφ_emb, hφ_imm, hrange, hcrit⟩
    have hrange_sub_C : range φ ⊆ C := by
      have hconn_r : IsConnected (range φ) :=
        isConnected_range hφ_diff.continuous
      have hx_r : x.1 ∈ range φ := by rw [← hrange]; exact ⟨hC_sub_S0 x.2, hxW⟩
      have hsub_S0 : range φ ⊆ varifoldSupport V := by
        rw [← hrange]; exact inter_subset_left
      -- `C` is clopen inside `varifoldSupport V`: `C = varifoldSupport V ∩ O` and `C` is closed
      have hpre_open : IsOpen (φ ⁻¹' O) := hO_open.preimage hφ_diff.continuous
      have hpre_closed : IsClosed (φ ⁻¹' C) := hC_closed.preimage hφ_diff.continuous
      have hpre_eq : φ ⁻¹' C = φ ⁻¹' O := by
        ext y
        simp only [mem_preimage]
        constructor
        · exact fun hy => hCO hy
        · intro hyO
          have hyS : φ y ∈ varifoldSupport V := hsub_S0 (mem_range_self y)
          rw [← hSO]; exact ⟨hyS, hyO⟩
      have hclopen : IsClopen (φ ⁻¹' C) := ⟨hpre_closed, hpre_eq ▸ hpre_open⟩
      have hne : (φ ⁻¹' C).Nonempty := by
        rcases hx_r with ⟨y₀, hy₀⟩
        exact ⟨y₀, by rw [mem_preimage, hy₀]; exact x.2⟩
      have huniv : φ ⁻¹' C = univ := (isClopen_iff.mp hclopen).resolve_left hne.ne_empty
      rintro _ ⟨y, rfl⟩
      have : y ∈ φ ⁻¹' C := by rw [huniv]; trivial
      exact this
    exact ⟨W, φ, hW, hxW, hφ_diff, hφ_emb, hφ_imm, hrange, hrange_sub_C, hcrit⟩
  choose W φ hW hxW hφ_diff hφ_emb hφ_imm hrange hrange_sub hcrit using hchart_ex
  -- Build the `OpenPartialHomeomorph C (Eu m)` chart at each `x : C`
  have hC_inter_W : ∀ x : C, C ∩ W x = range (φ x) := fun x => by
    ext z
    constructor
    · rintro ⟨hzC, hzW⟩
      rw [← hrange x]; exact ⟨hC_sub_S0 hzC, hzW⟩
    · intro hz
      refine ⟨hrange_sub x hz, ?_⟩
      rw [← hrange x] at hz; exact hz.2
  let ι : ∀ x : C, Eu m → C := fun x y => ⟨φ x y, hrange_sub x (mem_range_self y)⟩
  have hι_emb : ∀ x : C, Topology.IsEmbedding (ι x) := fun x =>
    Topology.IsEmbedding.of_comp ((hφ_diff x).continuous.subtype_mk _)
      continuous_subtype_val (hφ_emb x)
  have hι_range : ∀ x : C, range (ι x) = Subtype.val ⁻¹' W x := fun x => by
    ext z
    constructor
    · rintro ⟨y, rfl⟩
      have : φ x y ∈ C ∩ W x := by rw [hC_inter_W x]; exact mem_range_self y
      exact this.2
    · intro hz
      have : z.1 ∈ range (φ x) := by rw [← hC_inter_W x]; exact ⟨z.2, hz⟩
      rcases this with ⟨y, hy⟩
      exact ⟨y, Subtype.ext hy⟩
  have hι_open : ∀ x : C, Topology.IsOpenEmbedding (ι x) := fun x =>
    ⟨hι_emb x, by rw [hι_range x]; exact (hW x).preimage continuous_subtype_val⟩
  let e : C → OpenPartialHomeomorph C (Eu m) := fun x =>
    (hι_open x).toOpenPartialHomeomorph (ι x) |>.symm
  have he_source : ∀ x : C, (e x).source = Subtype.val ⁻¹' W x := fun x => by
    simp [e, Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target, hι_range]
  have he_target : ∀ x : C, (e x).target = univ := fun x => rfl
  have he_symm : ∀ x : C, ∀ y : Eu m, (e x).symm y = ι x y := fun x y => rfl
  have he_mem : ∀ x : C, x ∈ (e x).source := fun x => by
    rw [he_source x]; exact hxW x
  let instCS : ChartedSpace (Eu m) C :=
    { atlas := range e
      chartAt := e
      mem_chart_source := he_mem
      chart_mem_atlas := mem_range_self }
  -- Smoothness of transition maps via `canonicalAmbient M` + `exists_smooth_inverse`
  let A := canonicalAmbient M
  have htrans : ∀ x y : C, ContDiffOn ℝ ∞ ((e y) ∘ (e x).symm)
      (((e x).symm.trans (e y)).source) := by
    intro x y u₀ hu₀
    have hu₀_src : (e x).symm u₀ ∈ (e y).source := hu₀.2
    let v₀ : Eu m := (e y) ((e x).symm u₀)
    let Fx : Eu m → Eu A.N := fun u => A.e.1 (φ x u)
    let Fy : Eu m → Eu A.N := fun v => A.e.1 (φ y v)
    have hFx : ContDiff ℝ ∞ Fx := (A.e.2.1.comp (hφ_diff x)).contDiff
    have hFy : ContDiff ℝ ∞ Fy := (A.e.2.1.comp (hφ_diff y)).contDiff
    have hFy_imm : Function.Injective (fderiv ℝ Fy v₀) := by
      have hmf : mfderiv (𝓡 m) (𝓡 A.N) Fy v₀ =
          (mfderiv (𝓡 n) (𝓡 A.N) A.e.1 (φ y v₀)).comp (mfderiv (𝓡 m) (𝓡 n) (φ y) v₀) :=
        mfderiv_comp v₀ (A.e.2.1.mdifferentiableAt (by simp))
          ((hφ_diff y).mdifferentiableAt (by simp))
      have hinj_mf : Function.Injective (mfderiv (𝓡 m) (𝓡 A.N) Fy v₀) := by
        rw [hmf]
        exact (A.e.2.2.2 (φ y v₀)).comp (hφ_imm y v₀)
      intro u₁ u₂ hu
      have h1 : mfderiv (𝓡 m) (𝓡 A.N) Fy v₀ ((NormedSpace.fromTangentSpace v₀).symm u₁) =
          mfderiv (𝓡 m) (𝓡 A.N) Fy v₀ ((NormedSpace.fromTangentSpace v₀).symm u₂) := by
        simp only [mfderiv_eq_fderiv, ContinuousLinearMap.comp_apply,
          ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]
        exact congrArg _ hu
      exact (NormedSpace.fromTangentSpace v₀).symm.injective (hinj_mf h1)
    obtain ⟨P, hPL⟩ := exists_clm_left_inverse (fderiv ℝ Fy v₀) hFy_imm
    let τ : Eu m → Eu m := fun v => P (Fy v)
    have hτ_diff : ContDiff ℝ ∞ τ := P.contDiff.comp hFy
    have hτ_imm : Function.Injective (fderiv ℝ τ v₀) := by
      have hfd : fderiv ℝ τ v₀ = P.comp (fderiv ℝ Fy v₀) :=
        (P.hasFDerivAt.comp v₀ (hFy.differentiable (by simp) v₀).hasFDerivAt).fderiv
      rw [hfd, hPL]
      exact Function.injective_id
    obtain ⟨inv_e, hv₀_src, hinv_eq, _, hinv_symm⟩ :=
      exists_smooth_inverse (Eventually.of_forall fun v => hτ_diff.contDiffAt) hτ_imm
    have hcont_tr : ContinuousAt (e y ∘ (e x).symm) u₀ := by
      have h1 : ContinuousAt (e y) ((e x).symm u₀) := (e y).continuousAt hu₀_src
      have h2 : ContinuousAt (e x).symm u₀ := (e x).symm.continuousAt (by simp [e])
      exact h1.comp h2
    have hev_eq : (e y ∘ (e x).symm) =ᶠ[𝓝 u₀] (fun u => inv_e.symm (P (Fx u))) := by
      filter_upwards [hcont_tr.eventually (inv_e.open_source.mem_nhds hv₀_src),
        ((e y).open_source.preimage (hι_open x).continuous).mem_nhds hu₀_src] with u hu1 hu2
      have hφ_eq : φ y ((e y) ((e x).symm u)) = φ x u := by
        have h1 : (e y).symm ((e y) ((e x).symm u)) = (e x).symm u := (e y).left_inv hu2
        exact congrArg Subtype.val h1
      have hτ_eq : inv_e ((e y ∘ (e x).symm) u) = P (Fx u) := by
        rw [hinv_eq _ hu1]
        change P (A.e.1 (φ y ((e y) ((e x).symm u)))) = P (A.e.1 (φ x u))
        rw [hφ_eq]
      exact (inv_e.left_inv hu1).symm.trans (congrArg inv_e.symm hτ_eq)
    have htarget : P (Fx u₀) ∈ inv_e.target := by
      have hφ_eq₀ : φ y v₀ = φ x u₀ := congrArg Subtype.val ((e y).left_inv hu₀_src)
      have : inv_e v₀ = P (Fx u₀) := by
        rw [hinv_eq v₀ hv₀_src]
        change P (A.e.1 (φ y v₀)) = P (A.e.1 (φ x u₀))
        rw [hφ_eq₀]
      rw [← this]
      exact inv_e.map_source hv₀_src
    have hsmooth_rhs : ContDiffAt ℝ ∞ (fun u => inv_e.symm (P (Fx u))) u₀ :=
      (hinv_symm _ htarget).1.comp u₀ (P.contDiff.comp hFx).contDiffAt
    exact (hsmooth_rhs.congr_of_eventuallyEq hev_eq).contDiffWithinAt
  have : HasGroupoid C (contDiffGroupoid ∞ (𝓡 m)) := by
    refine ⟨fun {e₁ e₂} he₁ he₂ => ?_⟩
    rcases he₁ with ⟨x, rfl⟩
    rcases he₂ with ⟨y, rfl⟩
    constructor
    · simpa [contDiffGroupoid, contDiffPregroupoid] using htrans x y
    · simpa [contDiffGroupoid, contDiffPregroupoid] using htrans y x
  have instMan : IsManifold (𝓡 m) ∞ C := ⟨⟩
  have : CompactSpace C := isCompact_iff_compactSpace.mp hC_closed.isCompact
  have : Nonempty C := hC_conn.nonempty.to_subtype
  have : ConnectedSpace C := Subtype.connectedSpace hC_conn
  let S : ClosedManifold m := { carrier := C }
  let f : S → M := Subtype.val
  have hf_smooth : ContMDiff (𝓡 m) (𝓡 n) ∞ f := by
    intro x
    rw [contMDiffAt_iff_source_of_mem_source (mem_chart_source (Eu m) x)]
    have heq : f ∘ (extChartAt (𝓡 m) x).symm = φ x := funext fun y => rfl
    rw [heq]
    simp only [modelWithCornersSelf_coe, range_id, contMDiffWithinAt_univ]
    exact (hφ_diff x).contMDiffAt
  have hf_imm : ∀ x : S, Function.Injective (mfderiv (𝓡 m) (𝓡 n) f x) := by
    intro x
    have hcomp : f ∘ (e x).symm = φ x := funext fun y => rfl
    have hmem_tgt : (e x) x ∈ (chartAt (Eu m) x).target := by
      change (e x) x ∈ (e x).target
      rw [he_target]; trivial
    have hsymm_mdiff : MDifferentiableAt (𝓡 m) (𝓡 m) (e x).symm ((e x) x) :=
      (contMDiffAt_chart_symm S x hmem_tgt).mdifferentiableAt (by simp)
    have hleft : (e x).symm ((e x) x) = x := (e x).left_inv (he_mem x)
    have hmf_f : MDifferentiableAt (𝓡 m) (𝓡 n) f ((e x).symm ((e x) x)) := by
      rw [hleft]; exact (hf_smooth x).mdifferentiableAt (by simp)
    have h1 : mfderiv (𝓡 m) (𝓡 n) (φ x) ((e x) x) =
        (mfderiv (𝓡 m) (𝓡 n) f ((e x).symm ((e x) x))).comp
          (mfderiv (𝓡 m) (𝓡 m) (e x).symm ((e x) x)) := by
      rw [← hcomp]
      exact mfderiv_comp ((e x) x) hmf_f hsymm_mdiff
    have h2 := hφ_imm x ((e x) x)
    rw [h1, hleft] at h2
    have hsurj : Function.Surjective (mfderiv (𝓡 m) (𝓡 m) (e x).symm ((e x) x)) :=
      (bijective_mfderiv_chart_symm S x hmem_tgt).2
    intro v₁ v₂ hv
    obtain ⟨w₁, rfl⟩ := hsurj v₁
    obtain ⟨w₂, rfl⟩ := hsurj v₂
    exact congrArg _ (h2 hv)
  -- Prove `IsMinimalImmersion g S f` via `Base.exists_minimal_region` + `exists_partition` + `IsLocalMin`!
  obtain ⟨B⟩ := nonempty_ambient S
  let 𝓑 : Base M S :=
    { A := A
      B := B
      g₀ := g
      metric_mem := hg
      f₀ := f
      smooth := hf_smooth
      immersion := hf_imm }
  obtain ⟨U_min, hU_min, r_min, hr_min, hmin⟩ := 𝓑.exists_minimal_region
  obtain ⟨U_reg, hU_reg, r_reg, hr_reg, hreg_B⟩ := 𝓑.exists_region
  have hg_min : g ∈ U_min := mem_of_mem_nhds hU_min
  have hg_reg : g ∈ U_reg := mem_of_mem_nhds hU_reg
  have : IsFiniteMeasure (𝓑.B.vol 𝓑.pull) := isFiniteMeasure_area 𝓑.pull
  have hcrit_all : ∀ ψ : Smth S (Eu 𝓑.A.N),
      fderiv ℝ (𝓑.B.lagEnergy (𝓑.B.vol 𝓑.pull) (𝓑.lag g)) 0 (𝓑.B.toJet (Eu 𝓑.A.N) ψ) = 0 := by
    intro ψ
    obtain ⟨t, ρ, hρ_supp, hρ_sum⟩ := Ambient.exists_partition S
      (fun p => (chartAt (Eu m) p).source)
      (fun p => (chartAt (Eu m) p).open_source)
      (fun p => mem_chart_source (Eu m) p)
    let ψ_part : t → Smth S (Eu 𝓑.A.N) := fun j =>
      ⟨fun x => ρ j x • ψ x, (ρ j).contMDiff.smul ψ.contMDiff⟩
    have hψ_sum_apply : ∀ (s : Finset t) (x : S),
        (∑ j ∈ s, ψ_part j) x = ∑ j ∈ s, ψ_part j x := by
      intro s x
      induction s using Finset.cons_induction with
      | empty => rfl
      | cons a s ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons]
        change ψ_part a x + (∑ j ∈ s, ψ_part j) x = _
        rw [ih]
    have hψ_sum : ψ = ∑ j : t, ψ_part j := by
      apply ContMDiffMap.ext
      intro x
      rw [hψ_sum_apply]
      change ψ x = ∑ j : t, ρ j x • ψ x
      rw [← Finset.sum_smul, hρ_sum x, one_smul]
    have hjet_sum : 𝓑.B.toJet (Eu 𝓑.A.N) ψ = ∑ j : t, 𝓑.B.toJet (Eu 𝓑.A.N) (ψ_part j) := by
      rw [hψ_sum, map_sum]
    rw [hjet_sum, map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    -- Show `fderiv (lagEnergy) 0 (toJet (ψ_part j)) = 0` via `IsLocalMin` + `hcrit j.1`!
    let u : Smth S (Eu 𝓑.A.N) := ψ_part j
    let p : S := j.1
    have hu_supp : tsupport u ⊆ (e p).source := by
      refine (tsupport_smul_subset_left (ρ j) ψ).trans (hρ_supp j)
    let Mj : ℝ := max (‖𝓑.B.toJet (Eu 𝓑.A.N) u‖) 1
    have hMj_pos : 0 < Mj := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    let δ : ℝ := r_reg / (2 * Mj)
    have hδ_pos : 0 < δ := by positivity
    obtain ⟨θ, hθ_diff, hθ0, hθ1, hθ_bd⟩ := exists_bounded_time hδ_pos zero_le_one ℝ
    have hθ_abs : ∀ s : ℝ, |θ s| < r_reg / Mj := fun s => by
      have h1 : ‖θ s • (1 : ℝ)‖ < δ := hθ_bd s 1 (by simp)
      simp only [smul_eq_mul, mul_one, Real.norm_eq_abs] at h1
      calc |θ s| < r_reg / (2 * Mj) := h1
        _ < r_reg / Mj := by
          rw [div_lt_div_iff₀ (by positivity) hMj_pos]
          nlinarith
    have hjet_small : ∀ (s : ℝ) (x : S), ‖𝓑.B.jet1 (θ s • u) x‖ < r_reg := fun s x => by
      have h1 : ‖𝓑.B.jet1 (θ s • u) x‖ ≤ ‖𝓑.B.toJet (Eu 𝓑.A.N) (θ s • u)‖ :=
        𝓑.B.norm_jet1_le _ x
      have h2 : ‖𝓑.B.toJet (Eu 𝓑.A.N) (θ s • u)‖ = |θ s| * ‖𝓑.B.toJet (Eu 𝓑.A.N) u‖ := by
        rw [map_smul, norm_smul, Real.norm_eq_abs]
      calc ‖𝓑.B.jet1 (θ s • u) x‖ ≤ |θ s| * ‖𝓑.B.toJet (Eu 𝓑.A.N) u‖ := h2 ▸ h1
        _ ≤ |θ s| * Mj := mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg _)
        _ < (r_reg / Mj) * Mj := mul_lt_mul_of_pos_right (hθ_abs s) hMj_pos
        _ = r_reg := div_mul_cancel₀ r_reg hMj_pos.ne'
    have hgraph_O1 : ∀ (s : ℝ) (x : S), 𝓑.graph (θ s • u) x ∈ 𝓑.A.O₁ := fun s x => by
      have h1 := (hreg_B g hg_reg x (𝓑.B.jet1 (θ s • u : Smth S (Eu 𝓑.A.N)) x) (hjet_small s x)).1
      simpa only [𝓑.position_jet1] using h1
    have hquot_gt : ∀ (s : ℝ) (x : S),
        1 / 2 < 𝓑.quot g x (𝓑.B.jet1 (θ s • u : Smth S (Eu 𝓑.A.N)) x) := fun s x =>
      (hreg_B g hg_reg x (𝓑.B.jet1 (θ s • u : Smth S (Eu 𝓑.A.N)) x) (hjet_small s x)).2
    let Fvar : ℝ × S → M := fun q => 𝓑.A.ρ (𝓑.graph (θ q.1 • u) q.2)
    have hFvar_smooth : ContMDiff (𝓘(ℝ).prod (𝓡 m)) (𝓡 n) ∞ Fvar := by
      have hG_smooth : ContMDiff (𝓘(ℝ).prod (𝓡 m)) (𝓡 𝓑.A.N) ∞
          fun q : ℝ × S => 𝓑.F₀ q.2 + θ q.1 • 𝓑.P q.2 (u q.2) := by
        refine (𝓑.F₀.contMDiff.comp contMDiff_snd).add ?_
        exact (hθ_diff.contMDiff.comp contMDiff_fst).smul
          (𝓑.P.contMDiff.clm_apply u.contMDiff |>.comp contMDiff_snd)
      have hG_eq : (fun q : ℝ × S => 𝓑.graph (θ q.1 • u) q.2) =
          fun q : ℝ × S => 𝓑.F₀ q.2 + θ q.1 • 𝓑.P q.2 (u q.2) := by
        funext ⟨s, x⟩
        change 𝓑.F₀ x + 𝓑.P x (θ s • u x) = 𝓑.F₀ x + θ s • 𝓑.P x (u x)
        rw [map_smul]
      rw [show Fvar = fun q => 𝓑.A.ρ (𝓑.F₀ q.2 + θ q.1 • 𝓑.P q.2 (u q.2)) from by
        funext q; change 𝓑.A.ρ (𝓑.graph (θ q.1 • u) q.2) = _; rw [congrFun hG_eq q]]
      intro q
      have hmem : 𝓑.F₀ q.2 + θ q.1 • 𝓑.P q.2 (u q.2) ∈ 𝓑.A.O₁ := by
        rw [← congrFun hG_eq q]; exact hgraph_O1 q.1 q.2
      exact (𝓑.A.contMDiffAt_ρ hmem).comp q (hG_smooth q)
    have hFvar0 : ∀ x : S, Fvar (0, x) = f x := fun x => by
      change 𝓑.A.ρ (𝓑.F₀ x + 𝓑.P x (θ 0 • u x)) = f x
      rw [hθ0, zero_smul, map_zero, add_zero]
      exact 𝓑.A.retract (f x)
    have hFvar_out : ∀ (s : ℝ) (x : S), x ∉ tsupport u → Fvar (s, x) = f x := fun s x hx => by
      have hux : u x = 0 := image_eq_zero_of_notMem_tsupport hx
      change 𝓑.A.ρ (𝓑.F₀ x + 𝓑.P x (θ s • u x)) = f x
      rw [hux, smul_zero, map_zero, add_zero]
      exact 𝓑.A.retract (f x)
    -- Step A: `HasDerivAt (fun s => (areaMeasure g S (fun x => Fvar (s, x))).real univ) 0 0` from `hcrit p`!
    have harea_deriv : HasDerivAt (fun s => (areaMeasure g S fun x => Fvar (s, x)).real univ) 0 0 := by
      let K_S : Set S := tsupport u
      have hKS_cl : IsClosed K_S := isClosed_tsupport u
      have hKS_comp : IsCompact K_S := hKS_cl.isCompact
      have hKS_sub : K_S ⊆ (e p).source := hu_supp
      let K_eu : Set (Eu m) := (e p) '' K_S
      have hKeu_comp : IsCompact K_eu :=
        hKS_comp.image_of_continuousOn ((e p).continuousOn.mono hKS_sub)
      let F_eu : ℝ × Eu m → M := fun q => Fvar (q.1, (e p).symm q.2)
      have hFeu_smooth : ContMDiff (𝓘(ℝ).prod (𝓡 m)) (𝓡 n) ∞ F_eu :=
        hFvar_smooth.comp (contMDiff_fst.prodMk
          (fun y => (contMDiffAt_chart_symm S p (show y.2 ∈ (e p).target by rw [he_target]; trivial)).comp
            y contMDiffAt_snd))
      have hFeu0 : ∀ y, F_eu (0, y) = φ p y := fun y => hFvar0 ((e p).symm y)
      have hFeu_out : ∀ s y, y ∉ K_eu → F_eu (s, y) = φ p y := fun s y hy => by
        refine hFvar_out s ((e p).symm y) ?_
        intro hmem
        apply hy
        refine ⟨(e p).symm y, hmem, (e p).right_inv (by rw [he_target]; trivial)⟩
      have hcrit_eu := hcrit p F_eu K_eu hFeu_smooth hFeu0 hKeu_comp hFeu_out
      have hsplit_area : ∀ s : ℝ, (areaMeasure g S fun x => Fvar (s, x)).real univ =
          (areaMeasure g S f).real K_Sᶜ + ∫ y in K_eu, areaDensity g (fun z => F_eu (s, z)) y := by
        intro s
        have hFs : ContMDiff (𝓡 m) (𝓡 n) ∞ fun x => Fvar (s, x) :=
          hFvar_smooth.comp (contMDiff_const.prodMk contMDiff_id)
        have hmeas_Ks : MeasurableSet[borel S] K_S :=
          letI : MeasurableSpace S := borel S
          haveI : BorelSpace S := ⟨rfl⟩
          hKS_cl.measurableSet
        have hcompl_eq : areaMeasure g S (fun x => Fvar (s, x)) K_Sᶜ = areaMeasure g S f K_Sᶜ := by
          have hrest_eq : (areaMeasure g S fun x => Fvar (s, x)).restrict K_Sᶜ =
              (areaMeasure g S f).restrict K_Sᶜ := by
            refine measure_ext_of_local S (fun q => (chartAt (Eu m) q).source)
              (fun q => (chartAt (Eu m) q).open_source.mem_nhds (mem_chart_source _ q))
              (fun q =>
                letI : MeasurableSpace S := borel S
                haveI : BorelSpace S := ⟨rfl⟩
                (chartAt (Eu m) q).open_source.measurableSet)
              fun q A hA hAq => ?_
            rw [Measure.restrict_apply hA, Measure.restrict_apply hA,
              isAreaMeasure_areaMeasure g S hFs q _ (hA.inter hmeas_Ks.compl)
                (inter_subset_left.trans hAq),
              isAreaMeasure_areaMeasure g S hf_smooth q _ (hA.inter hmeas_Ks.compl)
                (inter_subset_left.trans hAq)]
            refine setLIntegral_congr_fun (measurableSet_chart_image S q _ (hA.inter hmeas_Ks.compl)
              (inter_subset_left.trans hAq)) fun y hy => ?_
            rcases hy with ⟨x, ⟨hxA, hxKc⟩, rfl⟩
            have hx_eq : ((fun x => Fvar (s, x)) ∘ (chartAt (Eu m) q).symm) =ᶠ[𝓝 (chartAt (Eu m) q x)]
                (f ∘ (chartAt (Eu m) q).symm) := by
              have hopen : IsOpen ((chartAt (Eu m) q).target ∩ (chartAt (Eu m) q).symm ⁻¹' K_Sᶜ) :=
                (chartAt (Eu m) q).symm.continuousOn.isOpen_inter_preimage
                  (chartAt (Eu m) q).open_target hKS_cl.isOpen_compl
              have hx_mem : chartAt (Eu m) q x ∈ (chartAt (Eu m) q).target ∩
                  (chartAt (Eu m) q).symm ⁻¹' K_Sᶜ := by
                refine ⟨(chartAt (Eu m) q).map_source (hAq hxA), ?_⟩
                change (chartAt (Eu m) q).symm (chartAt (Eu m) q x) ∈ K_Sᶜ
                rwa [(chartAt (Eu m) q).left_inv (hAq hxA)]
              filter_upwards [hopen.mem_nhds hx_mem] with z hz
              exact hFvar_out s _ hz.2
            have hpt : ((fun x => Fvar (s, x)) ∘ (chartAt (Eu m) q).symm) (chartAt (Eu m) q x) =
                (f ∘ (chartAt (Eu m) q).symm) (chartAt (Eu m) q x) := hx_eq.self_of_nhds
            have hmf : mfderiv (𝓡 m) (𝓡 n) ((fun x => Fvar (s, x)) ∘ (chartAt (Eu m) q).symm)
                (chartAt (Eu m) q x) =
                mfderiv (𝓡 m) (𝓡 n) (f ∘ (chartAt (Eu m) q).symm) (chartAt (Eu m) q x) :=
              hx_eq.mfderiv_eq
            have hgram : ∀ {y₁ y₂ : M} (_ : y₁ = y₂)
                {L₁ : TangentSpace (𝓡 m) (chartAt (Eu m) q x) →L[ℝ] TangentSpace (𝓡 n) y₁}
                {L₂ : TangentSpace (𝓡 m) (chartAt (Eu m) q x) →L[ℝ] TangentSpace (𝓡 n) y₂},
                HEq L₁ L₂ →
                gram g y₁ (fun i => L₁ (EuclideanSpace.single i 1)) =
                  gram g y₂ (fun i => L₂ (EuclideanSpace.single i 1)) := by
              rintro y _ rfl L₁ _ rfl; rfl
            congr 1
            unfold areaDensity
            congr 1; congr 1
            exact hgram hpt (by rw [hmf]; rfl)
          have := congrArg (fun μ : @Measure S (borel S) => μ univ) hrest_eq
          simpa [Measure.restrict_apply (@MeasurableSet.univ S (borel S))] using this
        have hKS_eq : areaMeasure g S (fun x => Fvar (s, x)) K_S =
            ∫⁻ y in K_eu, ENNReal.ofReal (areaDensity g (fun z => F_eu (s, z)) y) :=
          isAreaMeasure_areaMeasure g S hFs p K_S hmeas_Ks hKS_sub
        have hfin_s : areaMeasure g S (fun x => Fvar (s, x)) univ ≠ ⊤ :=
          areaMeasure_univ_ne_top g S hFs
        have huniv_split : areaMeasure g S (fun x => Fvar (s, x)) univ =
            areaMeasure g S (fun x => Fvar (s, x)) K_Sᶜ +
              areaMeasure g S (fun x => Fvar (s, x)) K_S := by
          rw [← @measure_union S (borel S) (areaMeasure g S fun x => Fvar (s, x)) K_Sᶜ K_S
            disjoint_compl_left hmeas_Ks, compl_union_self]
        have hdens_cont : ContinuousOn (fun z => areaDensity g (fun w => F_eu (s, w)) z) K_eu := by
          have h1 := continuousOn_areaDensity_chart g S hFs p
          exact h1.mono (show K_eu ⊆ (e p).target by rw [he_target]; exact subset_univ _)
        have hdens_int : IntegrableOn (fun z => areaDensity g (fun w => F_eu (s, w)) z) K_eu volume :=
          hdens_cont.integrableOn_compact hKeu_comp
        have hdens_nn : ∀ z, 0 ≤ areaDensity g (fun w => F_eu (s, w)) z := fun _ => Real.sqrt_nonneg _
        have hKS_real : (areaMeasure g S (fun x => Fvar (s, x)) K_S).toReal =
            ∫ y in K_eu, areaDensity g (fun z => F_eu (s, z)) y := by
          rw [hKS_eq, ← ofReal_integral_eq_lintegral_ofReal hdens_int (Eventually.of_forall hdens_nn),
            ENNReal.toReal_ofReal (setIntegral_nonneg hKeu_comp.isClosed.measurableSet fun z _ => hdens_nn z)]
        simp only [Measure.real]
        rw [huniv_split, ENNReal.toReal_add
          (ne_top_of_le_ne_top hfin_s (measure_mono (subset_univ _)))
          (ne_top_of_le_ne_top hfin_s (measure_mono (subset_univ _))),
          hcompl_eq, hKS_real]
      have hadd := (hasDerivAt_const (0 : ℝ) ((areaMeasure g S f).real K_Sᶜ)).add hcrit_eu
      rw [zero_add] at hadd
      exact hadd.congr_of_eventuallyEq (Eventually.of_forall hsplit_area)
    -- Step B: Compare `area(Fvar s)` ≤ `lagEnergy (θ s • toJet u)` with equality at `s = 0`!
    have hle : ∀ s : ℝ, (areaMeasure g S fun x => Fvar (s, x)).real univ ≤
        𝓑.B.lagEnergy (𝓑.B.vol 𝓑.pull) (𝓑.lag g) (θ s • 𝓑.B.toJet (Eu 𝓑.A.N) u) := by
      intro s
      let us : Smth S (Eu 𝓑.A.N) := θ s • u
      have hFs : ContMDiff (𝓡 m) (𝓡 n) ∞ fun x => Fvar (s, x) :=
        hFvar_smooth.comp (contMDiff_const.prodMk contMDiff_id)
      have hpen_nn : ∀ x : S, 0 ≤ 𝓑.penalty (𝓑.B.e.1 x) (𝓑.B.jet1 us x) := fun x =>
        (div_nonneg (𝓑.scal_nonneg x _) zero_le_two).trans (𝓑.half_scal_rest_le_penalty x _)
      have hlag_cont : Continuous fun x : S =>
          𝓑.lag g (𝓑.B.e.1 x, 𝓑.B.jet1 us x) := by
        exact (𝓑.contDiff_lag_const g).continuous.comp
          (𝓑.B.e.2.1.continuous.prodMk (𝓑.B.continuous_jet1 us))
      have hlag_nn : ∀ x : S, 0 ≤ 𝓑.lag g (𝓑.B.e.1 x, 𝓑.B.jet1 us x) := fun x => by
        rw [𝓑.lag_jet1 g x (hquot_gt s x)]
        exact add_nonneg (Real.sqrt_nonneg _) (hpen_nn x)
      have hrel_le : ∀ x : S, relativeDensity g 𝓑.pull (fun x => Fvar (s, x)) x ≤
          𝓑.lag g (𝓑.B.e.1 x, 𝓑.B.jet1 us x) := fun x => by
        rw [𝓑.lag_jet1 g x (hquot_gt s x)]
        exact (𝓑.relativeDensity_le hg us (hgraph_O1 s x)).trans
          (le_add_of_nonneg_right (hpen_nn x))
      have hle_int := area_le_integral g 𝓑.pull_mem_Met hFs hlag_cont hlag_nn hrel_le
      refine hle_int.trans_eq ?_
      unfold Ambient.lagEnergy
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [← map_smul (𝓑.B.toJet (Eu 𝓑.A.N)), 𝓑.B.jet1At_toJet]
    have heq0 : (areaMeasure g S fun x => Fvar (0, x)).real univ =
        𝓑.B.lagEnergy (𝓑.B.vol 𝓑.pull) (𝓑.lag g) (θ 0 • 𝓑.B.toJet (Eu 𝓑.A.N) u) := by
      have hFs0 : (fun x => Fvar (0, x)) = f := funext hFvar0
      rw [hFs0, hθ0, zero_smul]
      have hq : Continuous fun x : S => 𝓑.lag g (𝓑.B.e.1 x, 0) :=
        (𝓑.contDiff_lag_const g).continuous.comp (𝓑.B.e.2.1.continuous.prodMk continuous_const)
      have h0_eq : ∀ x : S, relativeDensity g 𝓑.pull f x = 𝓑.lag g (𝓑.B.e.1 x, 0) := fun x => by
        have hq0 : 1 / 2 < 𝓑.quot g x 0 := by rw [𝓑.quot_zero]; norm_num
        rw [𝓑.lag_jet1 g x hq0, 𝓑.penalty_eq_zero _ (by simp [Base.rest]) (fun _ => by simp [Base.restD]),
          add_zero, ← 𝓑.B.jet1_zero x]
        exact 𝓑.relativeDensity_embed g hf_smooth 𝓑.graph_zero x
      rw [area_eq_integral g 𝓑.pull_mem_Met hf_smooth hq (fun x => by
        rw [← h0_eq x]; exact Real.sqrt_nonneg _) h0_eq]
      unfold Ambient.lagEnergy
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      have hj0 : 𝓑.B.jet1At (0 : 𝓑.B.JetSpace (Eu 𝓑.A.N)) x = 0 := by
        rw [← map_zero (𝓑.B.toJet (Eu 𝓑.A.N)), 𝓑.B.jet1At_toJet, 𝓑.B.jet1_zero]
      rw [hj0]
    -- Step C: `IsLocalMin` at `s = 0` gives `fderiv (lagEnergy) 0 (toJet u) = 0`!
    have hlag_deriv : HasDerivAt
        (fun s => 𝓑.B.lagEnergy (𝓑.B.vol 𝓑.pull) (𝓑.lag g) (θ s • 𝓑.B.toJet (Eu 𝓑.A.N) u))
        (fderiv ℝ (𝓑.B.lagEnergy (𝓑.B.vol 𝓑.pull) (𝓑.lag g)) 0 (𝓑.B.toJet (Eu 𝓑.A.N) u)) 0 := by
      have hline := hasDerivAt_along_line
        (𝓑.B.contDiff_lagEnergy_const (𝓑.B.vol 𝓑.pull) (𝓑.contDiff_lag_const g))
        0 (𝓑.B.toJet (Eu 𝓑.A.N) u) 0
      simp only [zero_smul, zero_add] at hline
      have hline' : HasDerivAt
          (fun r => 𝓑.B.lagEnergy (𝓑.B.vol 𝓑.pull) (𝓑.lag g) (r • 𝓑.B.toJet (Eu 𝓑.A.N) u))
          (fderiv ℝ (𝓑.B.lagEnergy (𝓑.B.vol 𝓑.pull) (𝓑.lag g)) 0 (𝓑.B.toJet (Eu 𝓑.A.N) u)) (θ 0) := by
        simpa [hθ0] using hline
      have hcomp := hline'.comp (0 : ℝ) hθ1
      simpa [Function.comp_def, mul_one] using hcomp
    have hdiff_deriv : HasDerivAt
        (fun s => 𝓑.B.lagEnergy (𝓑.B.vol 𝓑.pull) (𝓑.lag g) (θ s • 𝓑.B.toJet (Eu 𝓑.A.N) u) -
          (areaMeasure g S fun x => Fvar (s, x)).real univ)
        (fderiv ℝ (𝓑.B.lagEnergy (𝓑.B.vol 𝓑.pull) (𝓑.lag g)) 0 (𝓑.B.toJet (Eu 𝓑.A.N) u) - 0) 0 :=
      hlag_deriv.sub harea_deriv
    have hmin0 : IsLocalMin
        (fun s => 𝓑.B.lagEnergy (𝓑.B.vol 𝓑.pull) (𝓑.lag g) (θ s • 𝓑.B.toJet (Eu 𝓑.A.N) u) -
          (areaMeasure g S fun x => Fvar (s, x)).real univ) 0 :=
      Eventually.of_forall fun s => by
        dsimp only
        rw [← heq0, sub_self]
        exact sub_nonneg.mpr (hle s)
    have hz := hmin0.hasDerivAt_eq_zero hdiff_deriv
    linarith
  have hmin_imm : IsMinimalImmersion g S f :=
    hmin g hg_min 0 (by simp [hr_min.le]) (fun x => by simp)
      (by simpa [map_zero] using hcrit_all) f hf_smooth hf_imm 𝓑.graph_zero
  refine ⟨S, f, ⟨inferInstance, hmin_imm, Subtype.val_injective⟩, Subtype.range_coe⟩

private theorem admissibleVarifolds_hypersurface_subset_stationaryClass
    (hVC : VarifoldConstancy) {n : ℕ} {M : ClosedManifold n}
    (hn3 : 3 ≤ n) (hn7 : n ≤ 7) (hM : ConnectedSpace M)
    {g : SymTensor n M} (hg : g ∈ Met n M) {b : ℕ}
    {V : Measure (Plane n M)} (hV : V ∈ admissibleVarifolds (n - 1) b g) :
    V ∈ stationaryClass g (n - 1) := by
  have hcond : (n - 1 = n - 1 ∧ 3 ≤ n) := ⟨rfl, hn3⟩
  simp only [admissibleVarifolds, hcond, and_self, ↓reduceIte, mem_ofPred_eq, IV] at hV
  rcases hV with ⟨⟨hV0, hVint, hVstat⟩, hreg, _⟩
  rcases finite_components_of_optimalRegularity hn7 hreg with
    ⟨K, C, O, hC_closed, hC_conn, hO_open, hCO, hO_disj, hS0_eq, hS0_inter⟩
  -- Decompose `V = ∑ k : Fin K, V.restrict (Plane.pt ⁻¹' O k)`
  let Vk : Fin K → Measure (Plane n M) := fun k => V.restrict (Plane.pt ⁻¹' O k)
  have hO_meas : ∀ k, MeasurableSet (Plane.pt (n := n) (M := M) ⁻¹' O k) := fun k =>
    ((hO_open k).preimage continuous_plane_pt).measurableSet
  have hV_sum : V = ∑ k : Fin K, Vk k := by
    ext A hA
    rw [Measure.finsetSum_apply]
    have hdisj : Pairwise fun j k : Fin K =>
        Disjoint (Plane.pt (n := n) (M := M) ⁻¹' O j) (Plane.pt ⁻¹' O k) :=
      fun j k hjk => (hO_disj j k hjk).preimage Plane.pt
    have hU_meas : MeasurableSet (⋃ k : Fin K, Plane.pt (n := n) (M := M) ⁻¹' O k) :=
      MeasurableSet.iUnion hO_meas
    have hcompl_zero : V (A ∩ (⋃ k : Fin K, Plane.pt (n := n) (M := M) ⁻¹' O k)ᶜ) = 0 := by
      have hsub : (⋃ k : Fin K, Plane.pt (n := n) (M := M) ⁻¹' O k)ᶜ ⊆
          Plane.pt (n := n) (M := M) ⁻¹' (varifoldSupport V)ᶜ := by
        intro P hP hPS
        rw [hS0_eq] at hPS
        rcases mem_iUnion.mp hPS with ⟨k, hk⟩
        exact hP (mem_iUnion.mpr ⟨k, hCO k hk⟩)
      have hw0 : V (Plane.pt ⁻¹' (varifoldSupport V)ᶜ) = 0 := by
        have h1 := varifoldWeight_compl_support_eq_zero V
        rw [varifoldWeight, Measure.map_apply continuous_plane_pt.measurable
          (isClosed_varifoldSupport V).isOpen_compl.measurableSet] at h1
        exact h1
      exact le_antisymm ((measure_mono (inter_subset_right.trans hsub)).trans hw0.le) bot_le
    calc V A = V (A ∩ ⋃ k, Plane.pt ⁻¹' O k) + V (A ∩ (⋃ k, Plane.pt ⁻¹' O k)ᶜ) :=
          (measure_inter_add_sdiff A hU_meas).symm
      _ = V (⋃ k : Fin K, A ∩ Plane.pt ⁻¹' O k) := by
          rw [hcompl_zero, add_zero, inter_iUnion]
      _ = ∑ k : Fin K, V (A ∩ Plane.pt ⁻¹' O k) := by
          rw [measure_iUnion (fun j k hjk => (hdisj hjk).mono inter_subset_right inter_subset_right)
            (fun k => hA.inter (hO_meas k)), tsum_fintype]
      _ = ∑ k : Fin K, Vk k A := by
          refine Finset.sum_congr rfl fun k _ => ?_
          exact (Measure.restrict_apply hA).symm
  -- Apply `VarifoldConstancy` (`hVC`) to each `Vk k`
  have hVk_const : ∀ k : Fin K, ∃ (S : ClosedManifold (n - 1)) (f : S → M) (q : ℕ),
      IsEmbeddedMinimal g S f ∧ Vk k = q • immersedVarifold g S f := by
    intro k
    obtain ⟨S, f, hEmb, hrf⟩ := exists_embeddedMinimal_of_component hn3 hn7 hg hreg
      (hC_closed k) (hC_conn k) (hO_open k) (hCO k) (hS0_inter k)
    have hVk_int : IsIntegralVarifold (n - 1) g (Vk k) :=
      isIntegralVarifold_restrict_component hVint (hC_closed k) (hO_open k) (hS0_inter k)
    have hVk_m : IsMVarifold (n - 1) (Vk k) := isMVarifold_of_isIntegralVarifold hVk_int
    have hVk_stat : IsStationary g (Vk k) :=
      isStationary_restrict_component hg hVstat (hC_closed k) (hO_open k) (hS0_inter k)
    have hVk_supp : varifoldSupport (Vk k) ⊆ range f := by
      rw [hrf]
      intro x hx
      by_contra hxC
      have h0 : varifoldWeight (Vk k) (C k)ᶜ = 0 := by
        have hsub : (O k ∩ (C k)ᶜ) ⊆ (varifoldSupport V)ᶜ := by
          intro y ⟨hyO, hyC⟩ hyS
          exact hyC (by rw [← hS0_inter k]; exact ⟨hyS, hyO⟩)
        rw [varifoldWeight, Measure.map_apply continuous_plane_pt.measurable
          (hC_closed k).isOpen_compl.measurableSet]
        rw [Measure.restrict_apply (((hC_closed k).isOpen_compl.preimage continuous_plane_pt).measurableSet)]
        have hinter : Plane.pt (n := n) ⁻¹' (C k)ᶜ ∩ Plane.pt ⁻¹' O k =
            Plane.pt ⁻¹' (O k ∩ (C k)ᶜ) := by ext P; simp [and_comm]
        rw [hinter]
        have hw0 : V (Plane.pt ⁻¹' (varifoldSupport V)ᶜ) = 0 := by
          have h1 := varifoldWeight_compl_support_eq_zero V
          rw [varifoldWeight, Measure.map_apply continuous_plane_pt.measurable
            (isClosed_varifoldSupport V).isOpen_compl.measurableSet] at h1
          exact h1
        exact le_antisymm ((measure_mono (preimage_mono hsub)).trans hw0.le) bot_le
      have hpos := hx (C k)ᶜ (hC_closed k).isOpen_compl hxC
      exact lt_irrefl 0 (h0 ▸ hpos)
    obtain ⟨q, hq⟩ := hVC n (n - 1) M (by omega) (by omega) (le_refl _) hM g hg S f hEmb
      (Vk k) hVk_m hVk_int hVk_stat hVk_supp
    exact ⟨S, f, q, hEmb, hq⟩
  choose Sk fk qk hEmb_k hVk_eq using hVk_const
  -- Filter to indices with `qk k > 0` (nonempty since `V ≠ 0`)
  let posIdx : Finset (Fin K) :=
    @Finset.filter (Fin K) (fun k => 0 < qk k) (fun k => Nat.decLt 0 (qk k)) Finset.univ
  have hmem_pos : ∀ k : Fin K, k ∈ posIdx ↔ 0 < qk k := fun k => by
    simp [posIdx]
  have hpos_ne : posIdx.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hV0
    rw [hV_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hq0 : qk k = 0 := by
      by_contra hne
      have hk : k ∈ posIdx := (hmem_pos k).mpr (Nat.pos_of_ne_zero hne)
      rw [hemp] at hk
      exact Finset.notMem_empty k hk
    rw [hVk_eq k, hq0, zero_smul]
  have hV_pos_sum : V = ∑ k ∈ posIdx, Vk k := by
    rw [hV_sum, ← Finset.sum_subset (Finset.subset_univ posIdx)]
    intro k _ hk
    have hq0 : qk k = 0 := by
      have hk' : ¬ (0 < qk k) := fun hpos => hk ((hmem_pos k).mpr hpos)
      omega
    rw [hVk_eq k, hq0, zero_smul]
  have hmem_k : ∀ k ∈ posIdx, Vk k ∈ stationaryClass g (n - 1) := by
    intro k hk
    have hq_pos : 1 ≤ qk k := (hmem_pos k).mp hk
    have hbase : immersedVarifold g (Sk k) (fk k) ∈ stationaryClass g (n - 1) := by
      have hne1 : n - 1 ≠ 1 := by omega
      simp only [stationaryClass, ite_eq_right hne1, mem_ofPred_eq]
      exact ⟨Sk k, fk k, (hEmb_k k).minimal, rfl⟩
    have hsum_q : Vk k = ∑ _ : Fin (qk k), immersedVarifold g (Sk k) (fk k) := by
      rw [hVk_eq k, Finset.sum_const, Finset.card_fin]
    rw [hsum_q]
    exact sum_mem_stationaryClass hg (by omega) hq_pos fun _ => hbase
  let ev : Fin (Fintype.card posIdx) ≃ posIdx := (Fintype.equivFin posIdx).symm
  have hV_fin : V = ∑ i : Fin (Fintype.card posIdx), Vk (ev i).1 := by
    rw [hV_pos_sum, ← Finset.sum_attach posIdx Vk]
    exact (Equiv.sum_comp ev (fun x : posIdx => Vk x.1)).symm
  rw [hV_fin]
  exact sum_mem_stationaryClass hg (by omega) (Fintype.card_pos_iff.mpr hpos_ne.to_subtype) fun i =>
    hmem_k (ev i).1 (ev i).2

/-- For `ValidWidthDim n m` (`m = 1` or `m = n - 1, 3 ≤ n ≤ 7`), every `b`-admissible varifold
`V ∈ admissibleVarifolds m b g` belongs to `stationaryClass g m`. -/
theorem admissibleVarifolds_subset_stationaryClass
    (hVC : VarifoldConstancy) {n m : ℕ} {M : ClosedManifold n}
    (hdim : ValidWidthDim n m) (hM : ConnectedSpace M)
    {g : SymTensor n M} (hg : g ∈ Met n M) {b : ℕ}
    {V : Measure (Plane n M)} (hV : V ∈ admissibleVarifolds m b g) :
    V ∈ stationaryClass g m := by
  rcases hdim with ⟨hn2, rfl⟩ | ⟨hn3, hn7, rfl⟩
  · have hnot : ¬ (1 = n - 1 ∧ 3 ≤ n) := by omega
    simp only [admissibleVarifolds, hnot, ↓reduceIte, IV] at hV
    simpa [stationaryClass] using hV
  · exact admissibleVarifolds_hypersurface_subset_stationaryClass hVC hn3 hn7 hM hg hV

/-- For `m = n - 1`, `3 ≤ n ≤ 7`, every `V ∈ admissibleVarifolds (n - 1) b g` has finitely many
mod-2 integral `(n - 1)`-cycles supported in `varifoldSupport V`. -/
private theorem finite_cycles_hypersurface
    (hMC : Mod2CycleConstancy) {n : ℕ} {M : ClosedManifold n}
    (hn3 : 3 ≤ n) (hn7 : n ≤ 7) (hM : ConnectedSpace M)
    {g : SymTensor n M} (hg : g ∈ Met n M) {b : ℕ}
    {V : Measure (Plane n M)} (hV : V ∈ admissibleVarifolds (n - 1) b g) :
    ({T : Mod2Cycle (n - 1) M | T.1.support ⊆ varifoldSupport V}).Finite := by
  have hcond : (n - 1 = n - 1 ∧ 3 ≤ n) := ⟨rfl, hn3⟩
  simp only [admissibleVarifolds, hcond, and_self, ↓reduceIte, mem_ofPred_eq] at hV
  have hreg : HasOptimalRegularity g V := hV.2.1
  rcases finite_components_of_optimalRegularity hn7 hreg with
    ⟨K, C, O, hC_closed, hC_conn, hO_open, hCO, _, hS0_eq, hS0_inter⟩
  refine finite_cycles_of_decomposition hMC (by omega) (by omega) (le_refl _) hM hg
    (varifoldSupport V) ∅ (isClosed_varifoldSupport V) MeasurableSet.empty
    (fun T => by simp [cycleWeight]) O C hO_open hCO hC_conn
    (fun k => ⟨C k, hC_closed k, by rw [Set.inter_eq_self_of_subset_left (hCO k)]⟩)
    (fun k x hxC => ?_) ?_ (fun k => (hS0_inter k).le)
  · have hxS : x ∈ varifoldSupport V := by
      rw [hS0_eq]
      exact mem_iUnion.mpr ⟨k, hxC⟩
    rcases optimal_regularity_chart hn7 hreg hxS with
      ⟨W, φ, hW, hxW, hφ_diff, hφ_emb, hφ_imm, hrange, _⟩
    exact shrink_chart_to_open (hO_open k) (hS0_inter k) hxC hW hxW hφ_diff hφ_emb hφ_imm hrange
  · rw [empty_union, hS0_eq]
    exact iUnion_mono hCO

/-- For `ValidWidthDim n m` (`m = 1` or `m = n - 1, 3 ≤ n ≤ 7`) and any `V ∈ admissibleVarifolds m b g`,
the set of mod-2 integral `m`-cycles whose support is contained in `varifoldSupport V` is finite. -/
theorem finite_cycles_supported_in_varifoldSupport
    (hN : StationaryNetworks) (hMC : Mod2CycleConstancy)
    {n m : ℕ} {M : ClosedManifold n}
    (hdim : ValidWidthDim n m) (hM : ConnectedSpace M)
    {g : SymTensor n M} (hg : g ∈ Met n M) {b : ℕ}
    {V : Measure (Plane n M)} (hV : V ∈ admissibleVarifolds m b g) :
    ({T : Mod2Cycle m M | T.1.support ⊆ varifoldSupport V}).Finite := by
  rcases hdim with ⟨hn2, rfl⟩ | ⟨hn3, hn7, rfl⟩
  · exact finite_cycles_curve hN hMC hn2 hM hg hV
  · exact finite_cycles_hypersurface hMC hn3 hn7 hM hg hV

end DistinctAreas
