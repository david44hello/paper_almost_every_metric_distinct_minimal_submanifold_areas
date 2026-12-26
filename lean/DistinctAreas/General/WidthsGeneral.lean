/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.General.RegularityBridge
public import DistinctAreas.General.CupProductCover
public import DistinctAreas.Main.TheoremMain
public import DistinctAreas.Width.Derivative
public import MinimalEquidistribution.Proofs.Envelope
public import MinimalEquidistribution.Proofs.LocalizedDeformation
public import MinimalEquidistribution.Proofs.Section5Shy

/-!
# Theorems 1.3 (a)–(c), Theorem 1.4, and the abstract widths claim in full dimensional range

We prove the full versions of Theorems 1.3 (a), (b), (c), Theorem 1.4, and the abstract widths
sentence for:
* curves (`m = 1`) in every closed connected manifold of dimension `n ≥ 2`, and
* hypersurfaces (`m = n - 1`) in closed connected manifolds of dimension `3 ≤ n ≤ 7`,

building on `DistinctAreas` (`Theorem 1.1`, `Corollary 1.2`) and `MinimalEquidistribution`
(general `m`-cycle widths `mWidth`, `Theorem 1.6`, `Proposition 4.2`, `Section 5`).
-/

@[expose] public section

open scoped Manifold ContDiff Topology ENNReal
open MeasureTheory Set Filter

namespace DistinctAreas

open MinimalEquidistribution

/-! ### Helper lemmas for shy sets and monotonicity of `mWidth` -/

private theorem isCoboundary_cochainPullback {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {d : ℕ} (f : C(X, Y)) {c : SingularCochain Y d}
    (hc : IsCoboundary c) : IsCoboundary (cochainPullback f c) := by
  cases d with
  | zero =>
    rw [IsCoboundary] at hc ⊢
    rw [hc]; funext σ; rfl
  | succ k =>
    rcases hc with ⟨b, rfl⟩
    exact ⟨cochainPullback f b, cochainPullback_coboundary f b⟩

private theorem isCoboundary_add_ge1 {X : Type*} [TopologicalSpace X] {d : ℕ} (hd : 1 ≤ d)
    {c₁ c₂ : SingularCochain X d} (h₁ : IsCoboundary c₁) (h₂ : IsCoboundary c₂) :
    IsCoboundary (c₁ + c₂) := by
  cases d with
  | zero => omega
  | succ k =>
    rcases h₁ with ⟨b₁, rfl⟩
    rcases h₂ with ⟨b₂, rfl⟩
    refine ⟨b₁ + b₂, ?_⟩
    funext σ
    change (∑ i : Fin (k + 2), (b₁ (σ.comp ⟨simplexFace i, continuous_simplexFace i⟩) +
        b₂ (σ.comp ⟨simplexFace i, continuous_simplexFace i⟩))) =
      coboundary b₁ σ + coboundary b₂ σ
    exact Finset.sum_add_distrib

private theorem isCoboundary_sub_of_homotopic_ge1 {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {d : ℕ} (hd : 1 ≤ d) {c : SingularCochain Y d} (hc : IsCocycle c)
    {f₀ f₁ : C(X, Y)} (H : C(unitInterval × X, Y))
    (h0 : ∀ x, H (0, x) = f₀ x) (h1 : ∀ x, H (1, x) = f₁ x) :
    IsCoboundary (cochainPullback f₀ c - cochainPullback f₁ c) := by
  cases d with
  | zero => omega
  | succ k =>
    have hsub := isCoboundary_sub_of_homotopic H hc
    have hf0 : (⟨fun x => H (0, x), H.continuous.comp (continuous_const.prodMk continuous_id)⟩ :
        C(X, Y)) = f₀ := ContinuousMap.ext h0
    have hf1 : (⟨fun x => H (1, x), H.continuous.comp (continuous_const.prodMk continuous_id)⟩ :
        C(X, Y)) = f₁ := ContinuousMap.ext h1
    rw [hf0, hf1] at hsub
    rcases hsub with ⟨b, hb⟩
    refine ⟨-b, ?_⟩
    funext σ
    have hσ := congrFun hb σ
    change (∑ i : Fin (k + 2), -(b (σ.comp ⟨simplexFace i, continuous_simplexFace i⟩))) =
      cochainPullback f₀ c σ - cochainPullback f₁ c σ
    change (∑ i : Fin (k + 2), b (σ.comp ⟨simplexFace i, continuous_simplexFace i⟩)) =
      cochainPullback f₁ c σ - cochainPullback f₀ c σ at hσ
    rw [Finset.sum_neg_distrib, hσ, neg_sub]

private theorem t2Space_symTensor {n : ℕ} {M : ClosedManifold n} : T2Space (SymTensor n M) := by
  rw [t2Space_iff_disjoint_nhds]
  intro g₁ g₂ hne
  have hex : ∃ (p : M) (v w : TangentSpace (𝓡 n) p), g₁.1 p v w ≠ g₂.1 p v w := by
    by_contra hall
    push Not at hall
    apply hne
    apply Subtype.ext
    ext p v w
    exact hall p v w
  obtain ⟨p, v, w, hvw⟩ := hex
  set y : Eu n := chartAt (Eu n) p p
  have hy : y ∈ (chartAt (Eu n) p).target := (chartAt (Eu n) p).map_source (mem_chart_source _ p)
  have hcoord_ne : SymTensor.coord (g₁ - g₂) p y ≠ 0 := by
    intro h0
    have hbij := chartD_bijective p p (mem_chart_source _ p)
    obtain ⟨v', hv'⟩ := hbij.2 v
    obtain ⟨w', hw'⟩ := hbij.2 w
    have hval : SymTensor.coord (g₁ - g₂) p y v' w' = 0 := by rw [h0]; simp
    have hpt : (chartAt (Eu n) p).symm y = p := (chartAt (Eu n) p).left_inv (mem_chart_source _ p)
    change (g₁ - g₂).1 ((chartAt (Eu n) p).symm y) (chartD p y v') (chartD p y w') = 0 at hval
    have hdv : chartD p y v' = v := hv'
    have hdw : chartD p y w' = w := hw'
    rw [hpt] at hval
    have hsub0 : (g₁.1 p v w - g₂.1 p v w) = 0 := by
      simpa [hpt, hdv, hdw] using hval
    exact hvw (sub_eq_zero.1 hsub0)
  set ε : ℝ := ‖SymTensor.coord (g₁ - g₂) p y‖ / 2
  have hε : 0 < ε := half_pos (norm_pos_iff.2 hcoord_ne)
  have h1 : ∀ᶠ k in 𝓝 g₁, ‖SymTensor.coord (k - g₁) p y‖ < ε := by
    have ht := isRep_symTensor.tendsto_iff.1 (tendsto_id (α := SymTensor n M) (x := 𝓝 g₁)) p 0
      {y} (singleton_subset_iff.2 hy) isCompact_singleton ε hε
    filter_upwards [ht] with k hk
    simpa [norm_iteratedFDeriv_zero] using hk y (mem_singleton y)
  have h2 : ∀ᶠ k in 𝓝 g₂, ‖SymTensor.coord (k - g₂) p y‖ < ε := by
    have ht := isRep_symTensor.tendsto_iff.1 (tendsto_id (α := SymTensor n M) (x := 𝓝 g₂)) p 0
      {y} (singleton_subset_iff.2 hy) isCompact_singleton ε hε
    filter_upwards [ht] with k hk
    simpa [norm_iteratedFDeriv_zero] using hk y (mem_singleton y)
  refine Filter.disjoint_iff.2 ⟨{k | ‖SymTensor.coord (k - g₁) p y‖ < ε}, h1,
    {k | ‖SymTensor.coord (k - g₂) p y‖ < ε}, h2, ?_⟩
  rw [Set.disjoint_left]
  intro k hk1 hk2
  have hk1' : ‖SymTensor.coord (k - g₁) p y‖ < ε := hk1
  have hk2' : ‖SymTensor.coord (k - g₂) p y‖ < ε := hk2
  have hlin : SymTensor.coord (g₁ - g₂) p y =
      SymTensor.coord (k - g₂) p y - SymTensor.coord (k - g₁) p y := by
    ext v' w'
    change (g₁ - g₂).1 _ _ _ = (k - g₂).1 _ _ _ - (k - g₁).1 _ _ _
    change g₁.1 _ _ _ - g₂.1 _ _ _ = (k.1 _ _ _ - g₂.1 _ _ _) - (k.1 _ _ _ - g₁.1 _ _ _)
    ring
  have hle : ‖SymTensor.coord (g₁ - g₂) p y‖ ≤
      ‖SymTensor.coord (k - g₂) p y‖ + ‖SymTensor.coord (k - g₁) p y‖ := by
    rw [hlin]; exact norm_sub_le _ _
  have h2ε : 2 * ε = ‖SymTensor.coord (g₁ - g₂) p y‖ := by dsimp [ε]; ring
  linarith

private theorem isCoboundary_cochainPullback_cocycle {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {d : ℕ} (f : C(X, Y)) {c : SingularCochain Y d} (hc : IsCocycle c) :
    IsCocycle (cochainPullback f c) := by
  unfold IsCocycle at hc ⊢
  rw [← cochainPullback_coboundary, hc]
  funext σ; rfl

/-- The union of two shy sets in a second-countable Hausdorff topological abelian group is shy
(witnessed by the convolution of the two probe measures). -/
private theorem isShy_union {E : Type} [AddCommGroup E] [TopologicalSpace E] [T2Space E]
    [IsTopologicalAddGroup E] [SecondCountableTopology E]
    {S₁ S₂ : Set E} (h₁ : IsShy S₁) (h₂ : IsShy S₂) : IsShy (S₁ ∪ S₂) := by
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  rcases h₁ with ⟨hS₁, μ₁, hμ₁_univ, ⟨K₁, hK₁, hμ₁K₁⟩, hμ₁_sh⟩
  rcases h₂ with ⟨hS₂, μ₂, hμ₂_univ, ⟨K₂, hK₂, hμ₂K₂⟩, hμ₂_sh⟩
  have : IsProbabilityMeasure μ₁ := ⟨hμ₁_univ⟩
  have : IsProbabilityMeasure μ₂ := ⟨hμ₂_univ⟩
  have hadd_m : Measurable (fun p : E × E => p.1 + p.2) := continuous_add.measurable
  let μ : Measure E := (μ₁.prod μ₂).map (fun p : E × E => p.1 + p.2)
  refine ⟨hS₁.union hS₂, μ, ?_, ?_, ?_⟩
  · rw [Measure.map_apply hadd_m MeasurableSet.univ, preimage_univ,
      ← univ_prod_univ, Measure.prod_prod, hμ₁_univ, hμ₂_univ, mul_one]
  · let K : Set E := (fun p : E × E => p.1 + p.2) '' (K₁ ×ˢ K₂)
    have hK_comp : IsCompact K := (hK₁.prod hK₂).image continuous_add
    have hK_meas : MeasurableSet Kᶜ := hK_comp.isClosed.measurableSet.compl
    refine ⟨K, hK_comp, ?_⟩
    rw [Measure.map_apply hadd_m hK_meas]
    have hsub : (fun p : E × E => p.1 + p.2) ⁻¹' Kᶜ ⊆ (K₁ᶜ ×ˢ univ) ∪ (univ ×ˢ K₂ᶜ) := by
      intro p hp
      by_contra hnot
      simp only [mem_union, mem_prod, mem_compl_iff, mem_univ, and_true, true_and, not_or,
        not_not] at hnot
      exact hp ⟨p, hnot, rfl⟩
    refine measure_mono_null hsub ?_
    rw [measure_union_null_iff]
    exact ⟨by rw [Measure.prod_prod, hμ₁K₁, zero_mul],
      by rw [Measure.prod_prod, hμ₂K₂, mul_zero]⟩
  · intro g
    have hset : {x : E | x + g ∈ S₁ ∪ S₂} = {x : E | x + g ∈ S₁} ∪ {x : E | x + g ∈ S₂} := by
      ext x; simp
    rw [hset, measure_union_null_iff]
    constructor
    · have hm1 : MeasurableSet {x : E | x + g ∈ S₁} :=
        hS₁.preimage (continuous_id.add continuous_const).measurable
      rw [Measure.map_apply hadd_m hm1, ← Measure.prod_swap,
        Measure.map_apply measurable_swap (hadd_m hm1),
        Measure.measure_prod_null (measurable_swap (hadd_m hm1))]
      refine Eventually.of_forall fun y => ?_
      dsimp only
      have hEq : Prod.mk y ⁻¹' (Prod.swap ⁻¹' ((fun p : E × E => p.1 + p.2) ⁻¹' {x | x + g ∈ S₁})) =
          {x : E | x + (y + g) ∈ S₁} := by
        ext x; simp [add_assoc]
      rw [hEq]
      exact hμ₁_sh (y + g)
    · have hm2 : MeasurableSet {x : E | x + g ∈ S₂} :=
        hS₂.preimage (continuous_id.add continuous_const).measurable
      rw [Measure.map_apply hadd_m hm2, Measure.measure_prod_null (hadd_m hm2)]
      refine Eventually.of_forall fun x => ?_
      dsimp only
      have hEq : Prod.mk x ⁻¹' ((fun p : E × E => p.1 + p.2) ⁻¹' {z | z + g ∈ S₂}) =
          {y : E | y + (x + g) ∈ S₂} := by
        ext y; simp [add_comm, add_left_comm]
      rw [hEq]
      exact hμ₂_sh (x + g)

/-- A shy set in a topological abelian group has empty interior (so its complement is dense in
every open set). -/
private theorem isShy_not_open_nonempty {E : Type} [AddCommGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] {S : Set E} (hS : IsShy S) {O : Set E}
    (hO : IsOpen O) (hOne : O.Nonempty) (hOS : O ⊆ S) : False := by
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  rcases hS with ⟨_, μ, hμ_univ, ⟨K, hK, hμK⟩, hμ_sh⟩
  obtain ⟨x₀, hx₀⟩ := hOne
  have hcov : K ⊆ ⋃ y ∈ K, {x : E | x + (x₀ - y) ∈ O} := by
    intro y hy
    refine mem_iUnion₂.2 ⟨y, hy, ?_⟩
    simpa [add_sub_cancel] using hx₀
  have hopen : ∀ y ∈ K, IsOpen {x : E | x + (x₀ - y) ∈ O} := fun y _ =>
    hO.preimage (continuous_id.add continuous_const)
  obtain ⟨t, _htK, htfin, htcov⟩ := hK.elim_finite_subcover_image hopen hcov
  have hμK0 : μ K = 0 := by
    refine measure_mono_null htcov ?_
    rw [measure_biUnion_null_iff htfin.countable]
    intro y _
    exact measure_mono_null (show {x : E | x + (x₀ - y) ∈ O} ⊆ {x : E | x + (x₀ - y) ∈ S} from
      fun x hx => hOS hx) (hμ_sh (x₀ - y))
  have h1 : μ univ = 0 := by
    have : (univ : Set E) = K ∪ Kᶜ := (union_compl_self K).symm
    rw [this]
    exact measure_union_null hμK0 hμK
  rw [hμ_univ] at h1
  exact one_ne_zero h1

/-- Monotonicity of general `m`-cycle widths: `ω_p^m(g) ≤ ω_{p+1}^m(g)` for `p ≥ 1`. -/
theorem mWidth_le_succ {n m : ℕ} {M : ClosedManifold n}
    {lam : Cocycle (ZeroCycleComp m M) (n - m)} {g : SymTensor n M} (hg : g ∈ Met n M)
    {p : ℕ} (_hp : 1 ≤ p) :
    mWidth m lam g hg p ≤ mWidth m lam g hg (p + 1) := by
  unfold mWidth
  refine le_iInf fun N => le_iInf fun L => le_iInf fun X => le_iInf fun Φ => le_iInf fun hsw => ?_
  have hsw_p : IsMSweepout m p lam g hg X Φ :=
    ⟨hasNonzeroCupPow_of_le (isCoboundary_cochainPullback_cocycle Φ lam.2) (Nat.le_succ p) hsw.1,
      hsw.2.1, hsw.2.2⟩
  exact iInf_le_of_le N (iInf_le_of_le L (iInf_le_of_le X (iInf_le_of_le Φ
    (iInf_le_of_le hsw_p le_rfl))))

/-- Monotonicity of `mWidth` for any `1 ≤ p ≤ q`. -/
theorem mWidth_le_of_le {n m : ℕ} {M : ClosedManifold n}
    {lam : Cocycle (ZeroCycleComp m M) (n - m)} {g : SymTensor n M} (hg : g ∈ Met n M)
    {p q : ℕ} (hp : 1 ≤ p) (hpq : p ≤ q) :
    mWidth m lam g hg p ≤ mWidth m lam g hg q := by
  induction hpq with
  | refl => exact le_rfl
  | @step r hpr ih => exact ih.trans (mWidth_le_succ hg (hp.trans hpr))

/-! ### Theorem 1.3 (a) in full dimensional range -/

/-- **Theorem 1.3 (a) (full dimensional range):** for `m = 1` (`n ≥ 2`) or `m = n - 1`
(`3 ≤ n ≤ 7`), `g ∈ Met(M)` with property (1), `p ≥ 1`, and width generator `lam`, there is a
unique `V ∈ S_m(g)` with mass `ω_p^m(g)`. -/
theorem widthsUniquelyRealizedGeneral
    (hVC : VarifoldConstancy)
    {n m : ℕ} {M : ClosedManifold n} (hdim : ValidWidthDim n m) (hM : ConnectedSpace M)
    {lam : Cocycle (ZeroCycleComp m M) (n - m)} (hgen : IsWidthGenerator n m M lam)
    (hEnv : Theorem_1_6_Stmt M lam)
    {g : SymTensor n M} (hgM : g ∈ Met n M) (hg : HasIndependentMasses g)
    {p : ℕ} (hp : 1 ≤ p) :
    ∃! V : Measure (Plane n M), V ∈ stationaryClass g m ∧ V univ = mWidth m lam g hgM p := by
  obtain ⟨V, hV⟩ := theorem_1_6_constPath lam hEnv hdim.two_le hdim.one_le hdim.le_pred hM hgen
    p hp g hgM
  have hVS : V ∈ stationaryClass g m :=
    admissibleVarifolds_subset_stationaryClass hVC hdim hM hgM hV.1
  refine ⟨V, ⟨hVS, hV.2⟩, fun W hW => ?_⟩
  exact eq_of_mass_eq hg ⟨m, hdim.one_le, hdim.le_pred, hW.1⟩
    ⟨m, hdim.one_le, hdim.le_pred, hVS⟩ (hW.2.trans hV.2.symm)

/-! ### Theorem 1.3 (b) in full dimensional range -/

open scoped Classical in
/-- **Theorem 1.3 (b) (full dimensional range):** for `m = 1` (`n ≥ 2`) or `m = n - 1`
(`3 ≤ n ≤ 7`), `g ∈ Met(M)` with property (1), `p ≥ 1`, smooth path `(γ, γ')` with `γ 0 = g`,
and `V ∈ S_m(g)` with mass `ω_p^m(g)`, the function `t ↦ ω_p^m(γ t)` is differentiable at `0`
with derivative `D_{γ' 0}(V)`. -/
theorem widthsDifferentiableGeneral
    (hVC : VarifoldConstancy)
    {n m : ℕ} {M : ClosedManifold n} (hdim : ValidWidthDim n m) (hM : ConnectedSpace M)
    {lam : Cocycle (ZeroCycleComp m M) (n - m)} (hgen : IsWidthGenerator n m M lam)
    (hC : Lemma_2_1_C_Stmt (m := m) M) (hEnv : Theorem_1_6_Stmt M lam)
    {g : SymTensor n M} (hgM : g ∈ Met n M) (hg : HasIndependentMasses g)
    {p : ℕ} (hp : 1 ≤ p)
    {γ γ' : ℝ → SymTensor n M} (hγ : HasPathDeriv γ γ') (h0 : γ 0 = g)
    {V : Measure (Plane n M)} (hV : V ∈ stationaryClass g m) (hVm : V univ = mWidth m lam g hgM p) :
    HasDerivAt (fun t => if h : γ t ∈ Met n M then (mWidth m lam (γ t) h p).toReal else 0)
      (massDerivative g (γ' 0) V) 0 := by
  subst h0
  set ζ : ℝ → ℝ := fun t => if h : γ t ∈ Met n M then (mWidth m lam (γ t) h p).toReal else 0
  obtain ⟨ε, hε, L, hL0, hmet, hLip_raw⟩ := exists_lipschitz_mWidth (lam := lam) hγ hgM
  simp only [sub_zero] at hmet hLip_raw
  have hw_fin : mWidth m lam (γ 0) hgM p ≠ ⊤ := (hgen.2 (γ 0) hgM).2 p hp
  have hLip_all := (hLip_raw p hw_fin).2
  set K : ℝ := L * (mWidth m lam (γ 0) hgM p).toReal
  have hL : ∀ t t', |t| < ε → |t'| < ε → |ζ t' - ζ t| ≤ K * |t' - t| := by
    intro t t' ht ht'
    simp only [ζ, dite_eq_left (hmet t ht), dite_eq_left (hmet t' ht')]
    exact hLip_all t t' ht ht'
  refine hasDerivAt_zero_of_ae_deriv hL fun η hη => ?_
  by_contra! hcon
  have hLipBall : LipschitzOnWith K.toNNReal ζ (Metric.ball 0 ε) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx hy
    rw [Real.dist_eq, Real.dist_eq]
    exact (hL y x hy hx).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal K) (abs_nonneg _))
  have hae_diff : ∀ᵐ t : ℝ, |t| < ε → DifferentiableAt ℝ ζ t := by
    filter_upwards [hLipBall.ae_differentiableWithinAt_of_mem_real] with t ht hte
    have hball : t ∈ Metric.ball (0 : ℝ) ε := by rwa [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact (ht hball).differentiableAt (Metric.isOpen_ball.mem_nhds hball)
  have hbad : ∀ j : ℕ, ∃ t : ℝ, |t| < ε / ((j : ℝ) + 1) ∧ |t| < ε ∧
      DifferentiableAt ℝ ζ t ∧ η < |deriv ζ t - massDerivative (γ 0) (γ' 0) V| := by
    intro j
    have hj : ε / ((j : ℝ) + 1) ≤ ε := div_le_self hε.le (by linarith [Nat.cast_nonneg (α := ℝ) j])
    have h1 := hcon (ε / ((j : ℝ) + 1)) (by positivity) hj
    obtain ⟨t, ht, hdiff⟩ := (Filter.not_eventually.1 h1).and_eventually hae_diff |>.exists
    push Not at ht
    exact ⟨t, ht.1, ht.1.trans_le hj, hdiff (ht.1.trans_le hj), ht.2⟩
  choose t ht htε hdiff hne using hbad
  have htlim : Tendsto t atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun j => (ht j).le) ?_
    simpa [div_eq_mul_inv] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul ε
  have hs : Tendsto (fun j => γ (t j)) atTop (𝓝 (γ 0)) := (hγ.continuous.tendsto 0).comp htlim
  have hs' : Tendsto (fun j => γ' (t j)) atTop (𝓝 (γ' 0)) :=
    (hγ.continuous_deriv.tendsto 0).comp htlim
  -- Apply Theorem 1.6 at each differentiability point `t j` to sandwich `deriv ζ (t j)`.
  have hsand : ∀ j : ℕ, ∃ Vminus Vplus : Measure (Plane n M),
      Vminus ∈ widthRealizerSet m lam p (γ (t j)) (hmet (t j) (htε j)) ∧
      Vplus ∈ widthRealizerSet m lam p (γ (t j)) (hmet (t j) (htε j)) ∧
      massDerivative (γ (t j)) (γ' (t j)) Vminus ≤ deriv ζ (t j) ∧
      deriv ζ (t j) ≤ massDerivative (γ (t j)) (γ' (t j)) Vplus := by
    intro j
    have hball : t j ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]; exact htε j
    exact hEnv hdim.two_le hdim.one_le hdim.le_pred hM hgen p hp γ γ' (t j) (Metric.ball 0 ε)
      Metric.isOpen_ball hball (fun s hs => hmet s (by rwa [Metric.mem_ball, Real.dist_eq, sub_zero] at hs))
      hγ (hmet (t j) (htε j)) (deriv ζ (t j)) (hdiff j).hasDerivAt
  choose Vminus Vplus hVm_mem hVp_mem hle_d hd_le using hsand
  -- Extract a simultaneous convergent subsequence via `exists_subseq_widthRealizers`.
  let pairV : ℕ → Fin 2 → Measure (Plane n M) := fun j a => if a = 0 then Vminus j else Vplus j
  obtain ⟨φ, W, hφ, hW⟩ := exists_subseq_widthRealizers hdim.two_le hdim.one_le hdim.le_pred hM hgen
    hC (fun j => hmet (t j) (htε j)) hgM hs (fun _ : Fin 2 => p) (fun _ => hp) pairV
    (fun j a => by
      fin_cases a
      · simpa [pairV] using hVm_mem j
      · simpa [pairV] using hVp_mem j)
  have hW_eq : ∀ a : Fin 2, W a = V := fun a => by
    have hWaS : W a ∈ stationaryClass (γ 0) m :=
      admissibleVarifolds_subset_stationaryClass hVC hdim hM hgM (hW a).1.1
    exact eq_of_mass_eq hg ⟨m, hdim.one_le, hdim.le_pred, hWaS⟩
      ⟨m, hdim.one_le, hdim.le_pred, hV⟩ ((hW a).1.2.trans hVm.symm)
  have hfin_pair : ∀ (a : Fin 2) (j : ℕ), pairV j a univ ≠ ⊤ := fun a j => by
    fin_cases a
    · dsimp [pairV]; rw [(hVm_mem j).2]; exact (hgen.2 _ _).2 p hp
    · dsimp [pairV]; rw [(hVp_mem j).2]; exact (hgen.2 _ _).2 p hp
  have hVfin : V univ ≠ ⊤ := by rw [hVm]; exact hw_fin
  have hlim_minus : Tendsto (fun j => massDerivative (γ (t (φ j))) (γ' (t (φ j))) (Vminus (φ j)))
      atTop (𝓝 (massDerivative (γ 0) (γ' 0) V)) := by
    have h0' := (hW 0).2
    rw [hW_eq 0] at h0'
    simpa [pairV] using h0'.tendsto_massDerivative (fun j => hfin_pair 0 (φ j)) hVfin
      (fun j => hmet (t (φ j)) (htε (φ j))) hgM (hs.comp hφ.tendsto_atTop) (hs'.comp hφ.tendsto_atTop)
  have hlim_plus : Tendsto (fun j => massDerivative (γ (t (φ j))) (γ' (t (φ j))) (Vplus (φ j)))
      atTop (𝓝 (massDerivative (γ 0) (γ' 0) V)) := by
    have h1' := (hW 1).2
    rw [hW_eq 1] at h1'
    simpa [pairV] using h1'.tendsto_massDerivative (fun j => hfin_pair 1 (φ j)) hVfin
      (fun j => hmet (t (φ j)) (htε (φ j))) hgM (hs.comp hφ.tendsto_atTop) (hs'.comp hφ.tendsto_atTop)
  have hlim_d : Tendsto (fun j => deriv ζ (t (φ j))) atTop (𝓝 (massDerivative (γ 0) (γ' 0) V)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hlim_minus hlim_plus
      (fun j => hle_d (φ j)) (fun j => hd_le (φ j))
  have habs := (hlim_d.sub_const (massDerivative (γ 0) (γ' 0) V)).abs
  rw [sub_self, abs_zero] at habs
  exact absurd (ge_of_tendsto habs (Eventually.of_forall fun j => (hne (φ j)).le)) (not_le.2 hη)

/-! ### Theorem 1.3 (c) in full dimensional range -/

/-- Auxiliary Lipschitz Pitts test function supported in an open ball around `x`, strictly
positive on the half-radius ball (parameterized by an ambient embedding `A`). -/
private lemma exists_pittsTest_bump_aux {n : ℕ} {M : ClosedManifold n} (A : Ambient M)
    {x : M} {U : Set M} (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ (B : Set M) (ψ : Plane n M → ℝ) (c : ℝ),
      IsOpen B ∧ x ∈ B ∧ 0 < c ∧
      (∀ P, |ψ P| ≤ 1) ∧ (∀ P Q, |ψ P - ψ Q| ≤ planeDist A P Q) ∧
      (∀ P, 0 ≤ ψ P) ∧
      (∀ P, P.pt ∉ U → ψ P = 0) ∧
      (∀ P, P.pt ∈ B → c ≤ ψ P) := by
  have hcl : IsClosed (A.e.1 '' Uᶜ) := (hU.isClosed_compl.isCompact.image A.e.2.1.continuous).isClosed
  have hx_not : A.e.1 x ∉ A.e.1 '' Uᶜ := by
    rintro ⟨y, hy, hyx⟩
    exact hy (A.e.2.2.1 hyx ▸ hxU)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl (A.e.1 x) hx_not
  let B : Set M := {y : M | dist (A.e.1 y) (A.e.1 x) < r / 2}
  have hB_open : IsOpen B :=
    (Metric.isOpen_ball (x := A.e.1 x) (ε := r / 2)).preimage A.e.2.1.continuous
  have hxB : x ∈ B := by simp [B, half_pos hr]
  let D : ℝ := max 1 r
  have hD : 1 ≤ D := le_max_left _ _
  have hDpos : 0 < D := by linarith
  let ψ : Plane n M → ℝ := fun P => max 0 (r - dist (A.e.1 P.pt) (A.e.1 x)) / D
  refine ⟨B, ψ, (r / 2) / D, hB_open, hxB, by positivity, ?_, ?_, ?_, ?_, ?_⟩
  · intro P
    have h0 : 0 ≤ ψ P := div_nonneg (le_max_left _ _) hDpos.le
    rw [abs_of_nonneg h0, div_le_one hDpos]
    refine max_le hDpos.le ?_
    have hDr : r ≤ D := le_max_right _ _
    linarith [dist_nonneg (x := A.e.1 P.pt) (y := A.e.1 x)]
  · intro P Q
    have hlip : |max 0 (r - dist (A.e.1 P.pt) (A.e.1 x)) -
        max 0 (r - dist (A.e.1 Q.pt) (A.e.1 x))| ≤ dist (A.e.1 P.pt) (A.e.1 Q.pt) := by
      have h1 : |max 0 (r - dist (A.e.1 P.pt) (A.e.1 x)) -
          max 0 (r - dist (A.e.1 Q.pt) (A.e.1 x))| ≤
          |(r - dist (A.e.1 P.pt) (A.e.1 x)) - (r - dist (A.e.1 Q.pt) (A.e.1 x))| := by
        rw [max_comm 0 _, max_comm 0 _]
        exact abs_max_sub_max_le_abs _ _ _
      have h2 : (r - dist (A.e.1 P.pt) (A.e.1 x)) - (r - dist (A.e.1 Q.pt) (A.e.1 x)) =
          dist (A.e.1 Q.pt) (A.e.1 x) - dist (A.e.1 P.pt) (A.e.1 x) := by ring
      rw [h2] at h1
      exact h1.trans ((abs_dist_sub_le (A.e.1 Q.pt) (A.e.1 P.pt) (A.e.1 x)).trans_eq (dist_comm _ _))
    have hdist_le : dist (A.e.1 P.pt) (A.e.1 Q.pt) ≤ planeDist A P Q :=
      le_add_of_nonneg_right dist_nonneg
    calc |ψ P - ψ Q| = |max 0 (r - dist (A.e.1 P.pt) (A.e.1 x)) -
            max 0 (r - dist (A.e.1 Q.pt) (A.e.1 x))| / D := by
          simp only [ψ, ← sub_div, abs_div, abs_of_pos hDpos]
      _ ≤ dist (A.e.1 P.pt) (A.e.1 Q.pt) / D := div_le_div_of_nonneg_right hlip hDpos.le
      _ ≤ dist (A.e.1 P.pt) (A.e.1 Q.pt) := div_le_self dist_nonneg hD
      _ ≤ planeDist A P Q := hdist_le
  · intro P; exact div_nonneg (le_max_left _ _) hDpos.le
  · intro P hPU
    have hge : r ≤ dist (A.e.1 P.pt) (A.e.1 x) := by
      by_contra hlt
      exact hball (Metric.mem_ball.2 (not_le.1 hlt)) ⟨P.pt, hPU, rfl⟩
    simp [ψ, max_eq_left (by linarith : r - dist (A.e.1 P.pt) (A.e.1 x) ≤ 0)]
  · intro P hPB
    refine div_le_div_of_nonneg_right ?_ hDpos.le
    exact le_trans (by linarith [show dist (A.e.1 P.pt) (A.e.1 x) < r / 2 from hPB]) (le_max_right _ _)

private lemma exists_pittsTest_bump {n : ℕ} {M : ClosedManifold n} {x : M} {U : Set M}
    (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ (B : Set M) (ψ : Plane n M → ℝ) (c : ℝ),
      IsOpen B ∧ x ∈ B ∧ 0 < c ∧ IsPittsTest M ψ ∧
      (∀ P, 0 ≤ ψ P) ∧
      (∀ P, P.pt ∉ U → ψ P = 0) ∧
      (∀ P, P.pt ∈ B → c ≤ ψ P) := by
  obtain ⟨B, ψ, c, hB, hxB, hc, h1, h2, h3, h4, h5⟩ :=
    exists_pittsTest_bump_aux (canonicalAmbient M) hU hxU
  exact ⟨B, ψ, c, hB, hxB, hc, ⟨h1, h2⟩, h3, h4, h5⟩

/-- Every `cubeCell α` is connected (product of singletons and closed intervals). -/
private theorem isConnected_cubeCell {N L : ℕ} (hL : 1 ≤ L) (α : Fin N → Fin (2 * L + 1)) :
    IsConnected (cubeCell α) := by
  have hcoord : ∀ i : Fin N, IsConnected (coordCell L (α i)) := by
    intro i
    by_cases h0 : (α i).1 % 2 = 0
    · simp only [coordCell, h0, ↓reduceIte]; exact isConnected_singleton
    · simp only [coordCell, h0, ↓reduceIte]
      have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
      refine isConnected_Icc (div_le_div_of_nonneg_right ?_ hLpos.le)
      exact_mod_cast Nat.le_succ _
  have hEq : cubeCell α = Set.pi univ (fun i => coordCell L (α i)) := by
    ext x; simp [cubeCell]
  rw [hEq]
  exact isConnected_univ_pi.2 hcoord

/-- Lift a flat homotopy `IsFlatHomotopic` starting in `ZeroCycleComp m M` to a continuous
homotopy inside `ZeroCycleComp m M`. -/
private theorem lift_flatHomotopic_zeroCycleComp {n m : ℕ} {M : ClosedManifold n}
    {X : Type*} [TopologicalSpace X]
    {Φ₁ Φ₂ : C(X, ZeroCycleComp m M)}
    (hhom : IsFlatHomotopic (fun x => (Φ₁ x).1) (fun x => (Φ₂ x).1)) :
    ∃ H : C(unitInterval × X, ZeroCycleComp m M),
      (∀ x, H (0, x) = Φ₁ x) ∧ (∀ x, H (1, x) = Φ₂ x) := by
  rcases hhom with ⟨H, h0, h1⟩
  have hmem : ∀ p : unitInterval × X, H p ∈ ZeroCycleComp m M := by
    rintro ⟨t, x⟩
    have hpath : Joined (H (0, x)) (H (t, x)) :=
      ⟨⟨fun s => H (⟨(s : ℝ) * (t : ℝ), ⟨mul_nonneg s.2.1 t.2.1,
          (mul_le_mul s.2.2 t.2.2 t.2.1 zero_le_one).trans_eq (mul_one 1)⟩⟩, x),
        H.continuous.comp (((continuous_subtype_val.mul continuous_const).subtype_mk _).prodMk
          continuous_const)⟩,
        by simp, by simp⟩
    have hx0 : H (0, x) ∈ ZeroCycleComp m M := by rw [h0 x]; exact (Φ₁ x).2
    exact hx0.trans hpath
  exact ⟨⟨fun p => ⟨H p, hmem p⟩, H.continuous.subtype_mk _⟩,
    fun x => Subtype.ext (h0 x), fun x => Subtype.ext (h1 x)⟩

/-- Reflexivity and transitivity of `IsCubeFace`. -/
private theorem isCubeFace_refl {N L : ℕ} (α : Fin N → Fin (2 * L + 1)) : IsCubeFace α α :=
  fun _ => Or.inl rfl

private theorem isCubeFace_trans {N L : ℕ} {α β γ : Fin N → Fin (2 * L + 1)}
    (h1 : IsCubeFace α β) (h2 : IsCubeFace β γ) : IsCubeFace α γ := by
  intro i
  rcases h1 i with hαβ | ⟨hβodd, hαβ⟩
  · rw [hαβ]; exact h2 i
  · rcases h2 i with hβγ | ⟨hγodd, hβγ | hβγ⟩
    · rw [← hβγ]; exact Or.inr ⟨hβodd, hαβ⟩
    · omega
    · omega

set_option maxHeartbeats 800000 in
/-- **Theorem 1.3 (c) (full dimensional range):** for `m = 1` (`n ≥ 2`) or `m = n - 1`
(`3 ≤ n ≤ 7`), `g ∈ Met(M)` with property (1), `p ≥ 1`, and width generator `lam`, the
consecutive widths are strictly ordered: `ω_p^m(g) < ω_{p+1}^m(g)`. -/
theorem widthsStrictMonoGeneral
    (hN : StationaryNetworks) (hVC : VarifoldConstancy) (hMC : Mod2CycleConstancy)
    {n m : ℕ} {M : ClosedManifold n} (hdim : ValidWidthDim n m) (hM : ConnectedSpace M)
    {lam : Cocycle (ZeroCycleComp m M) (n - m)} (hgen : IsWidthGenerator n m M lam)
    (hDom : SweepoutDomainRestriction n m M lam)
    (hDisc : DiscreteInterpolation n m M) (hAlm : AlmgrenExtension n m M)
    (hHom : FlatHomotopyThreshold n m M) (hPitts : PittsVarifoldConvergence n m M)
    (hTight : PittsTightening n m M) (hFed : FedererCycleCompactness n m M)
    (hC : Lemma_2_1_C_Stmt (m := m) M) (hE : Lemma_2_1_E_Stmt (m := m) M)
    {g : SymTensor n M} (hgM : g ∈ Met n M) (hg : HasIndependentMasses g)
    {p : ℕ} (hp : 1 ≤ p) :
    mWidth m lam g hgM p < mWidth m lam g hgM (p + 1) := by
  classical
  have h2 := hdim.two_le
  have h1 := hdim.one_le
  have hmn := hdim.le_pred
  have hle : mWidth m lam g hgM p ≤ mWidth m lam g hgM (p + 1) := mWidth_le_succ hgM hp
  refine lt_of_le_of_ne hle ?_
  intro heq
  set w : ℝ≥0∞ := mWidth m lam g hgM p
  have hw_pos : 0 < w := lt_of_lt_of_le (hgen.2 g hgM).1 (mWidth_one_le (lam := lam) g hgM hp)
  have hw_fin : w ≠ ⊤ := (hgen.2 g hgM).2 p hp
  set wR : ℝ := w.toReal
  have hwR_pos : 0 < wR := ENNReal.toReal_pos hw_pos.ne' hw_fin
  have hEnv : Theorem_1_6_Stmt M lam :=
    theorem_1_6 lam hDom hDisc hAlm hHom hPitts hTight hC hE
  obtain ⟨V, hV_adm, hV_mass⟩ :=
    theorem_1_6_constPath lam hEnv h2 h1 hmn hM hgen p hp g hgM
  have hV_stat : V ∈ stationaryClass g m :=
    admissibleVarifolds_subset_stationaryClass hVC hdim hM hgM hV_adm
  have hV_fin : V univ ≠ ⊤ := by rw [hV_mass]; exact hw_fin
  have hV_real : V.real univ = wR := by rw [measureReal_def, hV_mass]
  have hV_uniq : ∀ W ∈ stationaryClass g m, W univ = w → W = V := fun W hWS hWm =>
    eq_of_mass_eq hg ⟨m, h1, hmn, hWS⟩ ⟨m, h1, hmn, hV_stat⟩ (hWm.trans hV_mass.symm)
  set N : ℕ := admissibleDim n m (p + 1)
  -- Step 1: Cycles near `V`
  have hC_fin : ({T : Mod2Cycle m M | T.1.support ⊆ varifoldSupport V}).Finite :=
    finite_cycles_supported_in_varifoldSupport hN hMC hdim hM hgM hV_adm
  -- Quotient `C` modulo zero flat distance to pick finitely many representatives separated by `ε₀ > 0`.
  let Cset : Finset (Mod2Cycle m M) := hC_fin.toFinset
  have hmem_Cset : ∀ T : Mod2Cycle m M, T ∈ Cset ↔ T.1.support ⊆ varifoldSupport V := by
    intro T; simp [Cset]
  let posPairs : Finset (Mod2Cycle m M × Mod2Cycle m M) :=
    (Cset ×ˢ Cset).filter fun q => 0 < (Mod2Cycle.flatDist g hgM q.1 q.2).toReal
  let ε₀ : ℝ :=
    if hne : posPairs.Nonempty then
      posPairs.inf' hne fun q => (Mod2Cycle.flatDist g hgM q.1 q.2).toReal
    else 1
  have hε₀_pos : 0 < ε₀ := by
    by_cases hne : posPairs.Nonempty
    · simp only [ε₀, dite_eq_left hne, Finset.lt_inf'_iff]
      intro q hq
      exact (Finset.mem_filter.1 hq).2
    · simp [ε₀, dite_eq_right hne]
  have hε₀_le : ∀ T₁ ∈ Cset, ∀ T₂ ∈ Cset,
      (Mod2Cycle.flatDist g hgM T₁ T₂).toReal = 0 ∨
      ε₀ ≤ (Mod2Cycle.flatDist g hgM T₁ T₂).toReal := by
    intro T₁ hT₁ T₂ hT₂
    by_cases h0 : (Mod2Cycle.flatDist g hgM T₁ T₂).toReal = 0
    · exact Or.inl h0
    · right
      have hpos : 0 < (Mod2Cycle.flatDist g hgM T₁ T₂).toReal :=
        lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm h0)
      have hmem : (T₁, T₂) ∈ posPairs :=
        Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hT₁, hT₂⟩, hpos⟩
      have hne : posPairs.Nonempty := ⟨(T₁, T₂), hmem⟩
      simp only [ε₀, dite_eq_left hne]
      exact Finset.inf'_le (f := fun q : Mod2Cycle m M × Mod2Cycle m M =>
        (Mod2Cycle.flatDist g hgM q.1 q.2).toReal) hmem
  -- Build a maximal flat-separated subset `C'` of `Cset`.
  have hC'_ex : ∃ C' : Finset (Mod2Cycle m M), C' ⊆ Cset ∧
      (∀ T ∈ Cset, ∃ T' ∈ C', (Mod2Cycle.flatDist g hgM T T').toReal = 0) ∧
      (∀ T₁ ∈ C', ∀ T₂ ∈ C', T₁ ≠ T₂ → ε₀ ≤ (Mod2Cycle.flatDist g hgM T₁ T₂).toReal) := by
    have haux : ∀ S : Finset (Mod2Cycle m M), S ⊆ Cset →
        ∃ C' : Finset (Mod2Cycle m M), C' ⊆ S ∧
          (∀ T ∈ S, ∃ T' ∈ C', (Mod2Cycle.flatDist g hgM T T').toReal = 0) ∧
          (∀ T₁ ∈ C', ∀ T₂ ∈ C', T₁ ≠ T₂ → ε₀ ≤ (Mod2Cycle.flatDist g hgM T₁ T₂).toReal) := by
      intro S
      refine Finset.induction_on S ?_ ?_
      · intro _; exact ⟨∅, Finset.Subset.refl _, fun _ h => by simp at h, fun _ h => by simp at h⟩
      · intro a s ha ih hsub
        obtain ⟨C', hC's, hcov, hsep⟩ := ih ((Finset.subset_insert a s).trans hsub)
        by_cases hex : ∃ T' ∈ C', (Mod2Cycle.flatDist g hgM a T').toReal = 0
        · refine ⟨C', hC's.trans (Finset.subset_insert a s), fun T hT => ?_, hsep⟩
          rcases Finset.mem_insert.1 hT with rfl | hTs
          · exact hex
          · exact hcov T hTs
        · push Not at hex
          refine ⟨insert a C', Finset.insert_subset_insert a hC's, fun T hT => ?_, ?_⟩
          · rcases Finset.mem_insert.1 hT with rfl | hTs
            · refine ⟨T, Finset.mem_insert_self _ _, ?_⟩
              have h0 : Mod2Cycle.flatDist g hgM T T = 0 :=
                le_antisymm ((Mod2Cycle.flatDist_le_mass_sub g hgM T T).trans_eq (by
                  change (T.1 + T.1).mass g hgM = 0
                  rw [RectChain.add_self, RectChain.mass_zero])) zero_le
              simp [h0]
            · obtain ⟨T', hT', h0⟩ := hcov T hTs
              exact ⟨T', Finset.mem_insert_of_mem hT', h0⟩
          · intro T₁ hT₁ T₂ hT₂ hne
            have haC : a ∈ Cset := hsub (Finset.mem_insert_self a s)
            rcases Finset.mem_insert.1 hT₁ with h1a | h1' <;>
              rcases Finset.mem_insert.1 hT₂ with h2a | h2'
            · exact absurd (h1a.trans h2a.symm) hne
            · rw [h1a]
              exact (hε₀_le a haC T₂ (hsub (Finset.mem_insert_of_mem (hC's h2')))).resolve_left (hex T₂ h2')
            · rw [h2a, Mod2Cycle.flatDist_symm]
              exact (hε₀_le a haC T₁ (hsub (Finset.mem_insert_of_mem (hC's h1')))).resolve_left (hex T₁ h1')
            · exact hsep T₁ h1' T₂ h2' hne
    exact haux Cset (Finset.Subset.refl _)
  obtain ⟨C', hC'_sub, hC'_cov, hC'_sep⟩ := hC'_ex
  obtain ⟨η₀, hη₀, hThr⟩ := hHom h2 h1 hmn hM g hgM N
  set ε : ℝ := min (ε₀ / 3) (η₀ / 3)
  have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
  have h3ε_le_ε₀ : 3 * ε ≤ ε₀ := by linarith [min_le_left (ε₀ / 3) (η₀ / 3)]
  have h3ε_le_η₀ : 3 * ε ≤ η₀ := by linarith [min_le_right (ε₀ / 3) (η₀ / 3)]
  -- Compactness: cycles whose varifolds are `pittsDist`-close to `V` are `flatDist`-close to `C'`.
  have hStep1_near : ∃ δ : ℝ, 0 < δ ∧ ∀ T : Mod2Cycle m M,
      pittsDist (T.varifold g hgM) V ≤ δ →
      ∃ T₀ ∈ C', (Mod2Cycle.flatDist g hgM T T₀).toReal < ε := by
    by_contra hno
    push Not at hno
    have hbad : ∀ j : ℕ, ∃ T : Mod2Cycle m M,
        pittsDist (T.varifold g hgM) V ≤ 1 / ((j : ℝ) + 1) ∧
        ∀ T₀ ∈ C', ε ≤ (Mod2Cycle.flatDist g hgM T T₀).toReal :=
      fun j => hno (1 / ((j : ℝ) + 1)) (by positivity)
    choose Tseq hT_pitts hT_far using hbad
    have hT_mass : ∀ j, ((Tseq j).mass g hgM).toReal ≤ wR + 1 := by
      intro j
      have h1' := abs_mass_sub_le_pittsDist (RectChain.varifold_univ_ne_top g hgM (Tseq j).1) hV_fin
      have hle1 : (1 : ℝ) / ((j : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) j]) (by positivity)
      have hreal : (RectChain.varifold g hgM (Tseq j).1).real univ = ((Tseq j).mass g hgM).toReal := rfl
      have hp_j : pittsDist (RectChain.varifold g hgM (Tseq j).1) V ≤ 1 / ((j : ℝ) + 1) := hT_pitts j
      rw [hreal, hV_real] at h1'
      linarith [(abs_le.1 h1').2]
    obtain ⟨φ, T₀, Q, hφ, hQ_bd, hQ_lim, hT₀_lsc⟩ := hFed h2 h1 hmn hM g hgM Tseq (wR + 1) hT_mass
    -- Show `T₀.1.support ⊆ varifoldSupport V`.
    have hT₀_supp : T₀.1.support ⊆ varifoldSupport V := by
      intro x hx
      by_contra hxV
      unfold varifoldSupport at hxV
      simp only [mem_ofPred_eq, not_forall, not_lt] at hxV
      obtain ⟨U, hU_open, hxU, hVU0⟩ := hxV
      have hVU_zero : varifoldWeight V U = 0 := le_antisymm hVU0 zero_le
      obtain ⟨B, ψ, c, hB_open, hxB, hc_pos, hψ_test, hψ_nn, hψ_out, hψ_B⟩ :=
        exists_pittsTest_bump hU_open hxU
      -- `∫ ψ ∂V = 0` because `ψ` vanishes outside `Plane.pt ⁻¹' U` and `V(Plane.pt ⁻¹' U) = 0`.
      have hV_preU : V (Plane.pt ⁻¹' U) = 0 := by
        rwa [varifoldWeight, Measure.map_apply continuous_plane_pt.measurable hU_open.measurableSet] at hVU_zero
      have hint_V : ∫ P, ψ P ∂V = 0 := by
        refine integral_eq_zero_of_ae ?_
        filter_upwards [measure_mono_null (fun P (hP : ψ P ≠ 0) => by
          by_contra hnot; exact hP (hψ_out P hnot)) hV_preU] with P hP
        exact hP
      -- `cycleWeight (Tseq (φ l)) B → 0` via `abs_integral_sub_le_pittsDist`.
      have hB_lim : Tendsto (fun l => (cycleWeight g hgM (Tseq (φ l)) B).toReal) atTop (𝓝 0) := by
        refine squeeze_zero (fun _ => ENNReal.toReal_nonneg) (fun l => ?_)
          (show Tendsto (fun l : ℕ => (1 / ((φ l : ℝ) + 1)) / c) atTop (𝓝 0) by
            simpa [zero_div] using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
              hφ.tendsto_atTop).div_const c)
        have hfin_l : ((Tseq (φ l)).varifold g hgM) univ ≠ ⊤ :=
          RectChain.varifold_univ_ne_top g hgM (Tseq (φ l)).1
        have : IsFiniteMeasure ((Tseq (φ l)).varifold g hgM) := ⟨hfin_l.lt_top⟩
        have hint_le : c * (cycleWeight g hgM (Tseq (φ l)) B).toReal ≤
            ∫ P, ψ P ∂((Tseq (φ l)).varifold g hgM) := by
          have hBm : MeasurableSet (Plane.pt ⁻¹' B) := continuous_plane_pt.measurable hB_open.measurableSet
          calc c * (cycleWeight g hgM (Tseq (φ l)) B).toReal
              = ∫ _P in Plane.pt ⁻¹' B, c ∂((Tseq (φ l)).varifold g hgM) := by
                rw [setIntegral_const, smul_eq_mul, mul_comm]; rfl
            _ ≤ ∫ P in Plane.pt ⁻¹' B, ψ P ∂((Tseq (φ l)).varifold g hgM) :=
                setIntegral_mono_on (integrableOn_const (by simp))
                  (hψ_test.integrable hfin_l).integrableOn hBm (fun P hP => hψ_B P hP)
            _ ≤ ∫ P, ψ P ∂((Tseq (φ l)).varifold g hgM) :=
                setIntegral_le_integral (hψ_test.integrable hfin_l) (Eventually.of_forall hψ_nn)
        have hpitts_l := abs_integral_sub_le_pittsDist hfin_l hV_fin hψ_test
        rw [hint_V, sub_zero, abs_of_nonneg (integral_nonneg hψ_nn)] at hpitts_l
        rw [le_div_iff₀ hc_pos, mul_comm]
        exact hint_le.trans (hpitts_l.trans (hT_pitts (φ l)))
      have hT₀_B : (cycleWeight g hgM T₀ B).toReal ≤ 0 := by
        have h1' := hT₀_lsc B hB_open
        rw [hB_lim.liminf_eq] at h1'
        exact h1'
      have hT₀_B0 : cycleWeight g hgM T₀ B = 0 := by
        have hle0 : (cycleWeight g hgM T₀ B).toReal = 0 :=
          le_antisymm hT₀_B ENNReal.toReal_nonneg
        have hfin0 : cycleWeight g hgM T₀ B ≠ ⊤ :=
          ne_top_of_le_ne_top (RectChain.varifold_univ_ne_top g hgM T₀.1) (measure_mono (subset_univ _))
        exact (ENNReal.toReal_eq_zero_iff _).1 hle0 |>.resolve_right hfin0
      have hmass_res : (T₀.1.restrict B hB_open.measurableSet).mass g hgM = 0 := by
        rw [RectChain.mass_restrict_eq_varifold g hgM T₀.1 hB_open.measurableSet]
        exact hT₀_B0
      exact (hx B hB_open hxB g hgM).ne' hmass_res
    obtain ⟨T', hT'_C', hT₀T'⟩ := hC'_cov T₀ ((hmem_Cset T₀).2 hT₀_supp)
    -- `flatDist (Tseq (φ l)) T' → 0`, contradicting `hT_far`.
    have hfd_lim : Tendsto (fun l => (Mod2Cycle.flatDist g hgM (Tseq (φ l)) T').toReal) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ => ENNReal.toReal_nonneg) (fun l => ?_) hQ_lim
      have htri : (Mod2Cycle.flatDist g hgM (Tseq (φ l)) T').toReal ≤
          (Mod2Cycle.flatDist g hgM (Tseq (φ l)) T₀).toReal +
          (Mod2Cycle.flatDist g hgM T₀ T').toReal := by
        have ht := Mod2Cycle.flatDist_triangle g hgM (Tseq (φ l)) T₀ T'
        have hf1 := Mod2Cycle.flatDist_ne_top g hgM (Tseq (φ l)) T₀
        have hf2 := Mod2Cycle.flatDist_ne_top g hgM T₀ T'
        exact (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hf1, hf2⟩) ht).trans_eq
          (ENNReal.toReal_add hf1 hf2)
      rw [hT₀T', add_zero] at htri
      have hleQ : Mod2Cycle.flatDist g hgM (Tseq (φ l)) T₀ ≤ (Q l).mass g hgM := by
        rw [Mod2Cycle.flatDist_symm]
        unfold Mod2Cycle.flatDist
        refine iInf_le_of_le 0 (iInf_le_of_le (Q l) (iInf_le_of_le ?_ ?_))
        · simpa [RectChain.add_zero] using hQ_bd l
        · simp [RectChain.mass_zero]
      exact htri.trans (ENNReal.toReal_mono (RectChain.mass_ne_top g hgM (Q l)) hleQ)
    exact absurd (ge_of_tendsto hfd_lim (Eventually.of_forall fun l => hT_far (φ l) T' hT'_C'))
      (not_le.2 hε_pos)
  obtain ⟨δ, hδ_pos, hStep1_near⟩ := hStep1_near
  -- Step 1 coboundary claim: any flat-continuous map on a cubical subcomplex `Y ⊆ [0, 1]^N` staying
  -- within `δ` of `V` pulls back `lam` to a coboundary.
  have hStep1_cob : ∀ (L : ℕ) (Y : CubicalComplex N L) (Φ : C(Y.carrier, ZeroCycleComp m M)),
      (∀ x : Y.carrier, pittsDist ((Φ x).1.varifold g hgM) V ≤ δ) →
      IsCoboundary (cochainPullback Φ lam.1) := by
    intro L Y Φ hΦδ
    have hd_pos : 1 ≤ n - m := by omega
    -- Open flat balls around `T₀ ∈ C'` are pairwise disjoint and cover `range (fun x => (Φ x).1)`.
    let flatBall : Mod2Cycle m M → Set (Mod2Cycle m M) :=
      fun T₀ => {T | Mod2Cycle.flatDist g hgM T T₀ < ENNReal.ofReal ε}
    have hball_open : ∀ T₀, IsOpen (flatBall T₀) := fun T₀ => by
      have hEq : flatBall T₀ = {T | Mod2Cycle.flatDist g hgM T₀ T < ENNReal.ofReal ε} := by
        ext T; simp [flatBall, Mod2Cycle.flatDist_symm]
      rw [hEq]; exact isOpen_flatBall g hgM T₀ (ENNReal.ofReal ε)
    have hball_disj : ∀ T₁ ∈ C', ∀ T₂ ∈ C', T₁ ≠ T₂ → Disjoint (flatBall T₁) (flatBall T₂) := by
      intro T₁ h1' T₂ h2' hne
      rw [Set.disjoint_left]
      intro T hT1 hT2
      have htri := Mod2Cycle.flatDist_triangle g hgM T₁ T T₂
      rw [Mod2Cycle.flatDist_symm g hgM T₁ T] at htri
      have hf1 := Mod2Cycle.flatDist_ne_top g hgM T T₁
      have hf2 := Mod2Cycle.flatDist_ne_top g hgM T T₂
      have hlt1 : (Mod2Cycle.flatDist g hgM T T₁).toReal < ε :=
        ENNReal.toReal_lt_of_lt_ofReal hT1
      have hlt2 : (Mod2Cycle.flatDist g hgM T T₂).toReal < ε :=
        ENNReal.toReal_lt_of_lt_ofReal hT2
      have hsum : (Mod2Cycle.flatDist g hgM T₁ T₂).toReal < 2 * ε := by
        have htr : (Mod2Cycle.flatDist g hgM T₁ T₂).toReal ≤
            (Mod2Cycle.flatDist g hgM T T₁).toReal + (Mod2Cycle.flatDist g hgM T T₂).toReal :=
          (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hf1, hf2⟩) htri).trans_eq
            (ENNReal.toReal_add hf1 hf2)
        linarith
      linarith [hC'_sep T₁ h1' T₂ h2' hne]
    -- Partition `Y.carrier` into pairwise disjoint open preimages `U T₀ := (Φ ·).1 ⁻¹' flatBall T₀`.
    let U : {T₀ // T₀ ∈ C'} → Set Y.carrier := fun T₀ => {x | (Φ x).1 ∈ flatBall T₀.1}
    have hU_open : ∀ T₀, IsOpen (U T₀) := fun T₀ =>
      (hball_open T₀.1).preimage (continuous_subtype_val.comp Φ.continuous)
    have hU_cov : ⋃ T₀ : {T₀ // T₀ ∈ C'}, U T₀ = univ := by
      ext x; simp only [mem_iUnion, mem_univ, iff_true]
      obtain ⟨T₀, hT₀, hlt⟩ := hStep1_near (Φ x).1 (hΦδ x)
      refine ⟨⟨T₀, hT₀⟩, ?_⟩
      change Mod2Cycle.flatDist g hgM (Φ x).1 T₀ < ENNReal.ofReal ε
      rw [← ENNReal.ofReal_toReal (Mod2Cycle.flatDist_ne_top g hgM (Φ x).1 T₀)]
      exact (ENNReal.ofReal_lt_ofReal_iff hε_pos).2 hlt
    have hU_disj : Pairwise fun a b : {T₀ // T₀ ∈ C'} => Disjoint (U a) (U b) := by
      intro a b hab
      refine Set.disjoint_left.2 fun x ha hb =>
        Set.disjoint_left.1 (hball_disj a.1 a.2 b.1 b.2 (fun h => hab (Subtype.ext h))) ha hb
    refine isCoboundary_of_disjoint_open_cover hd_pos U hU_open hU_cov hU_disj _ fun a => ?_
    -- Each `U a` is the carrier of a cubical subcomplex `Y_a` of `Y`!
    by_cases hUa_ne : (U a).Nonempty
    swap
    · -- Empty `U a`: any cochain of degree `d ≥ 1` on an empty type is a coboundary.
      have hempty : IsEmpty (U a) := ⟨fun x => hUa_ne ⟨x.1, x.2⟩⟩
      have hcob_empty : ∀ {d : ℕ}, 1 ≤ d → ∀ (c : SingularCochain (U a) d), IsCoboundary c := by
        rintro (_ | k) hd c
        · omega
        · refine ⟨0, ?_⟩
          funext σ
          have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
          exact False.elim (hempty.false (σ ⟨fun _ => 1 / ((k : ℝ) + 2), by
            refine ⟨fun _ => by positivity, ?_⟩
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            push_cast
            field_simp
            ring⟩))
      exact hcob_empty hd_pos _
    · obtain ⟨x₀, hx₀⟩ := hUa_ne
      -- Show `U a` is the exact carrier of the subcomplex `Ya` of cells contained in `U a`.
      let Ya : CubicalComplex N L :=
        { pos := Y.pos
          cells := Y.cells.filter fun α => ∀ x : Y.carrier, x.1 ∈ cubeCell α → x ∈ U a
          face_closed := fun {α β} hα hface => by
            rw [Finset.mem_filter] at hα ⊢
            exact ⟨Y.face_closed hα.1 hface,
              fun x hx => hα.2 x (CubicalComplex.cubeCell_subset_of_isCubeFace Y.pos hface hx)⟩ }
      have hYa_eq : ∀ x : Y.carrier, x.1 ∈ Ya.carrier ↔ x ∈ U a := by
        intro x
        constructor
        · intro hx
          obtain ⟨α, hα, hxα⟩ := mem_iUnion₂.1 hx
          exact (Finset.mem_filter.1 hα).2 x hxα
        · intro hx
          obtain ⟨α, hα, hxα⟩ := mem_iUnion₂.1 x.2
          refine mem_iUnion₂.2 ⟨α, Finset.mem_filter.2 ⟨hα, fun y hy => ?_⟩, hxα⟩
          -- Connectedness of `cubeCell α` forces the entire cell into `U a`.
          have hconn : IsConnected {z : Y.carrier | z.1 ∈ cubeCell α} := by
            have hsub : cubeCell α ⊆ Y.carrier := fun z hz => mem_iUnion₂.2 ⟨α, hα, hz⟩
            have hEq : {z : Y.carrier | z.1 ∈ cubeCell α} =
                (fun z : cubeCell α => (⟨z.1, hsub z.2⟩ : Y.carrier)) '' univ := by
              ext z; simp only [mem_ofPred_eq, mem_image, mem_univ, true_and, Subtype.exists]
              exact ⟨fun hz => ⟨z.1, hz, Subtype.ext rfl⟩, fun ⟨_, hz, hEq⟩ => hEq ▸ hz⟩
            rw [hEq]
            have : ConnectedSpace (cubeCell α) :=
              isConnected_iff_connectedSpace.1 (isConnected_cubeCell Y.pos α)
            exact isConnected_univ.image _
              ((continuous_subtype_val.subtype_mk _).continuousOn)
          have hclopen : IsClopen (U a) :=
            ⟨by
              have hEq : (U a)ᶜ = ⋃ b ≠ a, U b := by
                ext z; simp only [mem_compl_iff, mem_iUnion]
                constructor
                · intro hza
                  have hz : z ∈ ⋃ b, U b := hU_cov.symm ▸ mem_univ z
                  obtain ⟨b, hzb⟩ := mem_iUnion.1 hz
                  exact ⟨b, fun hba => hza (hba ▸ hzb), hzb⟩
                · rintro ⟨b, hba, hzb⟩ hza
                  exact Set.disjoint_left.1 (hU_disj hba) hzb hza
              rw [← isOpen_compl_iff, hEq]
              exact isOpen_iUnion fun b => isOpen_iUnion fun _ => hU_open b,
            hU_open a⟩
          exact hconn.isPreconnected.subset_left_of_subset_union
            (hU_open a) hclopen.1.isOpen_compl disjoint_compl_right
            (by rw [union_compl_self]; exact subset_univ _)
            ⟨x, hxα, hx⟩ hy
      -- Build the homeomorphism `e : U a ≃ₜ Ya.carrier` and apply `(T3)` on `Ya`.
      have hYa_sub : Ya.carrier ⊆ Y.carrier := fun _ hx =>
        let ⟨α, hα, hxα⟩ := mem_iUnion₂.1 hx
        mem_iUnion₂.2 ⟨α, (Finset.mem_filter.1 hα).1, hxα⟩
      let Φa : C(Ya.carrier, ZeroCycleComp m M) :=
        Φ.comp ⟨fun z => ⟨z.1, hYa_sub z.2⟩, continuous_subtype_val.subtype_mk _⟩
      let Φa_const : C(Ya.carrier, ZeroCycleComp m M) := ContinuousMap.const Ya.carrier (Φ x₀)
      have hclose : ∀ z : Ya.carrier,
          (Mod2Cycle.flatDist g hgM (Φa z).1 (Φa_const z).1).toReal < η₀ := by
        intro z
        change (Mod2Cycle.flatDist g hgM (Φa z).1 (Φ x₀).1).toReal < η₀
        have hzUa : (⟨z.1, hYa_sub z.2⟩ : Y.carrier) ∈ U a := (hYa_eq ⟨z.1, hYa_sub z.2⟩).1 z.2
        have hlt1 : (Mod2Cycle.flatDist g hgM (Φa z).1 a.1).toReal < ε :=
          ENNReal.toReal_lt_of_lt_ofReal hzUa
        have hlt2 : (Mod2Cycle.flatDist g hgM (Φ x₀).1 a.1).toReal < ε :=
          ENNReal.toReal_lt_of_lt_ofReal hx₀
        have htri := Mod2Cycle.flatDist_triangle g hgM (Φa z).1 a.1 (Φ x₀).1
        rw [Mod2Cycle.flatDist_symm g hgM a.1 (Φ x₀).1] at htri
        have hf1 := Mod2Cycle.flatDist_ne_top g hgM (Φa z).1 a.1
        have hf2 := Mod2Cycle.flatDist_ne_top g hgM (Φ x₀).1 a.1
        have htr : (Mod2Cycle.flatDist g hgM (Φa z).1 (Φ x₀).1).toReal ≤
            (Mod2Cycle.flatDist g hgM (Φa z).1 a.1).toReal +
            (Mod2Cycle.flatDist g hgM (Φ x₀).1 a.1).toReal :=
          (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hf1, hf2⟩) htri).trans_eq
            (ENNReal.toReal_add hf1 hf2)
        linarith
      have hhom_raw : IsFlatHomotopic (fun z => (Φa z).1) (fun z => (Φa_const z).1) :=
        hThr L Ya ⟨fun z => (Φa z).1, continuous_subtype_val.comp Φa.continuous⟩
          ⟨fun z => (Φa_const z).1, continuous_subtype_val.comp Φa_const.continuous⟩ hclose
      obtain ⟨H, hH0, hH1⟩ := lift_flatHomotopic_zeroCycleComp hhom_raw
      have hsub_cob : IsCoboundary (cochainPullback Φa lam.1 - cochainPullback Φa_const lam.1) :=
        isCoboundary_sub_of_homotopic_ge1 hd_pos lam.2 H hH0 hH1
      have hconst_cob : IsCoboundary (cochainPullback Φa_const lam.1) :=
        isCoboundary_cochainPullback_const hd_pos lam.2 (Φ x₀)
      have hΦa_cob : IsCoboundary (cochainPullback Φa lam.1) := by
        have hEq : cochainPullback Φa lam.1 =
            (cochainPullback Φa lam.1 - cochainPullback Φa_const lam.1) +
            cochainPullback Φa_const lam.1 := by abel
        rw [hEq]
        exact isCoboundary_add_ge1 hd_pos hsub_cob hconst_cob
      -- Pull back along `toYa : C(U a, Ya.carrier)`.
      let toYa : C(U a, Ya.carrier) :=
        ⟨fun u => ⟨u.1.1, (hYa_eq u.1).2 u.2⟩,
          (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
      have hcomp_eq : cochainPullback (⟨Subtype.val, continuous_subtype_val⟩ : C(U a, Y.carrier))
          (cochainPullback Φ lam.1) = cochainPullback toYa (cochainPullback Φa lam.1) := by
        funext σ; rfl
      rw [hcomp_eq]
      exact isCoboundary_cochainPullback toYa hΦa_cob
  -- Step 2 & Step 3: Compact set `K`, localized deformation `Prop 4.2`, sweepouts away from `V`
  obtain ⟨h, hhat, hh_le, hh_stat, hh_cont, hh_var, hh_hom⟩ :=
    hTight h2 h1 hmn hM g hgM (wR + 2) (by positivity)
  let K : Set (Measure (Plane n M)) :=
    {W | IsMVarifold m W ∧ IsStationary g W ∧ W.real univ = wR ∧ δ / 2 ≤ pittsDist W V}
  have hK_m : ∀ W ∈ K, IsMVarifold m W := fun _ hW => hW.1
  have hK_comp : ∀ Wseq : ℕ → Measure (Plane n M), (∀ j, Wseq j ∈ K) →
      ∃ (φ : ℕ → ℕ) (W : Measure (Plane n M)), StrictMono φ ∧ W ∈ K ∧
        Tendsto (fun j => pittsDist (Wseq (φ j)) W) atTop (𝓝 0) := by
    intro Wseq hWseq
    obtain ⟨φ, W, hφ, hW_fin, _, hW_lim⟩ :=
      varifold_seqCompact_of_mass_le (fun j => (hWseq j).1.1) (fun j => (hWseq j).2.2.1.le)
    have hW_pitts : Tendsto (fun j => pittsDist (Wseq (φ j)) W) atTop (𝓝 0) :=
      tendsto_pittsDist_of_varifoldTendsto (fun j => (hWseq (φ j)).1.1) hW_fin hW_lim
    have hW_m : IsMVarifold m W :=
      isMVarifold_of_varifoldTendsto hW_lim hW_fin (fun j => (hWseq (φ j)).1)
    have hW_stat : IsStationary g W :=
      isStationary_of_varifoldTendsto hgM hW_lim hW_fin fun j => (hWseq (φ j)).2.1
    have hW_mass : W.real univ = wR :=
      tendsto_nhds_unique hW_lim.tendsto_mass (by
        simp_rw [(hWseq _).2.2.1]; exact tendsto_const_nhds)
    have hW_dist : δ / 2 ≤ pittsDist W V := by
      by_contra hlt
      push Not at hlt
      have hlt_ev : ∀ᶠ j in atTop, pittsDist (Wseq (φ j)) W < δ / 2 - pittsDist W V :=
        hW_pitts.eventually (Iio_mem_nhds (by linarith))
      obtain ⟨j, hj⟩ := hlt_ev.exists
      have htri := pittsDist_triangle (hWseq (φ j)).1.1 hW_fin hV_fin
      linarith [(hWseq (φ j)).2.2.2]
    exact ⟨φ, W, hφ, ⟨hW_m, hW_stat, hW_mass, hW_dist⟩, hW_pitts⟩
  have hK_notAM : ∀ W ∈ K, ∃ A : Fin (admissibleCount n m (p + 1)) → Set M,
      IsAdmissibleFamily g m (p + 1) A ∧ ∀ i, ¬ IsAlmostMinimizingIn m g hgM (A i) W := by
    intro W hW
    by_contra hall
    push Not at hall
    have hW_ne0 : W ≠ 0 := by
      intro h0
      have h1' := hW.2.2.1
      rw [h0, measureReal_zero] at h1'
      exact hwR_pos.ne h1'
    have hW_adm : W ∈ admissibleVarifolds m (p + 1) g :=
      hE h2 h1 hmn hM (p + 1) (by omega) g hgM W hW_ne0 hW.1 hW.2.1 hall
    have hW_S : W ∈ stationaryClass g m :=
      admissibleVarifolds_subset_stationaryClass hVC hdim hM hgM hW_adm
    have hW_univ : W univ = w := by
      have h1' : W.real univ = w.toReal := hW.2.2.1
      rwa [measureReal_def, ENNReal.toReal_eq_toReal_iff' hW.1.1 hw_fin] at h1'
    have hWV : W = V := hV_uniq W hW_S hW_univ
    have h0 : pittsDist W V = 0 := by rw [hWV]; exact pittsDist_self V
    linarith [hW.2.2.2]
  obtain ⟨r, κ, hr_pos, hκ_pos, hDef⟩ :=
    proposition_4_2 hAlm hHom h2 h1 hmn hM (p + 1) (by omega) g hgM K hK_m hK_comp hK_notAM
  -- For each `j`, construct the tightened + interpolated `(p+1)`-sweepout `Φ_j''` and split into
  -- `Y_j` (close to `V`) and `Z_j` (away from `V`, still a `p`-sweepout).
  have hStep2 : ∀ j : ℕ, ∃ (L : ℕ) (Z : CubicalComplex N L)
      (Φorig : Z.carrier → Mod2Cycle m M) (Φ' : C(Z.carrier, ZeroCycleComp m M)),
      IsMSweepout m p lam g hgM Z Φ' ∧
      IsMassContinuous g hgM (fun x => (Φ' x).1) ∧
      (∀ x : Z.carrier, ((Φorig x).mass g hgM).toReal ≤ wR + 1 / ((j : ℝ) + 1)) ∧
      (∀ x : Z.carrier, ((Φ' x).1.mass g hgM).toReal ≤ wR + 2 / ((j : ℝ) + 1)) ∧
      (∀ x : Z.carrier, pittsDist ((Φ' x).1.varifold g hgM) (h ((Φorig x).varifold g hgM)) ≤
        1 / ((j : ℝ) + 1)) ∧
      (∀ x : Z.carrier, δ / 2 < pittsDist ((Φ' x).1.varifold g hgM) V) := by
    intro j
    have hj_pos : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
    have hj_le1 : 1 / ((j : ℝ) + 1) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) j]) (by positivity)
    obtain ⟨L₀, X₀, Φ₀, _, hsw₀, hmc₀, hmass₀⟩ :=
      hDom h2 h1 hmn hM hgen g hgM (p + 1) (by omega) (1 / ((j : ℝ) + 1)) hj_pos
    have hmass₀_real : ∀ x : X₀.carrier, ((Φ₀ x).1.mass g hgM).toReal ≤ wR + 1 / ((j : ℝ) + 1) := by
      intro x
      have h1' := hmass₀ x
      rw [← heq] at h1'
      have hfin_rhs : w + ENNReal.ofReal (1 / ((j : ℝ) + 1)) ≠ ⊤ :=
        ENNReal.add_ne_top.2 ⟨hw_fin, ENNReal.ofReal_ne_top⟩
      exact (ENNReal.toReal_mono hfin_rhs h1').trans_eq
        (by rw [ENNReal.toReal_add hw_fin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hj_pos.le])
    have hΦ₀_F : IsFContinuous g hgM (fun x : X₀.carrier => (Φ₀ x).1) :=
      hmc₀.isFContinuous
    obtain ⟨hhΦ_F, hhΦ_hom⟩ :=
      hh_hom N L₀ X₀ (fun x => (Φ₀ x).1) hΦ₀_F (fun x => by linarith [hmass₀_real x])
    obtain ⟨Ψ₁, hΨ₁_mc, hΨ₁_hom, hΨ₁_mass, hΨ₁_pitts⟩ :=
      continuous_interpolation_T1 h2 h1 hmn hM hDisc hAlm hHom hPitts hgM X₀
        (fun x => hhat (Φ₀ x).1) hhΦ_F hj_pos
    have hhom_01 : IsFlatHomotopic (fun x : X₀.carrier => (Φ₀ x).1) Ψ₁ :=
      hhΦ_hom.trans hΨ₁_hom
    obtain ⟨Φ₁, hΦ₁_eq, hΦ₁_sw⟩ :=
      isMSweepout_of_flatHomotopic_massContinuous h1 hmn hsw₀ hΨ₁_mc hhom_01
    have hΦ₁_mass : ∀ x : X₀.carrier, ((Φ₁ x).1.mass g hgM).toReal ≤ wR + 2 / ((j : ℝ) + 1) := by
      intro x
      rw [hΦ₁_eq x]
      have h1' := hΨ₁_mass x
      have h2' : ((hhat (Φ₀ x).1).mass g hgM).toReal ≤ ((Φ₀ x).1.mass g hgM).toReal := by
        have hle_m : ((Φ₀ x).1.varifold g hgM).real univ ≤ wR + 2 := by
          have hr : ((Φ₀ x).1.varifold g hgM).real univ = ((Φ₀ x).1.mass g hgM).toReal := rfl
          linarith [hmass₀_real x]
        have hvar := hh_var (Φ₀ x).1 hle_m
        have hle' := (hh_le ((Φ₀ x).1.varifold g hgM) (mod2Cycle_isMVarifold g hgM _) hle_m).2
        change ((hhat (Φ₀ x).1).varifold g hgM).real univ ≤ ((Φ₀ x).1.varifold g hgM).real univ
        rw [hvar]; exact hle'
      have hsum : 1 / ((j : ℝ) + 1) + 1 / ((j : ℝ) + 1) = 2 / ((j : ℝ) + 1) := by ring
      linarith [hmass₀_real x]
    have hΦ₁_pitts : ∀ x : X₀.carrier,
        pittsDist ((Φ₁ x).1.varifold g hgM) (h ((Φ₀ x).1.varifold g hgM)) ≤ 1 / ((j : ℝ) + 1) := by
      intro x
      have hle_m : ((Φ₀ x).1.varifold g hgM).real univ ≤ wR + 2 := by
        have hr : ((Φ₀ x).1.varifold g hgM).real univ = ((Φ₀ x).1.mass g hgM).toReal := rfl
        linarith [hmass₀_real x]
      rw [hΦ₁_eq x, ← hh_var (Φ₀ x).1 hle_m]
      exact hΨ₁_pitts x
    -- Subdivide `X₀` so mass (hence `pittsDist`) varies by at most `δ / 2` on each cell.
    obtain ⟨k, hk, hosc⟩ := hΨ₁_mc.exists_subdivide_osc_le (half_pos hδ_pos)
    let X' : CubicalComplex N (k * L₀) := X₀.subdivide k hk
    have hcar_eq : X'.carrier = X₀.carrier := CubicalComplex.carrier_subdivide X₀ k hk
    let toX₀ : C(X'.carrier, X₀.carrier) :=
      ⟨fun x => ⟨x.1, hcar_eq ▸ x.2⟩, continuous_subtype_val.subtype_mk _⟩
    let Φ₁' : C(X'.carrier, ZeroCycleComp m M) := Φ₁.comp toX₀
    have hΦ₁'_sw : IsMSweepout m (p + 1) lam g hgM X' Φ₁' := by
      refine ⟨?_, ?_, ?_⟩
      · -- `toX₀` is a homeomorphism, so `HasNonzeroCupPow` is preserved.
        intro hcob
        apply hΦ₁_sw.1
        let fromX₀ : C(X₀.carrier, X'.carrier) :=
          ⟨fun x => ⟨x.1, hcar_eq.symm ▸ x.2⟩, continuous_subtype_val.subtype_mk _⟩
        have hcomp : Φ₁'.comp fromX₀ = Φ₁ := ContinuousMap.ext fun x => rfl
        have hEq : cochainCupPow (cochainPullback Φ₁ lam.1) (p + 1) =
            cochainPullback fromX₀ (cochainCupPow (cochainPullback Φ₁' lam.1) (p + 1)) := by
          rw [cochainPullback_cupPow]
          refine congrArg (fun c => cochainCupPow c (p + 1)) ?_
          funext σ
          change lam.1 (Φ₁.comp σ) = lam.1 (Φ₁'.comp (fromX₀.comp σ))
          rw [← ContinuousMap.comp_assoc, hcomp]
        rw [hEq]
        exact isCoboundary_cochainPullback fromX₀ hcob
      · exact ne_top_of_le_ne_top hΦ₁_sw.2.1 (iSup_le fun x => le_iSup (fun y : X₀.carrier => (Φ₁ y).1.mass g hgM) (toX₀ x))
      · have hEq : (fun r : ℝ≥0∞ => ⨆ (x : X'.carrier) (z : M),
            cycleWeight g hgM (Φ₁' x).1 {y : M | riemDist g z y < r}) =
            (fun r : ℝ≥0∞ => ⨆ (x : X₀.carrier) (z : M),
            cycleWeight g hgM (Φ₁ x).1 {y : M | riemDist g z y < r}) := by
          funext r
          refine le_antisymm
            (iSup_le fun x => le_iSup (fun y : X₀.carrier => ⨆ z : M,
              cycleWeight g hgM (Φ₁ y).1 {y' : M | riemDist g z y' < r}) (toX₀ x))
            (iSup_le fun y => le_iSup (fun x : X'.carrier => ⨆ z : M,
              cycleWeight g hgM (Φ₁' x).1 {y' : M | riemDist g z y' < r}) ⟨y.1, hcar_eq.symm ▸ y.2⟩)
        unfold NoMassConcentration
        rw [hEq]
        exact hΦ₁_sw.2.2
    -- Split `X'` into `Y` (cells that are faces of a cell meeting `pittsDist ≤ δ / 2`) and `Z`.
    let Y : CubicalComplex N (k * L₀) :=
      { pos := X'.pos
        cells := X'.cells.filter fun α =>
          ∃ β ∈ X'.cells, IsCubeFace α β ∧
            ∃ x : X'.carrier, x.1 ∈ cubeCell β ∧ pittsDist ((Φ₁' x).1.varifold g hgM) V ≤ δ / 2
        face_closed := fun {α γ} hα hface => by
          rw [Finset.mem_filter] at hα ⊢
          obtain ⟨β, hβ, hαβ, hx⟩ := hα.2
          exact ⟨X'.face_closed hα.1 hface, β, hβ, isCubeFace_trans hface hαβ, hx⟩ }
    let Z : CubicalComplex N (k * L₀) :=
      { pos := X'.pos
        cells := X'.cells.filter fun α =>
          ∀ x : X'.carrier, x.1 ∈ cubeCell α → δ / 2 < pittsDist ((Φ₁' x).1.varifold g hgM) V
        face_closed := fun {α γ} hα hface => by
          rw [Finset.mem_filter] at hα ⊢
          exact ⟨X'.face_closed hα.1 hface, fun x hx =>
            hα.2 x (CubicalComplex.cubeCell_subset_of_isCubeFace X'.pos hface hx)⟩ }
    have hYZ : X'.cells = Y.cells ∪ Z.cells := by
      ext α
      simp only [Y, Z, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hα
        by_cases hall : ∀ x : X'.carrier, x.1 ∈ cubeCell α → δ / 2 < pittsDist ((Φ₁' x).1.varifold g hgM) V
        · exact Or.inr ⟨hα, hall⟩
        · push Not at hall
          exact Or.inl ⟨hα, α, hα, isCubeFace_refl α, hall⟩
      · rintro (⟨hα, _⟩ | ⟨hα, _⟩) <;> exact hα
    -- On `Y.carrier`, `pittsDist ((Φ₁' x).1.varifold g hgM) V ≤ δ`.
    have hY_sub : Y.carrier ⊆ X'.carrier := fun _ hx =>
      let ⟨α, hα, hxα⟩ := mem_iUnion₂.1 hx
      mem_iUnion₂.2 ⟨α, hYZ ▸ Finset.mem_union_left _ hα, hxα⟩
    have hZ_sub : Z.carrier ⊆ X'.carrier := fun _ hx =>
      let ⟨α, hα, hxα⟩ := mem_iUnion₂.1 hx
      mem_iUnion₂.2 ⟨α, hYZ ▸ Finset.mem_union_right _ hα, hxα⟩
    let iY : C(Y.carrier, X'.carrier) := ⟨fun x => ⟨x.1, hY_sub x.2⟩, continuous_subtype_val.subtype_mk _⟩
    let iZ : C(Z.carrier, X'.carrier) := ⟨fun x => ⟨x.1, hZ_sub x.2⟩, continuous_subtype_val.subtype_mk _⟩
    have hY_near : ∀ y : Y.carrier, pittsDist ((Φ₁' (iY y)).1.varifold g hgM) V ≤ δ := by
      intro y
      obtain ⟨α, hα, hyα⟩ := mem_iUnion₂.1 y.2
      obtain ⟨β, hβ, hαβ, x, hxβ, hx_le⟩ := (Finset.mem_filter.1 hα).2
      have hyβ : y.1 ∈ cubeCell β :=
        CubicalComplex.cubeCell_subset_of_isCubeFace X'.pos hαβ hyα
      have hosc_yx : pittsDist ((Φ₁' (iY y)).1.varifold g hgM) ((Φ₁' x).1.varifold g hgM) ≤ δ / 2 := by
        dsimp only [Φ₁', ContinuousMap.comp_apply]
        rw [hΦ₁_eq (toX₀ (iY y)), hΦ₁_eq (toX₀ x)]
        exact (Mod2Cycle.pittsDist_varifold_le_mass_sub g hgM _ _).trans
          (hosc β hβ (toX₀ (iY y)) (toX₀ x) hyβ hxβ)
      have htri : pittsDist ((Φ₁' (iY y)).1.varifold g hgM) V ≤
          pittsDist ((Φ₁' (iY y)).1.varifold g hgM) ((Φ₁' x).1.varifold g hgM) +
          pittsDist ((Φ₁' x).1.varifold g hgM) V :=
        pittsDist_triangle (RectChain.varifold_univ_ne_top g hgM (Φ₁' (iY y)).1.1)
          (RectChain.varifold_univ_ne_top g hgM (Φ₁' x).1.1) hV_fin
      linarith
    have hY_cob : IsCoboundary (cochainPullback iY (cochainPullback Φ₁' lam.1)) := by
      have hEq : cochainPullback iY (cochainPullback Φ₁' lam.1) = cochainPullback (Φ₁'.comp iY) lam.1 := rfl
      rw [hEq]
      exact hStep1_cob (k * L₀) Y (Φ₁'.comp iY) hY_near
    -- Hence `Φ₁'.comp iZ` has nonzero `p`-th cup power on `Z`!
    have hZ_cup : HasNonzeroCupPow (cochainPullback (Φ₁'.comp iZ) lam.1) p := by
      intro hZ_cob
      apply hΦ₁'_sw.1
      have hZ_cob' : IsCoboundary (cochainPullback iZ (cochainCupPow (cochainPullback Φ₁' lam.1) p)) := by
        rw [cochainPullback_cupPow]
        exact hZ_cob
      exact isCoboundary_cupPow_succ_of_cubical_union X' Y Z hYZ (by omega) hp
        (cochainPullback Φ₁' lam.1) (isCoboundary_cochainPullback_cocycle Φ₁' lam.2)
        hY_sub hZ_sub hY_cob hZ_cob'
    have hZ_mc : IsMassContinuous g hgM (fun z : Z.carrier => ((Φ₁'.comp iZ) z).1) := by
      intro z₀
      have h1' := (hΨ₁_mc (toX₀ (iZ z₀))).comp ((toX₀.comp iZ).continuous.continuousAt)
      exact h1'.congr fun z => by
        dsimp only [Function.comp_apply, Φ₁', ContinuousMap.comp_apply]
        rw [hΦ₁_eq (toX₀ (iZ z)), hΦ₁_eq (toX₀ (iZ z₀))]
    have hZ_sw : IsMSweepout m p lam g hgM Z (Φ₁'.comp iZ) := by
      obtain ⟨hbdd, hnc⟩ := hZ_mc.bounded_and_noMassConcentration h1
      exact ⟨hZ_cup, hbdd, hnc⟩
    refine ⟨k * L₀, Z, fun z => (Φ₀ (toX₀ (iZ z))).1, Φ₁'.comp iZ, hZ_sw, hZ_mc,
      fun z => hmass₀_real (toX₀ (iZ z)),
      fun z => hΦ₁_mass (toX₀ (iZ z)),
      fun z => hΦ₁_pitts (toX₀ (iZ z)),
      fun z => ?_⟩
    obtain ⟨α, hα, hzα⟩ := mem_iUnion₂.1 z.2
    exact (Finset.mem_filter.1 hα).2 (iZ z) hzα
  choose L_seq Z_seq Φorig_seq Φ'_seq hsw_seq hmc_seq horig_mass h'_mass h'_pitts h'_far using hStep2
  -- Step 3a: uniform margin `κ' > 0` and threshold `J₀` so high-mass points on `Z_j` lie within `r` of `K`.
  have hStep3a : ∃ (κ' : ℝ) (J₀ : ℕ), 0 < κ' ∧ ∀ j ≥ J₀, ∀ x : (Z_seq j).carrier,
      wR - κ' ≤ ((Φ'_seq j x).1.mass g hgM).toReal →
      ∃ W ∈ K, pittsDist ((Φ'_seq j x).1.varifold g hgM) W ≤ r := by
    by_contra hno
    push Not at hno
    have hbad : ∀ s : ℕ, ∃ j ≥ s, ∃ x : (Z_seq j).carrier,
        wR - 1 / ((s : ℝ) + 1) ≤ ((Φ'_seq j x).1.mass g hgM).toReal ∧
        ∀ W ∈ K, r < pittsDist ((Φ'_seq j x).1.varifold g hgM) W :=
      fun s => hno (1 / ((s : ℝ) + 1)) s (by positivity)
    choose j_seq hj_ge x_seq hx_mass hx_far using hbad
    have hj_inf : Tendsto j_seq atTop atTop :=
      tendsto_atTop_mono hj_ge tendsto_id
    -- Extract convergent subsequences of both `|Φ'_{j_s}(x_s)|` and `|Φorig_{j_s}(x_s)|`.
    have hfin1 : ∀ s, ((Φ'_seq (j_seq s) (x_seq s)).1.varifold g hgM) univ ≠ ⊤ :=
      fun s => RectChain.varifold_univ_ne_top g hgM _
    have hle1 : ∀ s, ((Φ'_seq (j_seq s) (x_seq s)).1.varifold g hgM).real univ ≤ wR + 2 := fun s => by
      have h1' := h'_mass (j_seq s) (x_seq s)
      have hr : ((Φ'_seq (j_seq s) (x_seq s)).1.varifold g hgM).real univ =
          ((Φ'_seq (j_seq s) (x_seq s)).1.mass g hgM).toReal := rfl
      have h2' : 2 / ((j_seq s : ℝ) + 1) ≤ 2 :=
        div_le_self (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) (j_seq s)])
      linarith
    obtain ⟨φ₁, V', hφ₁, hV'_fin, _, hV'_lim⟩ := varifold_seqCompact_of_mass_le hfin1 hle1
    have hfin2 : ∀ s, ((Φorig_seq (j_seq (φ₁ s)) (x_seq (φ₁ s))).varifold g hgM) univ ≠ ⊤ :=
      fun s => RectChain.varifold_univ_ne_top g hgM _
    have hle2 : ∀ s, ((Φorig_seq (j_seq (φ₁ s)) (x_seq (φ₁ s))).varifold g hgM).real univ ≤ wR + 1 := fun s => by
      have h1' := horig_mass (j_seq (φ₁ s)) (x_seq (φ₁ s))
      have hr : ((Φorig_seq (j_seq (φ₁ s)) (x_seq (φ₁ s))).varifold g hgM).real univ =
          ((Φorig_seq (j_seq (φ₁ s)) (x_seq (φ₁ s))).mass g hgM).toReal := rfl
      have h2' : 1 / ((j_seq (φ₁ s) : ℝ) + 1) ≤ 1 :=
        div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) (j_seq (φ₁ s))]) (by positivity)
      linarith
    obtain ⟨φ₂, V'', hφ₂, hV''_fin, _, hV''_lim⟩ := varifold_seqCompact_of_mass_le hfin2 hle2
    let φ : ℕ → ℕ := φ₁ ∘ φ₂
    have hφ : StrictMono φ := hφ₁.comp hφ₂
    have hV'_lim' : VarifoldTendsto (fun s => (Φ'_seq (j_seq (φ s)) (x_seq (φ s))).1.varifold g hgM) V' :=
      fun f => (hV'_lim f).comp hφ₂.tendsto_atTop
    have hV'_pitts : Tendsto (fun s => pittsDist ((Φ'_seq (j_seq (φ s)) (x_seq (φ s))).1.varifold g hgM) V')
        atTop (𝓝 0) :=
      tendsto_pittsDist_of_varifoldTendsto (fun s => hfin1 (φ s)) hV'_fin hV'_lim'
    have hV''_pitts : Tendsto (fun s => pittsDist ((Φorig_seq (j_seq (φ s)) (x_seq (φ s))).varifold g hgM) V'')
        atTop (𝓝 0) :=
      tendsto_pittsDist_of_varifoldTendsto (fun s => hfin2 (φ₂ s)) hV''_fin hV''_lim
    have hV'_m : IsMVarifold m V' :=
      isMVarifold_of_varifoldTendsto hV'_lim' hV'_fin (fun s => mod2Cycle_isMVarifold g hgM _)
    have hV''_m : IsMVarifold m V'' :=
      isMVarifold_of_varifoldTendsto hV''_lim hV''_fin (fun s => mod2Cycle_isMVarifold g hgM _)
    have hV'_mass : V'.real univ = wR := by
      have hge : wR ≤ V'.real univ := by
        have hlo : Tendsto (fun s => wR - 1 / ((φ s : ℝ) + 1)) atTop (𝓝 wR) := by
          simpa using tendsto_const_nhds.sub
            ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop)
        exact le_of_tendsto_of_tendsto hlo hV'_lim'.tendsto_mass (Eventually.of_forall fun s => hx_mass (φ s))
      have hle' : V'.real univ ≤ wR := by
        have hhi : Tendsto (fun s => wR + 2 / ((j_seq (φ s) : ℝ) + 1)) atTop (𝓝 wR) := by
          have h0 : Tendsto (fun s => 2 / ((j_seq (φ s) : ℝ) + 1)) atTop (𝓝 0) := by
            simpa [div_eq_mul_inv, mul_zero] using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
              (hj_inf.comp hφ.tendsto_atTop)).const_mul 2
          simpa using tendsto_const_nhds.add h0
        exact le_of_tendsto_of_tendsto hV'_lim'.tendsto_mass hhi (Eventually.of_forall fun s => h'_mass (j_seq (φ s)) (x_seq (φ s)))
      exact le_antisymm hle' hge
    have hV''_mass : V''.real univ ≤ wR := by
      have hhi : Tendsto (fun s => wR + 1 / ((j_seq (φ s) : ℝ) + 1)) atTop (𝓝 wR) := by
        simpa using tendsto_const_nhds.add
          ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (hj_inf.comp hφ.tendsto_atTop))
      exact le_of_tendsto_of_tendsto hV''_lim.tendsto_mass hhi
        (Eventually.of_forall fun s => horig_mass (j_seq (φ s)) (x_seq (φ s)))
    have hV'_dist : δ / 2 ≤ pittsDist V' V := by
      by_contra hlt
      push Not at hlt
      obtain ⟨s, hs⟩ := (hV'_pitts.eventually (Iio_mem_nhds (by linarith : 0 < δ / 2 - pittsDist V' V))).exists
      have htri := pittsDist_triangle (hfin1 (φ s)) hV'_fin hV_fin
      linarith [h'_far (j_seq (φ s)) (x_seq (φ s))]
    -- Show `pittsDist (h V'') V' = 0` via continuity of `h`.
    have hhV''_m : IsMVarifold m (h V'') := (hh_le V'' hV''_m (by linarith)).1
    have hpitts_h : pittsDist (h V'') V' = 0 := by
      refine le_antisymm ?_ (pittsDist_nonneg hhV''_m.1 hV'_fin)
      by_contra hpos
      push Not at hpos
      obtain ⟨δh, hδh, hcont⟩ := hh_cont V'' hV''_m (by linarith) (pittsDist (h V'') V' / 3) (by positivity)
      have hev1 := hV''_pitts.eventually (Iio_mem_nhds hδh)
      have hev2 := hV'_pitts.eventually (Iio_mem_nhds (show 0 < pittsDist (h V'') V' / 3 by positivity))
      have hev3 := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
        (hj_inf.comp hφ.tendsto_atTop)).eventually
        (Iio_mem_nhds (show 0 < pittsDist (h V'') V' / 3 by positivity))
      obtain ⟨s, hs1, hs2, hs3⟩ := (hev1.and (hev2.and hev3)).exists
      have hle_φ : ((Φorig_seq (j_seq (φ s)) (x_seq (φ s))).varifold g hgM).real univ ≤ wR + 1 :=
        hle2 (φ₂ s)
      have hmid := hcont ((Φorig_seq (j_seq (φ s)) (x_seq (φ s))).varifold g hgM)
        (mod2Cycle_isMVarifold g hgM _) (by linarith) (show pittsDist _ V'' < δh from hs1)
      have hfin_h : (h ((Φorig_seq (j_seq (φ s)) (x_seq (φ s))).varifold g hgM)) univ ≠ ⊤ :=
        (hh_le _ (mod2Cycle_isMVarifold g hgM _) (by linarith)).1.1
      have ht1 : pittsDist (h V'') V' ≤
          pittsDist (h V'') (h ((Φorig_seq (j_seq (φ s)) (x_seq (φ s))).varifold g hgM)) +
          pittsDist (h ((Φorig_seq (j_seq (φ s)) (x_seq (φ s))).varifold g hgM)) V' :=
        pittsDist_triangle hhV''_m.1 hfin_h hV'_fin
      have ht2 : pittsDist (h ((Φorig_seq (j_seq (φ s)) (x_seq (φ s))).varifold g hgM)) V' ≤
          pittsDist (h ((Φorig_seq (j_seq (φ s)) (x_seq (φ s))).varifold g hgM))
            ((Φ'_seq (j_seq (φ s)) (x_seq (φ s))).1.varifold g hgM) +
          pittsDist ((Φ'_seq (j_seq (φ s)) (x_seq (φ s))).1.varifold g hgM) V' :=
        pittsDist_triangle hfin_h (hfin1 (φ s)) hV'_fin
      rw [pittsDist_symm (h V'') (h ((Φorig_seq (j_seq (φ s)) (x_seq (φ s))).varifold g hgM))] at ht1
      rw [pittsDist_symm (h ((Φorig_seq (j_seq (φ s)) (x_seq (φ s))).varifold g hgM))
        ((Φ'_seq (j_seq (φ s)) (x_seq (φ s))).1.varifold g hgM)] at ht2
      have hs2' : pittsDist ((Φ'_seq (j_seq (φ s)) (x_seq (φ s))).1.varifold g hgM) V' <
          pittsDist (h V'') V' / 3 := hs2
      have hs3' : 1 / ((j_seq (φ s) : ℝ) + 1) < pittsDist (h V'') V' / 3 := hs3
      have hp_s : pittsDist ((Φ'_seq (j_seq (φ s)) (x_seq (φ s))).1.varifold g hgM)
          (h ((Φorig_seq (j_seq (φ s)) (x_seq (φ s))).varifold g hgM)) ≤
          1 / ((j_seq (φ s) : ℝ) + 1) := h'_pitts (j_seq (φ s)) (x_seq (φ s))
      linarith
    have hhV''_mass : (h V'').real univ = wR := by
      have habs := abs_mass_sub_le_pittsDist hhV''_m.1 hV'_fin
      rw [hpitts_h, abs_le] at habs
      linarith [hV'_mass]
    have hV''_stat : IsStationary g V'' := by
      by_contra hns
      have hlt := (hh_stat V'' hV''_m (by linarith)).2 hns
      linarith
    have hhV''_eq : h V'' = V'' := (hh_stat V'' hV''_m (by linarith)).1 hV''_stat
    have hpitts_eq0 : pittsDist V'' V' = 0 := by rwa [← hhV''_eq]
    have hV''_in_K : V'' ∈ K := by
      refine ⟨hV''_m, hV''_stat, by linarith [show (h V'').real univ = V''.real univ by rw [hhV''_eq]], ?_⟩
      have ht := pittsDist_triangle hV'_fin hV''_fin hV_fin
      rw [pittsDist_symm V' V'', hpitts_eq0, zero_add] at ht
      linarith
    obtain ⟨s, hs⟩ := (hV'_pitts.eventually (Iio_mem_nhds hr_pos)).exists
    have hs' : pittsDist ((Φ'_seq (j_seq (φ s)) (x_seq (φ s))).1.varifold g hgM) V' < r := hs
    have ht := pittsDist_triangle (hfin1 (φ s)) hV'_fin hV''_fin
    rw [pittsDist_symm V' V'', hpitts_eq0, add_zero] at ht
    linarith [hx_far (φ s) V'' hV''_in_K]
  obtain ⟨κ', J₀, hκ'_pos, hStep3a⟩ := hStep3a
  -- Step 3b: Choose `j ≥ J₀` with `2 / (j + 1) < κ` and deform `Φ'_seq j` by `Prop 4.2` with `ϱ = κ'/2`.
  obtain ⟨J₁, hJ₁⟩ := exists_nat_one_div_lt (show 0 < κ / 2 by positivity)
  let j : ℕ := max J₀ J₁
  have hj0 : J₀ ≤ j := le_max_left _ _
  have hj1 : J₁ ≤ j := le_max_right _ _
  have h2j_lt : 2 / ((j : ℝ) + 1) < κ := by
    have h1' : 1 / ((j : ℝ) + 1) ≤ 1 / ((J₁ : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hj1 1)
    have h2j : 2 / ((j : ℝ) + 1) = 2 * (1 / ((j : ℝ) + 1)) := by ring
    linarith
  obtain ⟨Ψ, hΨ_mc, hΨ_hom, hΨ_up, hΨ_drop⟩ :=
    hDef (κ' / 2) (half_pos hκ'_pos) (L_seq j) (Z_seq j) (fun x => (Φ'_seq j x).1) (hmc_seq j)
  obtain ⟨Ψ', hΨ'_eq, hΨ'_sw⟩ :=
    isMSweepout_of_flatHomotopic_massContinuous h1 hmn (hsw_seq j) hΨ_mc hΨ_hom
  set M_cap : ℝ := max (wR - κ' / 2) (wR + 2 / ((j : ℝ) + 1) - κ)
  have hM_lt : M_cap < wR := max_lt (by linarith) (by linarith)
  have hΨ'_bound : ∀ x : (Z_seq j).carrier, (Ψ' x).1.mass g hgM ≤ ENNReal.ofReal M_cap := by
    intro x
    rw [hΨ'_eq x]
    have hreal : ((Ψ x).mass g hgM).toReal ≤ M_cap := by
      by_cases hhi : wR - κ' ≤ ((Φ'_seq j x).1.mass g hgM).toReal
      · exact (hΨ_drop x (hStep3a j hj0 x hhi)).trans
          ((by linarith [h'_mass j x] : _ ≤ wR + 2 / ((j : ℝ) + 1) - κ).trans (le_max_right _ _))
      · exact (hΨ_up x).trans ((by linarith : _ ≤ wR - κ' / 2).trans (le_max_left _ _))
    have hfin_Ψ : (Ψ x).mass g hgM ≠ ⊤ := RectChain.mass_ne_top g hgM _
    exact (ENNReal.ofReal_toReal hfin_Ψ).symm ▸ ENNReal.ofReal_le_ofReal hreal
  have hwidth_le : w ≤ ENNReal.ofReal M_cap := by
    calc w = mWidth m lam g hgM p := rfl
      _ ≤ ⨆ x : (Z_seq j).carrier, (Ψ' x).1.mass g hgM := by
        unfold mWidth
        exact iInf_le_of_le N (iInf_le_of_le (L_seq j) (iInf_le_of_le (Z_seq j)
          (iInf_le_of_le Ψ' (iInf_le_of_le hΨ'_sw le_rfl))))
      _ ≤ ENNReal.ofReal M_cap := iSup_le hΨ'_bound
  have hw_le : wR ≤ M_cap := by
    have h1' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hwidth_le
    by_cases hM0 : 0 ≤ M_cap
    · rwa [ENNReal.toReal_ofReal hM0] at h1'
    · rw [ENNReal.ofReal_of_nonpos (le_of_not_ge hM0), ENNReal.toReal_zero] at h1'
      linarith
  linarith

/-! ### Theorem 1.4 and the abstract widths claim in full dimensional range -/

/-- **Theorem 1.4 (full dimensional range):** for `m = 1` (`n ≥ 2`) or `m = n - 1` (`3 ≤ n ≤ 7`),
and any width generator `lam`, there is a residual set `U' ⊆ U` with shy complement in `Met(M)`
such that for every `g ∈ U'` there are integers `P i → ∞` along which the unique realizers
`V_{P i}(g) ∈ S_m(g)` of `ω_{P i}^m(g)` are equidistributed on average. -/
theorem theoremEquidistributionGeneral
    (hL : LaplaceSolvability) (hE_sch : SchauderEstimate) (hN : StationaryNetworks)
    (hVC : VarifoldConstancy)
    {n m : ℕ} {M : ClosedManifold n}
    {lam : Cocycle (ZeroCycleComp m M) (n - m)}
    (hC : Lemma_2_1_C_Stmt (m := m) M) (hEnv : Theorem_1_6_Stmt M lam)
    (hW : WeylLawGeneral n m M lam) :
    TheoremEquidistributionGeneral n m M lam := by
  intro hdim hM hgen
  have h2 := hdim.two_le
  have h1 := hdim.one_le
  have hmn := hdim.le_pred
  obtain ⟨hU_res, hU_shy, _⟩ := theoremMain hL hE_sch hN n M h2 hM
  have : T2Space (SymTensor n M) := t2Space_symTensor
  have : SecondCountableTopology (SymTensor n M) := secondCountable_symTensor
  have : FirstCountableTopology (SymTensor n M) :=
    @TopologicalSpace.SecondCountableTopology.to_firstCountableTopology _ _ secondCountable_symTensor
  obtain ⟨κ, hκ⟩ := TopologicalSpace.exists_dense_seq (SymTensor n M)
  let G : Set (SymTensor n M) := equidistGoodSet m lam κ
  let U' : Set (SymTensor n M) := {g | g ∈ Met n M ∧ HasIndependentMasses g} ∩ G
  have hG_shy : IsShy (Met n M \ G) :=
    theorem_1_1_shy h2 h1 hmn hM hgen hC hEnv hW κ
  have hU'_shy : IsShy {g : SymTensor n M | g ∈ Met n M ∧ g ∉ U'} := by
    have hEq : {g : SymTensor n M | g ∈ Met n M ∧ g ∉ U'} =
        {g : SymTensor n M | g ∈ Met n M ∧ ¬ HasIndependentMasses g} ∪ (Met n M \ G) := by
      ext g; simp only [U', mem_ofPred_eq, mem_union, Set.mem_sdiff, mem_inter_iff]; tauto
    rw [hEq]
    exact isShy_union hU_shy hG_shy
  -- Show `{g : Met n M | g.1 ∈ U'}` is residual in `Met n M` by writing `U' = U ∩ ⋂ j r, Wjr`.
  let GoodJR : ℕ → ℕ → Set (Met n M) := fun j r =>
    {g | HasIndependentMasses g.1 ∧
      ∃ (L : ℕ) (p : Fin L → ℕ) (V : Fin L → Measure (Plane n M)) (θ : Fin L → ℝ),
        1 ≤ L ∧ (∀ a, j ≤ p a ∧ 1 ≤ p a ∧ V a ∈ widthRealizerSet m lam (p a) g.1 g.2) ∧
        (∀ a, 0 ≤ θ a) ∧ (∑ a, θ a = 1) ∧
        discrepancy m κ g.1 (∑ a, ENNReal.ofReal (θ a) • normalizeVarifold (V a)) <
          1 / ((r : ℝ) + 1)}
  let Wjr : ℕ → ℕ → Set (Met n M) := fun j r =>
    (closure ({g : Met n M | HasIndependentMasses g.1} \ GoodJR j r))ᶜ
  have hWjr_open : ∀ j r, IsOpen (Wjr j r) := fun j r => isClosed_closure.isOpen_compl
  have hGoodJR_sub_Wjr : ∀ j r, GoodJR j r ⊆ Wjr j r := by
    intro j r g₀ hg₀ hcl
    rw [mem_closure_iff_seq_limit] at hcl
    obtain ⟨s, hs_mem, hs_lim⟩ := hcl
    rcases hg₀ with ⟨hg₀_ind, L, p, V, θ, hL1, hpV, hθ0, hθ1, hdisc_lt⟩
    have hreal_ex : ∀ (k : ℕ) (a : Fin L),
        ∃ W : Measure (Plane n M), W ∈ widthRealizerSet m lam (p a) (s k).1 (s k).2 :=
      fun k a => theorem_1_6_constPath lam hEnv h2 h1 hmn hM hgen (p a) (hpV a).2.1 (s k).1 (s k).2
    choose Vk hVk using hreal_ex
    have hs_tend : Tendsto (fun k => (s k).1) atTop (𝓝 g₀.1) :=
      continuous_subtype_val.continuousAt.tendsto.comp hs_lim
    obtain ⟨φ, Wlim, hφ, hWlim⟩ := exists_subseq_widthRealizers h2 h1 hmn hM hgen hC
      (fun k => (s k).2) g₀.2 hs_tend p (fun a => (hpV a).2.1) Vk hVk
    -- By uniqueness at `g₀ ∈ U`, `Wlim a = V a` for all `a`.
    have hWlim_eq : ∀ a : Fin L, Wlim a = V a := fun a => by
      have hWaS : Wlim a ∈ stationaryClass g₀.1 m :=
        admissibleVarifolds_subset_stationaryClass hVC hdim hM g₀.2 (hWlim a).1.1
      have hVaS : V a ∈ stationaryClass g₀.1 m :=
        admissibleVarifolds_subset_stationaryClass hVC hdim hM g₀.2 (hpV a).2.2.1
      exact eq_of_mass_eq hg₀_ind ⟨m, h1, hmn, hWaS⟩ ⟨m, h1, hmn, hVaS⟩
        ((hWlim a).1.2.trans (hpV a).2.2.2.symm)
    set d₀ : ℝ := discrepancy m κ g₀.1 (∑ a, ENNReal.ofReal (θ a) • normalizeVarifold (V a))
    set gap : ℝ := 1 / ((r : ℝ) + 1) - d₀
    have hgap_pos : 0 < gap := sub_pos.2 hdisc_lt
    -- Pick `R` with `(1/2)^R < gap / 3`, then show the first `R` terms of `discrepancy` converge!
    obtain ⟨R, hR⟩ : ∃ R : ℕ, (1 / 2 : ℝ) ^ R < gap / 3 := by
      have hlim : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      exact (hlim.eventually (Iio_mem_nhds (by positivity))).exists
    -- For each `i : Fin R`, `traceDiscrepancy` of the convex sum converges!
    have htd_lim : ∀ i : Fin R,
        Tendsto (fun k =>
          traceDiscrepancy m (s (φ k)).1 (κ i)
            (∑ a, ENNReal.ofReal (θ a) • normalizeVarifold (Vk (φ k) a)))
          atTop
          (𝓝 (traceDiscrepancy m g₀.1 (κ i)
            (∑ a, ENNReal.ofReal (θ a) • normalizeVarifold (V a)))) := by
      intro i
      have hV_pos : ∀ a, 0 < V a univ ∧ V a univ ≠ ⊤ := fun a => by
        rw [(hpV a).2.2.2]
        exact ⟨lt_of_lt_of_le (hgen.2 g₀.1 g₀.2).1 (mWidth_one_le (lam := lam) g₀.1 g₀.2 (hpV a).2.1),
          (hgen.2 g₀.1 g₀.2).2 (p a) (hpV a).2.1⟩
      have hVk_pos : ∀ k a, 0 < Vk k a univ ∧ Vk k a univ ≠ ⊤ := fun k a => by
        rw [(hVk k a).2]
        exact ⟨lt_of_lt_of_le (hgen.2 (s k).1 (s k).2).1 (mWidth_one_le (lam := lam) (s k).1 (s k).2 (hpV a).2.1),
          (hgen.2 (s k).1 (s k).2).2 (p a) (hpV a).2.1⟩
      have hEq_k : ∀ k, traceDiscrepancy m (s (φ k)).1 (κ i)
          (∑ a, ENNReal.ofReal (θ a) • normalizeVarifold (Vk (φ k) a)) =
          ∑ a, θ a * traceDiscrepancy m (s (φ k)).1 (κ i) (normalizeVarifold (Vk (φ k) a)) :=
        fun k => traceDiscrepancy_convex_sum (s (φ k)).2 (κ i) (fun a => Vk (φ k) a) θ
          (fun a => (hVk_pos (φ k) a).1) (fun a => (hVk_pos (φ k) a).2) hθ0 hθ1
      have hEq_0 : traceDiscrepancy m g₀.1 (κ i)
          (∑ a, ENNReal.ofReal (θ a) • normalizeVarifold (V a)) =
          ∑ a, θ a * traceDiscrepancy m g₀.1 (κ i) (normalizeVarifold (V a)) :=
        traceDiscrepancy_convex_sum g₀.2 (κ i) V θ
          (fun a => (hV_pos a).1) (fun a => (hV_pos a).2) hθ0 hθ1
      simp_rw [hEq_k, hEq_0]
      refine tendsto_finsetSum _ fun a _ => Tendsto.const_mul (θ a) ?_
      have hsφ : Tendsto (fun k => (s (φ k)).1) atTop (𝓝 g₀.1) := hs_tend.comp hφ.tendsto_atTop
      have hlim_a : VarifoldTendsto (fun k => Vk (φ k) a) (V a) := hWlim_eq a ▸ (hWlim a).2
      have hmd := hlim_a.tendsto_massDerivative (fun k => (hVk_pos (φ k) a).2) (hV_pos a).2
        (fun k => (s (φ k)).2) g₀.2 hsφ (tendsto_const_nhds (x := κ i))
      have hmass := hlim_a.tendsto_mass
      have hVreal_pos : (V a).real univ ≠ 0 :=
        (ENNReal.toReal_pos (hV_pos a).1.ne' (hV_pos a).2).ne'
      have hterm1 : Tendsto (fun k =>
          (∫ P, planeTrace (s (φ k)).1 (κ i) P ∂(Vk (φ k) a)) / (Vk (φ k) a).real univ)
          atTop (𝓝 ((∫ P, planeTrace g₀.1 (κ i) P ∂(V a)) / (V a).real univ)) := by
        have h2md : ∀ (g' : SymTensor n M) (W : Measure (Plane n M)),
            ∫ P, planeTrace g' (κ i) P ∂W = 2 * massDerivative g' (κ i) W := fun g' W => by
          unfold massDerivative; rw [integral_div]; ring
        simp_rw [h2md]
        exact (hmd.const_mul 2).div hmass hVreal_pos
      obtain ⟨hvol, htr⟩ := tendsto_integral_trace (fun k => (s (φ k)).2) g₀.2 hsφ
        (tendsto_const_nhds (x := κ i))
      have hterm2 : Tendsto (fun k =>
          (m : ℝ) / (n : ℝ) * ((1 / totalVolume (s (φ k)).1) *
            ∫ x, planeTrace (s (φ k)).1 (κ i) ⟨x, ⊤⟩ ∂(areaMeasure (s (φ k)).1 M id)))
          atTop (𝓝 ((m : ℝ) / (n : ℝ) * ((1 / totalVolume g₀.1) *
            ∫ x, planeTrace g₀.1 (κ i) ⟨x, ⊤⟩ ∂(areaMeasure g₀.1 M id)))) :=
        ((tendsto_const_nhds.div hvol (totalVolume_pos g₀.2).ne').mul htr).const_mul _
      have hnorm_k : ∀ k, traceDiscrepancy m (s (φ k)).1 (κ i) (normalizeVarifold (Vk (φ k) a)) =
          (∫ P, planeTrace (s (φ k)).1 (κ i) P ∂(Vk (φ k) a)) / (Vk (φ k) a).real univ -
          (m : ℝ) / (n : ℝ) * ((1 / totalVolume (s (φ k)).1) *
            ∫ x, planeTrace (s (φ k)).1 (κ i) ⟨x, ⊤⟩ ∂(areaMeasure (s (φ k)).1 M id)) :=
        fun k => traceDiscrepancy_normalize_eq (hVk_pos (φ k) a).1 (hVk_pos (φ k) a).2
      have hnorm_0 : traceDiscrepancy m g₀.1 (κ i) (normalizeVarifold (V a)) =
          (∫ P, planeTrace g₀.1 (κ i) P ∂(V a)) / (V a).real univ -
          (m : ℝ) / (n : ℝ) * ((1 / totalVolume g₀.1) *
            ∫ x, planeTrace g₀.1 (κ i) ⟨x, ⊤⟩ ∂(areaMeasure g₀.1 M id)) :=
        traceDiscrepancy_normalize_eq (hV_pos a).1 (hV_pos a).2
      simp_rw [hnorm_k, hnorm_0]
      exact hterm1.sub hterm2
    -- Head of `discrepancy` (first `R` terms) converges to head of `d₀`, and tail is `≤ (1/2)^R < gap / 3`.
    have hhead_lim : Tendsto (fun k =>
        ∑ i ∈ Finset.range R, (1 / 2 : ℝ) ^ (i + 1) *
          min 1 |traceDiscrepancy m (s (φ k)).1 (κ i)
            (∑ a, ENNReal.ofReal (θ a) • normalizeVarifold (Vk (φ k) a))|)
        atTop
        (𝓝 (∑ i ∈ Finset.range R, (1 / 2 : ℝ) ^ (i + 1) *
          min 1 |traceDiscrepancy m g₀.1 (κ i)
            (∑ a, ENNReal.ofReal (θ a) • normalizeVarifold (V a))|)) := by
      refine tendsto_finsetSum _ fun i hi => ?_
      have hiR : i < R := Finset.mem_range.1 hi
      exact ((tendsto_const_nhds.min (htd_lim ⟨i, hiR⟩).abs)).const_mul _
    obtain ⟨k, hk⟩ := (hhead_lim.eventually (Iio_mem_nhds
      (show _ < (∑ i ∈ Finset.range R, (1 / 2 : ℝ) ^ (i + 1) *
        min 1 |traceDiscrepancy m g₀.1 (κ i)
          (∑ a, ENNReal.ofReal (θ a) • normalizeVarifold (V a))|) + gap / 3 by linarith))).exists
    have hhead0_le : (∑ i ∈ Finset.range R, (1 / 2 : ℝ) ^ (i + 1) *
        min 1 |traceDiscrepancy m g₀.1 (κ i)
          (∑ a, ENNReal.ofReal (θ a) • normalizeVarifold (V a))|) ≤ d₀ :=
      (summable_discrepancy (m := m) κ g₀.1 _).sum_le_tsum (Finset.range R) fun i _ =>
        mul_nonneg (by positivity) (le_min zero_le_one (abs_nonneg _))
    have htail_k : ∑' i : ℕ, (1 / 2 : ℝ) ^ (i + R + 1) *
        min 1 |traceDiscrepancy m (s (φ k)).1 (κ (i + R))
          (∑ a, ENNReal.ofReal (θ a) • normalizeVarifold (Vk (φ k) a))| ≤ (1 / 2 : ℝ) ^ R := by
      have hgeo : Summable fun i : ℕ => (1 / 2 : ℝ) ^ (i + R + 1) :=
        (summable_geometric_two.mul_left ((1 / 2 : ℝ) ^ (R + 1))).congr fun i => by
          rw [← pow_add]; ring_nf
      calc _ ≤ ∑' i : ℕ, (1 / 2 : ℝ) ^ (i + R + 1) :=
            Summable.tsum_le_tsum (fun i => mul_le_of_le_one_right (by positivity) (min_le_left _ _))
              ((summable_discrepancy (m := m) κ (s (φ k)).1 _).comp_injective (add_left_injective R)) hgeo
        _ = (1 / 2 : ℝ) ^ R * (1 / 2 : ℝ) * ∑' i : ℕ, (1 / 2 : ℝ) ^ i := by
            rw [← tsum_mul_left]; refine tsum_congr fun i => by rw [pow_add, pow_add, pow_one]; ring
        _ = (1 / 2 : ℝ) ^ R := by rw [tsum_geometric_two]; ring
    have hdisc_k : discrepancy m κ (s (φ k)).1
        (∑ a, ENNReal.ofReal (θ a) • normalizeVarifold (Vk (φ k) a)) < 1 / ((r : ℝ) + 1) := by
      have hsplit := (summable_discrepancy (m := m) κ (s (φ k)).1
        (∑ a, ENNReal.ofReal (θ a) • normalizeVarifold (Vk (φ k) a))).sum_add_tsum_nat_add R
      change ∑' i, _ < _
      rw [← hsplit]
      linarith
    exact (hs_mem (φ k)).2 ⟨(hs_mem (φ k)).1, L, p, fun a => Vk (φ k) a, θ, hL1,
      fun a => ⟨(hpV a).1, (hpV a).2.1, hVk (φ k) a⟩, hθ0, hθ1, hdisc_k⟩
  have hU'_dense : Dense {g : Met n M | g.1 ∈ U'} := by
    rw [dense_iff_inter_open]
    intro O hO hOne
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [isOpen_induced_iff] at hO
    obtain ⟨O', hO'_open, hO'_eq⟩ := hO
    let O'' : Set (SymTensor n M) := O' ∩ Met n M
    have hO''_open : IsOpen O'' := hO'_open.inter isOpen_Met
    obtain ⟨g, hgO⟩ := hOne
    have hgO'' : g.1 ∈ O'' := ⟨by rw [← hO'_eq] at hgO; exact hgO, g.2⟩
    have hO''_sub : O'' ⊆ {x : SymTensor n M | x ∈ Met n M ∧ x ∉ U'} := by
      rintro x ⟨hxO', hxM⟩
      refine ⟨hxM, fun hxU' => ?_⟩
      have hmem : (⟨x, hxM⟩ : Met n M) ∈ O ∩ {y : Met n M | y.1 ∈ U'} :=
        ⟨by rw [← hO'_eq]; exact hxO', hxU'⟩
      rw [hemp] at hmem
      exact hmem
    exact isShy_not_open_nonempty hU'_shy hO''_open ⟨g.1, hgO''⟩ hO''_sub
  have hWjr_dense : ∀ j r, Dense (Wjr j r) := fun j r =>
    hU'_dense.mono fun g hg => hGoodJR_sub_Wjr j r (by
      rcases hg with ⟨⟨_, hind⟩, ⟨_, hgood⟩⟩
      exact ⟨hind, hgood j (1 / ((r : ℝ) + 1)) (by positivity)⟩)
  have hU'_res : {g : Met n M | g.1 ∈ U'} ∈ residual (Met n M) := by
    have hinter : ({g : Met n M | HasIndependentMasses g.1} ∩
        ⋂ (j : ℕ) (r : ℕ), Wjr j r) ∈ residual (Met n M) :=
      Filter.inter_mem hU_res
        (countable_iInter_mem.2 fun j => countable_iInter_mem.2 fun r =>
          residual_of_dense_open (hWjr_open j r) (hWjr_dense j r))
    refine mem_of_superset hinter fun g hg => ?_
    refine ⟨⟨g.2, hg.1⟩, g.2, fun j η hη => ?_⟩
    obtain ⟨r, hr⟩ := exists_nat_one_div_lt hη
    have hgW : g ∈ Wjr j r := mem_iInter.1 (mem_iInter.1 hg.2 j) r
    have hgGood : g ∈ GoodJR j r := by
      by_contra hnot
      exact hgW (subset_closure ⟨hg.1, hnot⟩)
    rcases hgGood with ⟨_, L, p, V, θ, hL1, hpV, hθ0, hθ1, hdisc⟩
    exact ⟨L, p, V, θ, hL1, hpV, hθ0, hθ1, hdisc.trans hr⟩
  refine ⟨U', fun g hg => hg.1, hU'_res, hU'_shy, fun g hg => ?_⟩
  obtain ⟨P, W, hPW, hP_inf, havg⟩ := equidist_of_mem_goodSet h2 h1 hmn hgen hκ hg.2
  refine ⟨P, fun i => (hPW i).1, hP_inf, hg.1.1, ?_, ?_⟩
  · intro i
    exact ⟨W i, admissibleVarifolds_subset_stationaryClass hVC hdim hM hg.1.1 (hPW i).2.1,
      (hPW i).2.2⟩
  · intro V hV k
    have hVW : ∀ i, V i = W i := fun i => by
      have hWiS : W i ∈ stationaryClass g m :=
        admissibleVarifolds_subset_stationaryClass hVC hdim hM hg.1.1 (hPW i).2.1
      exact eq_of_mass_eq hg.1.2 ⟨m, h1, hmn, (hV i).1⟩ ⟨m, h1, hmn, hWiS⟩
        ((hV i).2.trans (hPW i).2.2.symm)
    have hmass : ∀ i, (mWidth m lam g hg.1.1 (P i)).toReal = (W i).real univ := fun i => by
      rw [measureReal_def, (hPW i).2.2]
    simpa only [hVW, hmass] using havg k

/-- **The abstract widths claim (full dimensional range):** for `m = 1` (`n ≥ 2`) or `m = n - 1`
(`3 ≤ n ≤ 7`) and any width generator `lam`, for a residual set of metrics with shy complement,
the widths are pairwise different, each is uniquely realized in `S_m(g)` and differentiable along
smooth paths, and a sequence of these unique minimal objects becomes equidistributed on average. -/
theorem abstractWidthsClaim
    (hL : LaplaceSolvability) (hE_sch : SchauderEstimate) (hN : StationaryNetworks)
    (hVC : VarifoldConstancy) (hMC : Mod2CycleConstancy)
    {n m : ℕ} {M : ClosedManifold n}
    {lam : Cocycle (ZeroCycleComp m M) (n - m)}
    (hDom : SweepoutDomainRestriction n m M lam)
    (hDisc : DiscreteInterpolation n m M) (hAlm : AlmgrenExtension n m M)
    (hHom : FlatHomotopyThreshold n m M) (hPitts : PittsVarifoldConvergence n m M)
    (hTight : PittsTightening n m M) (hFed : FedererCycleCompactness n m M)
    (hC : Lemma_2_1_C_Stmt (m := m) M) (hE : Lemma_2_1_E_Stmt (m := m) M)
    (hW : WeylLawGeneral n m M lam) :
    AbstractWidthsClaim n m M lam := by
  intro hdim hM hgen
  have hEnv : Theorem_1_6_Stmt M lam :=
    theorem_1_6 lam hDom hDisc hAlm hHom hPitts hTight hC hE
  obtain ⟨U', hU'sub, hU'res, hU'shy, hU'eq⟩ :=
    theoremEquidistributionGeneral hL hE_sch hN hVC hC hEnv hW hdim hM hgen
  refine ⟨U', hU'sub, hU'res, hU'shy, fun g hg => ?_⟩
  have hgM : g ∈ Met n M := (hU'sub hg).1
  have hgInd : HasIndependentMasses g := (hU'sub hg).2
  refine ⟨hgM, ?_, ?_, ?_, hU'eq g hg⟩
  · intro p q hp hpq
    exact lt_of_lt_of_le
      (widthsStrictMonoGeneral hN hVC hMC hdim hM hgen hDom hDisc hAlm hHom hPitts hTight hFed
        hC hE hgM hgInd hp)
      (mWidth_le_of_le hgM (by omega) hpq)
  · intro p hp
    exact widthsUniquelyRealizedGeneral hVC hdim hM hgen hEnv hgM hgInd hp
  · intro p hp γ γ' hγ h0 V hV hVm
    exact widthsDifferentiableGeneral hVC hdim hM hgen hC hEnv hgM hgInd hp hγ h0 hV hVm

end DistinctAreas
