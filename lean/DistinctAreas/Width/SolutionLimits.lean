/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Network.GeodesicEquation

/-!
# Limits of solutions of smooth differential equations

Solutions on the real line of one smooth autonomous differential equation with values in one compact
set have a subsequence that converges, uniformly on bounded sets of times, to a solution. We apply
this to the equation for the position and the momentum of the critical curves of an energy. The
energy may depend on a parameter, which we add to the unknowns, with the derivative zero.
-/

@[expose] public section

open scoped ContDiff Topology NNReal InnerProductSpace
open MeasureTheory Set Filter Metric

namespace DistinctAreas.Geodesics

/-! ### Compactness -/

section Compactness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The estimate of Gronwall for two solutions, for positive times. -/
private theorem dist_le_forward {F : E → E} {K : ℝ≥0} (hF : LipschitzWith K F) {X Y : ℝ → E}
    (hX : ∀ t, HasDerivAt X (F (X t)) t) (hY : ∀ t, HasDerivAt Y (F (Y t)) t) {t : ℝ}
    (ht : 0 ≤ t) : dist (X t) (Y t) ≤ dist (X 0) (Y 0) * Real.exp (K * t) := by
  have h := dist_le_of_trajectories_ODE (v := fun _ => F) (a := 0) (b := t) (fun _ => hF)
    (fun s _ => (hX s).continuousAt.continuousWithinAt) (fun s _ => (hX s).hasDerivWithinAt)
    (fun s _ => (hY s).continuousAt.continuousWithinAt) (fun s _ => (hY s).hasDerivWithinAt)
    le_rfl t (right_mem_Icc.2 ht)
  rwa [sub_zero] at h

/-- The estimate of Gronwall for two solutions on the real line. -/
theorem dist_le_of_lipschitz {F : E → E} {K : ℝ≥0} (hF : LipschitzWith K F) {X Y : ℝ → E}
    (hX : ∀ t, HasDerivAt X (F (X t)) t) (hY : ∀ t, HasDerivAt Y (F (Y t)) t) (t : ℝ) :
    dist (X t) (Y t) ≤ dist (X 0) (Y 0) * Real.exp (K * |t|) := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
    exact dist_le_forward hF hX hY ht
  · have hr : ∀ {Z : ℝ → E}, (∀ t, HasDerivAt Z (F (Z t)) t) → ∀ s,
        HasDerivAt (fun s => Z (-s)) (-F (Z (-s))) s := fun hZ s => by
      have h := (hZ (-s)).scomp s (hasDerivAt_neg s)
      rw [neg_one_smul] at h
      exact h
    have h := dist_le_forward (F := fun x => -F x) (K := K) hF.neg (hr hX) (hr hY)
      (neg_nonneg.2 ht)
    simpa only [neg_neg, neg_zero, abs_of_nonpos ht] using h

variable [FiniteDimensional ℝ E]

/-- A smooth vector field agrees on a compact set with a vector field that is Lipschitz. -/
theorem exists_lipschitz_eq {F : E → E} (hF : ContDiff ℝ ∞ F) {S : Set E} (hS : IsCompact S) :
    ∃ (F' : E → E) (K : ℝ≥0), LipschitzWith K F' ∧ ∀ z ∈ S, F' z = F z := by
  obtain ⟨R, hR⟩ := hS.isBounded.exists_norm_le
  let β : ContDiffBump (0 : E) := ⟨|R| + 1, |R| + 2, by positivity, by linarith⟩
  have hF' : ContDiff ℝ ∞ fun z => β z • F z := β.contDiff.smul hF
  have hcF' : HasCompactSupport fun z => β z • F z := β.hasCompactSupport.smul_right
  obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hcF' hF' (by simp)
  refine ⟨_, K, hK, fun z hz => ?_⟩
  have h1 : z ∈ closedBall (0 : E) β.rIn := by
    rw [mem_closedBall_zero_iff]
    exact (hR z hz).trans ((le_abs_self R).trans (le_add_of_nonneg_right zero_le_one))
  simp only [β.one_of_mem_closedBall h1, one_smul]

/-- **Compactness.** Solutions of one smooth differential equation on the real line with values in
one compact set have a subsequence that converges to a solution, uniformly on bounded sets of times:
the values at converging times converge. -/
theorem exists_subseq_of_solutions {F : E → E} (hF : ContDiff ℝ ∞ F) {X : ℕ → ℝ → E}
    (hX : ∀ j t, HasDerivAt (X j) (F (X j t)) t) {S : Set E} (hS : IsCompact S)
    (hXS : ∀ j t, X j t ∈ S) :
    ∃ (φ : ℕ → ℕ) (Y : ℝ → E), StrictMono φ ∧ (∀ t, HasDerivAt Y (F (Y t)) t) ∧
      ∀ (r : ℕ → ℝ) (r₀ : ℝ), Tendsto r atTop (𝓝 r₀) →
        Tendsto (fun j => X (φ j) (r j)) atTop (𝓝 (Y r₀)) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨F', K, hK, hFF⟩ := exists_lipschitz_eq hF hS
  have hX' : ∀ j t, HasDerivAt (X j) (F' (X j t)) t := fun j t => by
    rw [hFF _ (hXS j t)]
    exact hX j t
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn hF.continuous.continuousOn
  have hLip : ∀ j, LipschitzWith C.toNNReal (X j) := fun j =>
    lipschitzWith_of_nnnorm_deriv_le (fun t => (hX j t).differentiableAt) fun t => by
      rw [(hX j t).deriv, ← NNReal.coe_le_coe, coe_nnnorm]
      exact (hC _ (hXS j t)).trans (Real.le_coe_toNNReal C)
  obtain ⟨x₀, -, φ, hφ, hx₀⟩ := hS.tendsto_subseq fun j => hXS j 0
  -- the subsequence converges at every time
  have hcau : ∀ t, CauchySeq fun j => X (φ j) t := fun t => by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hx₀.cauchySeq (ε / Real.exp (K * |t|))
      (by positivity)
    refine ⟨N, fun i hi j hj => (dist_le_of_lipschitz hK (hX' _) (hX' _) t).trans_lt ?_⟩
    exact (lt_div_iff₀ (Real.exp_pos _)).1 (hN i hi j hj)
  choose Y hY using fun t => cauchySeq_tendsto_of_complete (hcau t)
  have hYc : Continuous Y := by
    refine LipschitzWith.continuous (K := C.toNNReal) (LipschitzWith.of_dist_le_mul fun s t => ?_)
    exact le_of_tendsto ((hY s).dist (hY t))
      (Eventually.of_forall fun j => (hLip (φ j)).dist_le_mul s t)
  -- the integral equation passes to the limit
  have hint : ∀ t, Y t = Y 0 + ∫ s in (0 : ℝ)..t, F (Y s) := by
    intro t
    have h1 : ∀ j, X (φ j) t = X (φ j) 0 + ∫ s in (0 : ℝ)..t, F (X (φ j) s) := fun j => by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hX (φ j) s)
        ((hF.continuous.comp (hLip (φ j)).continuous).intervalIntegrable _ _)]
      abel
    have h2 : Tendsto (fun j => ∫ s in (0 : ℝ)..t, F (X (φ j) s)) atTop
        (𝓝 (∫ s in (0 : ℝ)..t, F (Y s))) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => C)
        (Eventually.of_forall fun j =>
          (hF.continuous.comp (hLip (φ j)).continuous).aestronglyMeasurable)
        (Eventually.of_forall fun j => ae_of_all _ fun s _ => hC _ (hXS _ _))
        intervalIntegrable_const (ae_of_all _ fun s _ => ?_)
      exact (hF.continuous.tendsto _).comp (hY s)
    exact tendsto_nhds_unique (hY t) (((hY 0).add h2).congr fun j => (h1 j).symm)
  refine ⟨φ, Y, hφ, fun t => ?_, fun r r₀ hr => ?_⟩
  · have h1 := ((hF.continuous.comp hYc).integral_hasStrictDerivAt 0 t).hasDerivAt.const_add (Y 0)
    exact h1.congr_of_eventuallyEq (Eventually.of_forall hint)
  · refine (hY r₀).congr_dist ?_
    have h1 : Tendsto (fun j => (C.toNNReal : ℝ) * dist r₀ (r j)) atTop (𝓝 0) := by
      have h2 := ((tendsto_const_nhds (x := r₀)).dist hr).const_mul (C.toNNReal : ℝ)
      rwa [dist_self, mul_zero] at h2
    exact squeeze_zero (fun _ => dist_nonneg) (fun j => (hLip (φ j)).dist_le_mul r₀ (r j)) h1

end Compactness

/-! ### The equation for the position and the momentum, with a parameter -/

section Hamilton

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The position and the momentum of an extremal curve solve the differential equation of first
order. -/
theorem hasDerivAt_hamilton {K : V → BForm V} {c : ℝ} (hc : 0 < c)
    (hpos : ∀ z a, c * ‖a‖ ^ 2 ≤ BForm.bil (K z) a a) {W : ℝ → V} (hW : IsExtremalCurve K W)
    (t : ℝ) : HasDerivAt (fun t => (W t, momentumMap K (W t) (deriv W t)))
      (hamiltonField K (W t, momentumMap K (W t) (deriv W t))) t := by
  have h1 : HasDerivAt W (deriv W t) t := (hW.smooth.differentiable (by simp) t).hasDerivAt
  simp only [hamiltonField, (velocityMap_momentumMap hc hpos (W t) (deriv W t)).1]
  exact h1.prodMk (hW.equation t)

/-- The first component of a solution of the differential equation of first order is an extremal
curve. -/
theorem isExtremalCurve_of_hamilton {K : V → BForm V} (hK : ContDiff ℝ ∞ K) {c : ℝ} (hc : 0 < c)
    (hpos : ∀ z a, c * ‖a‖ ^ 2 ≤ BForm.bil (K z) a a) {X : ℝ → V × V}
    (hX : ∀ t, HasDerivAt X (hamiltonField K (X t)) t) :
    IsExtremalCurve K (fun t => (X t).1) ∧
      ∀ t, deriv (fun t => (X t).1) t = velocityMap K (X t).1 (X t).2 := by
  have hXs : ContDiff ℝ ∞ X := contDiffOn_univ.1
    (contDiffOn_of_solution (contDiff_hamiltonField hK hc hpos) isOpen_univ fun t _ => hX t)
  have h1 : ∀ t, deriv (fun t => (X t).1) t = velocityMap K (X t).1 (X t).2 := fun t =>
    ((ContinuousLinearMap.fst ℝ V V).hasFDerivAt.comp_hasDerivAt t (hX t)).deriv
  refine ⟨⟨contDiff_fst.comp hXs, fun t => ?_⟩, h1⟩
  simp only [h1, (velocityMap_momentumMap hc hpos _ _).2]
  exact (ContinuousLinearMap.snd ℝ V V).hasFDerivAt.comp_hasDerivAt t (hX t)

/-- The vector field for a parameter, the position and the momentum. -/
noncomputable def pathField (K : ℝ × V → BForm V) (x : ℝ × V × V) : ℝ × V × V :=
  (0, hamiltonField (fun z => K (x.1, z)) x.2)

/-- The momentum is a smooth function of the parameter and the point. -/
theorem contDiff_momentumMap_path {K : ℝ × V → BForm V} (hK : ContDiff ℝ ∞ K) :
    ContDiff ℝ ∞ fun p : ℝ × V => momentumMap (fun z => K (p.1, z)) p.2 := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × V => (rieszVec (V := V)) ∘L BForm.bil (K p) :=
    contDiff_const.clm_comp (contDiff_bil_comp hK)
  exact h1

/-- The map from momenta to velocities is a smooth function of the parameter and the point. -/
theorem contDiff_velocityMap_path {K : ℝ × V → BForm V} (hK : ContDiff ℝ ∞ K)
    (hpos : ∀ t, ∃ c : ℝ, 0 < c ∧ ∀ z a, c * ‖a‖ ^ 2 ≤ BForm.bil (K (t, z)) a a) :
    ContDiff ℝ ∞ fun p : ℝ × V => velocityMap (fun z => K (p.1, z)) p.2 := by
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  refine contDiff_iff_contDiffAt.2 fun p => ?_
  obtain ⟨c, hc, hp⟩ := hpos p.1
  obtain ⟨e, he⟩ := exists_momentumMap_equiv (K := fun z => K (p.1, z)) hc hp p.2
  have h1 : ContDiffAt ℝ ∞ (ContinuousLinearMap.inverse : (V →L[ℝ] V) → V →L[ℝ] V)
      (momentumMap (fun z => K (p.1, z)) p.2) := he ▸ contDiffAt_map_inverse e
  exact h1.comp p (contDiff_momentumMap_path hK).contDiffAt

/-- The force is a smooth function of the parameter, the point and the velocity. -/
theorem contDiff_forceVec_path {K : ℝ × V → BForm V} (hK : ContDiff ℝ ∞ K) :
    ContDiff ℝ ∞ fun x : (ℝ × V) × V => forceVec (fun z => K (x.1.1, z)) x.1.2 x.2 := by
  have h1 : ContDiff ℝ ∞ (fderiv ℝ K) := hK.fderiv_right (by simp)
  have h2 : ∀ (p : ℝ × V) (v : V), fderiv ℝ (fun z => K (p.1, z)) p.2 v = fderiv ℝ K p (0, v) :=
    fun p v => by
      have h3 : HasFDerivAt (fun z => K (p.1, z))
          (fderiv ℝ K p ∘L ContinuousLinearMap.inr ℝ ℝ V) p.2 :=
        (hK.differentiable (by simp) p).hasFDerivAt.comp p.2 (hasFDerivAt_prodMk_right p.1 p.2)
      rw [h3.fderiv]
      rfl
  simp only [forceVec, h2]
  refine ContDiff.sum fun i _ => ContDiff.smul (ContDiff.div_const ?_ 2) contDiff_const
  have h4 : ContDiff ℝ ∞ fun x : (ℝ × V) × V =>
      fderiv ℝ K x.1 ((0 : ℝ), stdOrthonormalBasis ℝ V i) :=
    (h1.comp contDiff_fst).clm_apply contDiff_const
  exact ((contDiff_bil_comp h4).clm_apply contDiff_snd).clm_apply contDiff_snd

/-- The vector field for the parameter, the position and the momentum is smooth. -/
theorem contDiff_pathField {K : ℝ × V → BForm V} (hK : ContDiff ℝ ∞ K)
    (hpos : ∀ t, ∃ c : ℝ, 0 < c ∧ ∀ z a, c * ‖a‖ ^ 2 ≤ BForm.bil (K (t, z)) a a) :
    ContDiff ℝ ∞ (pathField K) := by
  have h0 : ContDiff ℝ ∞ fun x : ℝ × V × V => (x.1, x.2.1) :=
    contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  have h0' : ContDiff ℝ ∞ fun x : ℝ × V × V => x.2.2 := contDiff_snd.comp contDiff_snd
  have h1 : ContDiff ℝ ∞ fun x : ℝ × V × V => velocityMap (fun z => K (x.1, z)) x.2.1 x.2.2 :=
    ContDiff.clm_apply (ContDiff.comp (g := fun p : ℝ × V => velocityMap (fun z => K (p.1, z)) p.2)
      (f := fun x : ℝ × V × V => (x.1, x.2.1)) (contDiff_velocityMap_path hK hpos) h0) h0'
  have h2 : ContDiff ℝ ∞ fun x : ℝ × V × V => forceVec (fun z => K (x.1, z)) x.2.1
      (velocityMap (fun z => K (x.1, z)) x.2.1 x.2.2) :=
    ContDiff.comp (g := fun x : (ℝ × V) × V => forceVec (fun z => K (x.1.1, z)) x.1.2 x.2)
      (f := fun x : ℝ × V × V => ((x.1, x.2.1), velocityMap (fun z => K (x.1, z)) x.2.1 x.2.2))
      (contDiff_forceVec_path hK) (h0.prodMk h1)
  have h3 : pathField K = fun x : ℝ × V × V => ((0 : ℝ),
      (velocityMap (fun z => K (x.1, z)) x.2.1 x.2.2, forceVec (fun z => K (x.1, z)) x.2.1
        (velocityMap (fun z => K (x.1, z)) x.2.1 x.2.2))) := rfl
  rw [h3]
  exact contDiff_const.prodMk (h1.prodMk h2)

/-- **Limits of extremal curves.** Let the energy depend smoothly on a parameter, let `τ j → 0` be
parameters, and let `W j` be extremal curves for the parameters `τ j` whose positions and velocities
stay in a compact set. A subsequence converges, together with the velocities and uniformly on
bounded sets of times, to an extremal curve for the parameter `0`. -/
theorem exists_subseq_extremal {K : ℝ × V → BForm V} (hK : ContDiff ℝ ∞ K)
    (hpos : ∀ t, ∃ c : ℝ, 0 < c ∧ ∀ z a, c * ‖a‖ ^ 2 ≤ BForm.bil (K (t, z)) a a) {τ : ℕ → ℝ}
    (hτ : Tendsto τ atTop (𝓝 0)) {W : ℕ → ℝ → V}
    (hW : ∀ j, IsExtremalCurve (fun z => K (τ j, z)) (W j)) {S : Set (V × V)} (hS : IsCompact S)
    (hWS : ∀ j t, (W j t, deriv (W j) t) ∈ S) :
    ∃ (φ : ℕ → ℕ) (Y : ℝ → V), StrictMono φ ∧ IsExtremalCurve (fun z => K (0, z)) Y ∧
      ∀ (r : ℕ → ℝ) (r₀ : ℝ), Tendsto r atTop (𝓝 r₀) →
        Tendsto (fun j => W (φ j) (r j)) atTop (𝓝 (Y r₀)) ∧
        Tendsto (fun j => deriv (W (φ j)) (r j)) atTop (𝓝 (deriv Y r₀)) := by
  have hF := contDiff_pathField hK hpos
  let P : ℝ × V × V → ℝ × V × V := fun x =>
    (x.1, x.2.1, momentumMap (fun z => K (x.1, z)) x.2.1 x.2.2)
  have hP : Continuous P := by
    have h1 : Continuous fun x : ℝ × V × V => momentumMap (fun z => K (x.1, z)) x.2.1 x.2.2 :=
      ((contDiff_momentumMap_path hK).continuous.comp
        (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).clm_apply
          (continuous_snd.comp continuous_snd)
    exact continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk h1)
  let X : ℕ → ℝ → ℝ × V × V := fun j t => P (τ j, W j t, deriv (W j) t)
  have hX : ∀ j t, HasDerivAt (X j) (pathField K (X j t)) t := fun j t => by
    obtain ⟨c, hc, hp⟩ := hpos (τ j)
    exact (hasDerivAt_const t (τ j)).prodMk (hasDerivAt_hamilton hc hp (hW j) t)
  have hXS : ∀ j t, X j t ∈ P '' (insert 0 (range τ) ×ˢ S) := fun j t =>
    mem_image_of_mem P ⟨mem_insert_of_mem _ (mem_range_self j), hWS j t⟩
  obtain ⟨φ, Y, hφ, hY, hlim⟩ := exists_subseq_of_solutions hF hX
    ((hτ.isCompact_insert_range.prod hS).image hP) hXS
  -- the parameter of the limit is zero
  have hY0 : ∀ t, (Y t).1 = 0 := fun t => by
    have h1 := (continuous_fst.tendsto _).comp (hlim (fun _ => t) t tendsto_const_nhds)
    exact tendsto_nhds_unique h1 (hτ.comp hφ.tendsto_atTop)
  obtain ⟨c, hc, hp⟩ := hpos 0
  have hK0 : ContDiff ℝ ∞ fun z => K (0, z) := hK.comp (contDiff_const.prodMk contDiff_id)
  have hY2 : ∀ t, HasDerivAt (fun t => (Y t).2) (hamiltonField (fun z => K (0, z)) (Y t).2) t :=
    fun t => by
      have h1 := (ContinuousLinearMap.snd ℝ ℝ (V × V)).hasFDerivAt.comp_hasDerivAt t (hY t)
      have h2 : (pathField K (Y t)).2 = hamiltonField (fun z => K (0, z)) (Y t).2 := by
        simp only [pathField, hY0]
      rw [← h2]
      exact h1
  obtain ⟨h1, h2⟩ := isExtremalCurve_of_hamilton hK0 hc hp hY2
  refine ⟨φ, fun t => (Y t).2.1, hφ, h1, fun r r₀ hr => ⟨?_, ?_⟩⟩
  · exact ((continuous_fst.comp continuous_snd).tendsto _).comp (hlim r r₀ hr)
  · have h3 := ((continuous_fst.comp (continuous_snd.comp hF.continuous)).tendsto _).comp
      (hlim r r₀ hr)
    have h4 : (pathField K (Y r₀)).2.1 = deriv (fun t => (Y t).2.1) r₀ := by
      simp only [pathField, hY0, h2]
      rfl
    have h5 : ∀ j, (pathField K (X (φ j) (r j))).2.1 = deriv (W (φ j)) (r j) := fun j => by
      obtain ⟨c, hc, hp⟩ := hpos (τ (φ j))
      exact (velocityMap_momentumMap (K := fun z => K (τ (φ j), z)) hc hp _ _).1
    rw [← h4]
    exact h3.congr h5

omit [FiniteDimensional ℝ V] in
/-- The value of the form on a velocity is continuous in the parameter, the point and the
velocity. -/
theorem continuous_bil_path {K : ℝ × V → BForm V} (hK : ContDiff ℝ ∞ K) :
    Continuous fun x : (ℝ × V) × V => BForm.bil (K x.1) x.2 x.2 :=
  (((contDiff_bil_comp hK).continuous.comp continuous_fst).clm_apply continuous_snd).clm_apply
    continuous_snd

/-- **Limits of extremal curves of unit speed.** Let `y j` be extremal curves in a compact set `Z`
for the parameters `τ j → 0`, with the constant speeds `l j > 0`. In the parametrization by arc
length a subsequence converges to an extremal curve of unit speed for the parameter `0`. -/
theorem exists_subseq_unit_speed {K : ℝ × V → BForm V} (hK : ContDiff ℝ ∞ K)
    (hpos : ∀ t, ∃ c : ℝ, 0 < c ∧ ∀ z a, c * ‖a‖ ^ 2 ≤ BForm.bil (K (t, z)) a a) {τ : ℕ → ℝ}
    (hτ : Tendsto τ atTop (𝓝 0)) {Z : Set V} (hZ : IsCompact Z) {c : ℝ} (hc : 0 < c)
    (hposZ : ∀ j, ∀ z ∈ Z, ∀ a, c * ‖a‖ ^ 2 ≤ BForm.bil (K (τ j, z)) a a) {y : ℕ → ℝ → V}
    {l : ℕ → ℝ} (hl : ∀ j, 0 < l j) (hy : ∀ j, IsExtremalCurve (fun z => K (τ j, z)) (y j))
    (hyZ : ∀ j t, y j t ∈ Z)
    (hspeed : ∀ j t, BForm.bil (K (τ j, y j t)) (deriv (y j) t) (deriv (y j) t) = l j ^ 2) :
    ∃ (φ : ℕ → ℕ) (W : ℝ → V), StrictMono φ ∧ IsExtremalCurve (fun z => K (0, z)) W ∧
      (∀ r, W r ∈ Z) ∧ (∀ r, BForm.bil (K (0, W r)) (deriv W r) (deriv W r) = 1) ∧
      ∀ (r : ℕ → ℝ) (r₀ : ℝ), Tendsto r atTop (𝓝 r₀) →
        Tendsto (fun j => y (φ j) ((l (φ j))⁻¹ * r j)) atTop (𝓝 (W r₀)) ∧
        Tendsto (fun j => (l (φ j))⁻¹ • deriv (y (φ j)) ((l (φ j))⁻¹ * r j)) atTop
          (𝓝 (deriv W r₀)) := by
  -- the curves with unit speed
  let U : ℕ → ℝ → V := fun j r => y j ((l j)⁻¹ * r)
  have hU : ∀ j, IsExtremalCurve (fun z => K (τ j, z)) (U j) ∧ ∀ r, deriv (U j) r =
      (l j)⁻¹ • deriv (y j) ((l j)⁻¹ * r) := fun j => by
    have h1 := (hy j).rescale 0 (l j)⁻¹
    simp only [zero_add] at h1
    exact h1
  have hunit : ∀ j r, BForm.bil (K (τ j, U j r)) (deriv (U j) r) (deriv (U j) r) = 1 :=
    fun j r => by
      have h1 := hspeed j ((l j)⁻¹ * r)
      have h2 := (hl j).ne'
      rw [(hU j).2]
      simp only [map_smul, smul_apply, smul_eq_mul, U, h1]
      field_simp
  have hbound : ∀ j r, ‖deriv (U j) r‖ ≤ √(1 / c) := fun j r => by
    have h1 := hposZ j (U j r) (hyZ _ _) (deriv (U j) r)
    rw [hunit] at h1
    exact Real.le_sqrt_of_sq_le ((le_div_iff₀ hc).2 (by rwa [mul_comm]))
  obtain ⟨φ, W, hφ, hW, hlim⟩ := exists_subseq_extremal hK hpos hτ (W := U) (fun j => (hU j).1)
    (hZ.prod (isCompact_closedBall (0 : V) √(1 / c)))
    fun j r => ⟨hyZ _ _, mem_closedBall_zero_iff.2 (hbound j r)⟩
  refine ⟨φ, W, hφ, hW, fun r => ?_, fun r => ?_, fun r r₀ hr => ⟨(hlim r r₀ hr).1, ?_⟩⟩
  · exact hZ.isClosed.mem_of_tendsto (hlim (fun _ => r) r tendsto_const_nhds).1
      (Eventually.of_forall fun j => hyZ _ _)
  · obtain ⟨h1, h2⟩ := hlim (fun _ => r) r tendsto_const_nhds
    have h3 := ((continuous_bil_path hK).tendsto ((0, W r), deriv W r)).comp
      (((hτ.comp hφ.tendsto_atTop).prodMk_nhds h1).prodMk_nhds h2)
    refine tendsto_nhds_unique h3 (tendsto_const_nhds.congr fun j => ?_)
    exact (hunit (φ j) r).symm
  · exact (hlim r r₀ hr).2.congr fun j => (hU (φ j)).2 _

end Hamilton

end DistinctAreas.Geodesics
