/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Equidistribution.Residual
public import DistinctAreas.Equidistribution.Sequence
public import DistinctAreas.Equidistribution.Linear
public import DistinctAreas.Width.Classes
public import DistinctAreas.Main.TheoremMain

/-!
# Theorems 1.3 (a), (b) and 1.4 in codimension one

Theorem 1.3 (a), (b) follows from the classes that realize the widths. For Theorem 1.4 let the
metric lie in none of the defect sets. Then no linear combination of trace defects is eventually
bounded below by a positive number, and the averaging lemma gives one sequence of widths.
-/

@[expose] public section

open scoped Manifold ContDiff Topology ENNReal
open MeasureTheory Set Filter

namespace DistinctAreas

/-- Countably many local models for the elements of `S_m(g)`, from three published theorems. -/
theorem hasSoundModels_all (hL : LaplaceSolvability) (hE : SchauderEstimate)
    (hN : StationaryNetworks) {n : ℕ} (M : ClosedManifold n) {m : ℕ} (hm : 1 ≤ m) :
    HasSoundModels M m := by
  rcases hm.eq_or_lt with rfl | h2
  · exact hasSoundModels_one hN
  · exact hasSoundModels_surface hL hE h2

/-- **Theorem 1.3 (a)** in codimension one, from two published theorems. -/
theorem widthsUniquelyRealized (hR : WidthsRealizedByHypersurfaces) (hG : WidthsRealizedByGeodesics)
    {n : ℕ} {M : ClosedManifold n} (h2 : 2 ≤ n) (h7 : n ≤ 7) (hM : ConnectedSpace M)
    {g : SymTensor n M} (hg : g ∈ Met n M) (hind : HasIndependentMasses g) (p : ℕ) (hp : 1 ≤ p) :
    ∃! V : Measure (Plane n M), V ∈ stationaryClass g (n - 1) ∧ V univ = width g p := by
  obtain ⟨V, hV, hVm⟩ := exists_mem_stationaryClass_width hR hG h2 h7 hM hp hg
  exact ⟨V, ⟨hV, hVm⟩, fun W hW => eq_of_mass_eq hind ⟨n - 1, by omega, le_rfl, hW.1⟩
    ⟨n - 1, by omega, le_rfl, hV⟩ (hW.2.trans hVm.symm)⟩

/-- **Theorem 1.3 (b)** in codimension one, from six published theorems. -/
theorem widthsDifferentiable (hL : LaplaceSolvability) (hE : SchauderEstimate)
    (hN : StationaryNetworks) (hR : WidthsRealizedByHypersurfaces) (hG : WidthsRealizedByGeodesics)
    (hC : CompactnessBoundedIndex) {n : ℕ} {M : ClosedManifold n} (h2 : 2 ≤ n) (h7 : n ≤ 7)
    (hM : ConnectedSpace M) {g : SymTensor n M} (hg : g ∈ Met n M) (hind : HasIndependentMasses g)
    (p : ℕ) (hp : 1 ≤ p) (γ γ' : ℝ → SymTensor n M) (hγ : HasPathDeriv γ γ') (h0 : γ 0 = g)
    (V : Measure (Plane n M)) (hV : V ∈ stationaryClass g (n - 1)) (hVm : V univ = width g p) :
    HasDerivAt (fun t => (width (γ t) p).toReal) (massDerivative g (γ' 0) V) 0 := by
  obtain ⟨B, hB⟩ := exists_realizesWidth hR hG hC h2 h7 hM hp
  exact hB.hasDerivAt_width h2 (hasSoundModels_all hL hE hN M (by omega)).hasModels hg hind hγ h0 hV
    hVm

variable {n : ℕ} {M : ClosedManifold n}

/-- **From smooth to continuous tensors.** If the weighted averages of the trace defects tend to
zero for all members of a dense sequence of smooth tensors, then the averages of the traces converge
for every continuous tensor. -/
theorem tendsto_average_trace {κ : ℕ → SymTensor n M} (hκ : DenseRange κ) {g : SymTensor n M}
    (hg : g ∈ Met n M) (hn : 2 ≤ n) (k : ContinuousTensor M) {V : ℕ → Measure (Plane n M)}
    (hV : ∀ i, 0 < V i univ) (hV' : ∀ i, V i univ ≠ ⊤)
    (h : ∀ r, Tendsto (fun q : ℕ => (∑ i ∈ Finset.range q, (V i).real univ *
      traceDefect g (κ r) (V i)) / ∑ i ∈ Finset.range q, (V i).real univ) atTop (𝓝 0)) :
    Tendsto (fun q : ℕ => (∑ i ∈ Finset.range q, ∫ S, k.trace g S ∂V i) /
      ∑ i ∈ Finset.range q, (V i).real univ) atTop
      (𝓝 ((n - 1 : ℝ) / n * ((1 / totalVolume g) *
        ∫ x, k.trace g ⟨x, ⊤⟩ ∂(areaMeasure g M id)))) := by
  have hdet := isUnit_planeGram_det hg
  obtain ⟨hkc, D, hD⟩ := k.continuous_trace hg
  have hfin : ∀ i, IsFiniteMeasure (V i) := fun i => ⟨lt_top_iff_ne_top.2 (hV' i)⟩
  have hreal : ∀ i, 0 < (V i).real univ := fun i => ENNReal.toReal_pos (hV i).ne' (hV' i)
  rw [Metric.tendsto_atTop']
  intro ε hε
  obtain ⟨r, hr⟩ := exists_dense_near hκ hg k (by positivity : 0 < ε / 4)
  -- the average for the smooth tensor `κ r`
  have hsum : ∀ q : ℕ, 0 < q → 0 < ∑ i ∈ Finset.range q, (V i).real univ := fun q hq =>
    Finset.sum_pos (fun i _ => hreal i) (Finset.nonempty_range_iff.2 hq.ne')
  have h1 : ∀ i, |∫ S, k.trace g S ∂V i - (V i).real univ * (traceDefect g (κ r) (V i) +
      meanTrace g (κ r))| ≤ ε / 4 * (V i).real univ := by
    intro i
    have h2 : (V i).real univ * (traceDefect g (κ r) (V i) + meanTrace g (κ r)) =
        ∫ S, planeTrace g (κ r) S ∂V i := by
      have h3 : massDerivative g (κ r) (V i) = (∫ S, planeTrace g (κ r) S ∂V i) / 2 :=
        integral_div 2 _
      rw [traceDefect, h3]
      field_simp [(hreal i).ne']
      ring
    have hik : Integrable (k.trace g) (V i) :=
      Integrable.of_bound hkc.aestronglyMeasurable D (Eventually.of_forall hD)
    rw [h2, ← integral_sub hik (integrable_planeTrace hg hdet _ _)]
    exact norm_integral_le_of_norm_le_const (Eventually.of_forall fun S =>
      (Real.norm_eq_abs (k.trace g S - planeTrace g (κ r) S)).trans_le (hr S))
  have h2 : ∀ q : ℕ, 0 < q → |(∑ i ∈ Finset.range q, ∫ S, k.trace g S ∂V i) /
      (∑ i ∈ Finset.range q, (V i).real univ) - ((∑ i ∈ Finset.range q, (V i).real univ *
        traceDefect g (κ r) (V i)) / (∑ i ∈ Finset.range q, (V i).real univ) +
          meanTrace g (κ r))| ≤ ε / 4 := by
    intro q hq
    have h3 := hsum q hq
    have h4 : (∑ i ∈ Finset.range q, ∫ S, k.trace g S ∂V i) /
        (∑ i ∈ Finset.range q, (V i).real univ) - ((∑ i ∈ Finset.range q, (V i).real univ *
          traceDefect g (κ r) (V i)) / (∑ i ∈ Finset.range q, (V i).real univ) +
            meanTrace g (κ r)) = (∑ i ∈ Finset.range q, (∫ S, k.trace g S ∂V i -
              (V i).real univ * (traceDefect g (κ r) (V i) + meanTrace g (κ r)))) /
                ∑ i ∈ Finset.range q, (V i).real univ := by
      rw [Finset.sum_sub_distrib]
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      field_simp
    rw [h4, abs_div, abs_of_pos h3, div_le_iff₀ h3, Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => h1 i)
  -- the averages over `M`
  have h3 : |meanTrace g (κ r) - (n - 1 : ℝ) / n * ((1 / totalVolume g) *
      ∫ x, k.trace g ⟨x, ⊤⟩ ∂(areaMeasure g M id))| ≤ ε / 4 := by
    have hvol := totalVolume_pos hg
    have hfinM : IsFiniteMeasure (areaMeasure g M id) :=
      ⟨lt_top_iff_ne_top.2 (areaMeasure_univ_ne_top g M contMDiff_id)⟩
    have hid : ∀ x : M, Function.Injective (mfderiv (𝓡 n) (𝓡 n) (id : M → M) x) := fun x => by
      rw [mfderiv_id]
      exact Function.injective_id
    have hmeas : Measurable fun x : M => (⟨x, ⊤⟩ : Plane n M) := by
      have h4 := measurable_tangentPlane (n := n) (m := n) (S := M) (f := (id : M → M))
        contMDiff_id hid
      have h5 : (fun x : M => (⟨x, ⊤⟩ : Plane n M)) =
          fun x : M => ⟨id x, (mfderiv (𝓡 n) (𝓡 n) (id : M → M) x).range⟩ := by
        funext x
        have h6 : (mfderiv (𝓡 n) (𝓡 n) (id : M → M) x).range = ⊤ := by
          rw [mfderiv_id]
          exact LinearMap.range_id
        exact congrArg (fun W => (⟨x, W⟩ : Plane n M)) h6.symm
      rw [h5]
      exact h4
    obtain ⟨D', hD'⟩ := Density.exists_abs_planeTrace_le hg (κ r)
    have hi1 : Integrable (fun x : M => k.trace g ⟨x, ⊤⟩) (areaMeasure g M id) :=
      Integrable.of_bound (hkc.measurable.comp hmeas).aestronglyMeasurable D
        (Eventually.of_forall fun x => hD _)
    have hi2 : Integrable (fun x : M => planeTrace g (κ r) ⟨x, ⊤⟩) (areaMeasure g M id) :=
      Integrable.of_bound ((continuous_planeTrace hg hdet (κ r)).measurable.comp
        hmeas).aestronglyMeasurable D' (Eventually.of_forall fun x => hD' _)
    have h4 : |∫ x, planeTrace g (κ r) ⟨x, ⊤⟩ ∂(areaMeasure g M id) -
        ∫ x, k.trace g ⟨x, ⊤⟩ ∂(areaMeasure g M id)| ≤ ε / 4 * totalVolume g := by
      rw [← integral_sub hi2 hi1]
      refine norm_integral_le_of_norm_le_const (f := fun x : M =>
        planeTrace g (κ r) ⟨x, ⊤⟩ - k.trace g ⟨x, ⊤⟩) (Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_sub_comm]
      exact hr _
    have hn1 : 0 ≤ (n - 1 : ℝ) / n ∧ (n - 1 : ℝ) / n ≤ 1 := by
      have h5 : (2 : ℝ) ≤ n := by exact_mod_cast hn
      exact ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩
    rw [meanTrace, ← mul_sub, ← mul_sub, abs_mul, abs_mul, abs_of_nonneg hn1.1,
      abs_of_pos (one_div_pos.2 hvol)]
    calc (n - 1 : ℝ) / n * (1 / totalVolume g * |_|)
        ≤ 1 * (1 / totalVolume g * (ε / 4 * totalVolume g)) := by
          refine mul_le_mul hn1.2 ?_ (by positivity) zero_le_one
          exact mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = ε / 4 := by field_simp
  obtain ⟨Q, hQ⟩ := (Metric.tendsto_atTop'.1 (h r)) (ε / 4) (by positivity)
  refine ⟨Q, fun q hq => ?_⟩
  have h4 := hQ q hq
  rw [Real.dist_eq, sub_zero] at h4
  have h5 := h2 q ((Nat.zero_le Q).trans_lt hq)
  rw [Real.dist_eq]
  have h6 := abs_lt.1 h4
  have h7 := abs_le.1 h5
  have h8 := abs_le.1 h3
  refine abs_lt.2 ⟨?_, ?_⟩ <;> linarith [h6.1, h6.2, h7.1, h7.2, h8.1, h8.2]

/-- **Theorem 1.4 for one metric.** If the metric lies in no defect set of a dense sequence of
tensors, then a sequence of widths is equidistributed on average. -/
theorem exists_equidistributed (hn : 2 ≤ n) {B : ℕ → SymTensor n M → Set (Measure (Plane n M))}
    (hB : ∀ p, 1 ≤ p → RealizesWidth p (B p)) {κ : ℕ → SymTensor n M} (hκ : DenseRange κ)
    {g : SymTensor n M} (hg : g ∈ equidistributionSet B κ) :
    ∃ P : ℕ → ℕ, (∀ i, 1 ≤ P i) ∧ Tendsto P atTop atTop ∧ IsEquidistributed g P := by
  obtain ⟨hgM, hind, hdef⟩ := hg
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  -- the varifold that realizes the width `ω_p`
  have hex : ∀ p, 1 ≤ p → ∃ V : Measure (Plane n M), V ∈ stationaryClass g (n - 1) ∧
      V univ = width g p := fun p hp => ((hB p hp).existsUnique hn hgM hind).exists
  choose! U hUS hUm using hex
  have hpos : ∀ p, 1 ≤ p → 0 < U p univ ∧ U p univ ≠ ⊤ := fun p hp => by
    rw [hUm p hp]
    exact (hB p hp).width_pos hn hgM
  have huniq : ∀ p, 1 ≤ p → ∀ V ∈ stationaryClass g (n - 1), V univ = width g p → V = U p :=
    fun p hp V hV hVm => eq_of_mass_eq hind ⟨n - 1, by omega, le_rfl, hV⟩
      ⟨n - 1, by omega, le_rfl, hUS p hp⟩ (hVm.trans (hUm p hp).symm)
  have hreal : ∀ p, 1 ≤ p → 0 < (U p).real univ := fun p hp =>
    ENNReal.toReal_pos (hpos p hp).1.ne' (hpos p hp).2
  -- the trace defects of the members of the dense sequence, and the bound for them
  let x : ℕ → ℕ → ℝ := fun r p => if 1 ≤ p then traceDefect g (κ r) (U p) else 0
  have hbdd : ∀ r, ∃ C, ∀ p, |x r p| ≤ C := by
    intro r
    obtain ⟨C, hC⟩ := exists_bound_traceDefect hgM hn (κ r)
    refine ⟨max C 0, fun p => ?_⟩
    by_cases hp : 1 ≤ p
    · simp only [x, ite_eq_left hp]
      exact (hC (U p) (hpos p hp).1 (hpos p hp).2).trans (le_max_left _ _)
    · simp only [x, ite_eq_right hp, abs_zero]
      exact le_max_right _ _
  choose C hC using hbdd
  -- no linear combination of the defects is eventually bounded below by a positive number
  have hcomb : ∀ (R : ℕ) (a : Fin R → ℝ), ∀ ε > 0, ∀ j : ℕ, ∃ p, j ≤ p ∧ ∑ r, a r * x r p < ε := by
    intro R a ε hε j
    obtain ⟨i, hi⟩ := exists_dense_near_smooth hκ hgM (∑ r : Fin R, a r • κ r)
      (by positivity : 0 < ε / 8)
    obtain ⟨I, hI⟩ := exists_nat_one_div_lt (by positivity : 0 < ε / 2)
    have h1 := hdef i I (max j 1)
    simp only [defectSet, mem_ofPred_eq, not_and, not_forall] at h1
    obtain ⟨p, hjp, hp, h2⟩ := h1 hgM
    push Not at h2
    refine ⟨p, (le_max_left _ _).trans hjp, ?_⟩
    obtain ⟨⟨V, hV⟩, hsub⟩ := (hB p hp).realizers_nonempty hn hgM
    have h3 := h2 V hV
    rw [huniq p hp V (hsub V hV) hV.2] at h3
    have h4 := abs_traceDefect_sub_le hgM hn (hpos p hp).1 (hpos p hp).2 hi
    have h5 : ∑ r : Fin R, a r * x r p = traceDefect g (∑ r : Fin R, a r • κ r) (U p) := by
      simp only [x, ite_eq_left hp, traceDefect]
      rw [massDerivative_sum hgM (hpos p hp).2, meanTrace_sum hgM, Finset.mul_sum, Finset.sum_div,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      ring
    rw [h5]
    have h6 := (abs_le.1 h4).2
    linarith
  obtain ⟨P, hP1, hP, hlim⟩ :=
    exists_averaging_sequence (w := fun p => (U p).real univ) hreal hC hcomb
  refine ⟨P, hP1, hP, fun i => ⟨U (P i), hUS _ (hP1 i), hUm _ (hP1 i)⟩, fun V hV k => ?_⟩
  have hVU : ∀ i, V i = U (P i) := fun i => huniq _ (hP1 i) _ (hV i).1 (hV i).2
  have hw : ∀ i, (width g (P i)).toReal = (U (P i)).real univ := fun i => by
    rw [measureReal_def, hUm _ (hP1 i)]
  simp only [hVU, hw]
  exact tendsto_average_trace hκ hgM hn k (fun i => (hpos _ (hP1 i)).1)
    (fun i => (hpos _ (hP1 i)).2) fun r => by simpa only [x, hP1, ite_eq_left] using hlim r

/-- **Theorem 1.4** in codimension one, from seven published theorems. -/
theorem theoremEquidistribution (hL : LaplaceSolvability) (hE : SchauderEstimate)
    (hN : StationaryNetworks) (hR : WidthsRealizedByHypersurfaces) (hG : WidthsRealizedByGeodesics)
    (hC : CompactnessBoundedIndex) (hW : WeylLaw) : TheoremEquidistribution := by
  intro n M h2 h7 hM
  have hB : ∀ p, 1 ≤ p → ∃ B : SymTensor n M → Set (Measure (Plane n M)), RealizesWidth p B :=
    fun p hp => exists_realizesWidth hR hG hC h2 h7 hM hp
  choose! B hB using hB
  obtain ⟨a, ha, hWa⟩ := hW n h2
  have hsec : SecondCountableTopology (SymTensor n M) := secondCountable_symTensor
  obtain ⟨κ, hκ⟩ := TopologicalSpace.exists_dense_seq (SymTensor n M)
  obtain ⟨h1, h3⟩ := residual_and_shy_equidistributionSet h2
    (fun m hm _ => hasSoundModels_all hL hE hN M hm) hB ha (hWa M hM) hκ
  exact ⟨equidistributionSet B κ, fun g hg => ⟨hg.1, hg.2.1⟩, h1, h3,
    fun g hg => exists_equidistributed h2 hB hκ hg⟩

end DistinctAreas
