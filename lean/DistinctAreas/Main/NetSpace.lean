/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Inputs.Compactness
public import DistinctAreas.Network.Sound
public import DistinctAreas.Main.Corollaries

/-!
# Corollary 1.2, part (e)

For a metric with the property (1) the geodesic nets of bounded length, together with `V = 0`,
form a compact set that is homeomorphic to a compact set of real numbers of measure zero.
-/

@[expose] public section

open scoped ContDiff Topology
open MeasureTheory Set Filter

namespace DistinctAreas

variable {n : ℕ} {M : ClosedManifold n} {g : SymTensor n M}

/-- **Sard's theorem** for real functions on open subsets of `ℝ^q`: the critical values form a null
set. -/
theorem volume_critical_values {q : ℕ} {W : Set (EuclideanSpace ℝ (Fin q))} (hW : IsOpen W)
    {f : EuclideanSpace ℝ (Fin q) → ℝ} (hf : ContDiffOn ℝ ∞ f W) :
    volume {t : ℝ | ∃ x ∈ W, fderiv ℝ f x = 0 ∧ f x = t} = 0 := by
  have h0 := volume_sard_rough q (Prod.snd ⁻¹' W) (hW.preimage continuous_snd) (fun p => f p.2)
    (hf.comp contDiff_snd.contDiffOn fun p hp => hp) fun t => t
  refine measure_mono_null ?_ h0
  rintro t ⟨x, hx, hcrit, hval⟩
  have h1 : HasFDerivAt f (0 : EuclideanSpace ℝ (Fin q) →L[ℝ] ℝ) x := by
    rw [← hcrit]
    exact ((hf.contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have h2 : HasFDerivAt (fun p : ℝ × EuclideanSpace ℝ (Fin q) => f p.2)
      ((0 : EuclideanSpace ℝ (Fin q) →L[ℝ] ℝ) ∘L ContinuousLinearMap.snd ℝ ℝ _) (t, x) :=
    HasFDerivAt.comp (t, x) (f := Prod.snd) (g := f) h1 hasFDerivAt_snd
  refine ⟨differentiableAt_id, x, hx, fun y => ?_, hval, ?_⟩
  · rw [h2.fderiv]
    simp
  · rw [h2.fderiv, deriv_id'']
    simp

/-- For each fixed time the critical values of a chart form a null set. -/
theorem SmoothChart.volume_critical_slice (C : SmoothChart) (t : ℝ) :
    volume {v : ℝ | ∃ d, C.Represents t v d} = 0 := by
  have hW : IsOpen {x | (t, x) ∈ C.W} := C.isOpen.preimage (by fun_prop)
  have hι : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin C.q) => (t, x) :=
    contDiff_const.prodMk contDiff_id
  refine measure_mono_null ?_ (volume_critical_values hW (f := fun x => C.L (t, x))
    (C.smooth.comp hι.contDiffOn fun x hx => hx))
  rintro v ⟨d, x, hx, hval, hcrit, -⟩
  refine ⟨x, hx, ?_, hval⟩
  have h1 : HasFDerivAt C.L (fderiv ℝ C.L (t, x)) (t, x) :=
    ((C.smooth.contDiffAt (C.isOpen.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have h2 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin C.q) => (t, x))
      (ContinuousLinearMap.inr ℝ ℝ _) x := hasFDerivAt_prodMk_right t x
  have h3 : HasFDerivAt (fun x => C.L (t, x))
      (fderiv ℝ C.L (t, x) ∘L ContinuousLinearMap.inr ℝ ℝ _) x :=
    HasFDerivAt.comp x (f := fun x => (t, x)) (g := C.L) h1 h2
  rw [h3.fderiv]
  ext y
  simpa using hcrit y

/-- The path that stays at one tensor is smooth and has the time derivative zero. -/
theorem hasPathDeriv_const (g : SymTensor n M) :
    HasPathDeriv (fun _ : ℝ => g) fun _ => (0 : SymTensor n M) := by
  have h1 : ∀ k : SymTensor n M, IsSmoothPath fun _ : ℝ => k := fun k => by
    have h2 : IsSmoothPath fun t : ℝ => k + t • (0 : SymTensor n M) := isSmoothPath_line k 0
    simpa only [smul_zero, add_zero] using h2
  exact ⟨h1 g, h1 0, fun t p v w => hasDerivAt_const t (g.1 p v w)⟩

/-- **One net is one zero of one model:** countably many local models realize every element of
`S_1(g)`, for all metrics `g`, each by a single zero. -/
theorem exists_models_single_net (hN : StationaryNetworks) :
    ∃ A : ℕ → Model M, ∀ g ∈ Met n M, ∀ V ∈ stationaryClass g 1,
      ∃ (j : ℕ) (d : SymTensor n M → ℝ), (A j).Realizes g (V.real univ) d := by
  obtain ⟨A⟩ := nonempty_ambient M
  choose 𝓜 h𝓜 using fun T => exists_net_models A T
  obtain ⟨f, hf⟩ := exists_surjective_nat (NetType × ℕ)
  refine ⟨fun j => 𝓜 (f j).1 (f j).2, fun g hg V hV => ?_⟩
  obtain ⟨T, u, h0, hv, -⟩ := exists_critical_net hN A hg hV
  obtain ⟨j, hj⟩ := h𝓜 T g hg u h0
  obtain ⟨i, hi⟩ := hf (T, j)
  refine ⟨i, fun k => netForm (A.tensor k) u, ?_⟩
  beta_reduce
  rw [hi, hv]
  exact hj

/-- **The lengths of all geodesic nets** of a Riemannian metric form a set of measure zero. -/
theorem volume_net_lengths (hN : StationaryNetworks) (hg : g ∈ Met n M) :
    volume {l : ℝ | ∃ V ∈ stationaryClass g 1, V.real univ = l} = 0 := by
  obtain ⟨A, hA⟩ := exists_models_single_net (M := M) hN
  choose C hC using fun j => (A j).exists_countable_charts (hasPathDeriv_const g) continuous_const
  refine measure_mono_null ?_ (measure_iUnion_null fun p : ℕ × ℕ =>
    (C p.1 p.2).volume_critical_slice 0)
  rintro _ ⟨V, hV, rfl⟩
  obtain ⟨j, d, hdom, u, hu, hv, -⟩ := hA g hg V hV
  obtain ⟨l, hl⟩ := hC j 0 hdom hg u hu
  rw [hv] at hl
  exact mem_iUnion.2 ⟨(j, l), _, hl⟩

/-- The varifold zero is stationary. -/
theorem isStationary_zero_varifold (g : SymTensor n M) :
    IsStationary g (0 : Measure (Plane n M)) :=
  ⟨by simp, fun Φ _ _ => by simpa using hasDerivAt_const (0 : ℝ) (0 : ℝ)⟩

/-- The nets of length at most `I`, together with `V = 0`, are the stationary integral 1-varifolds
of mass at most `I`. -/
theorem netsUpTo_eq_stationary (g : SymTensor n M) (I : ℝ) :
    netsUpTo g I = {V : FiniteMeasure (Plane n M) | (V : Measure (Plane n M)).real univ ≤ I ∧
      IsIntegralVarifold 1 g (V : Measure (Plane n M)) ∧
        IsStationary g (V : Measure (Plane n M))} := by
  ext V
  simp only [netsUpTo, stationaryClass, ite_true, mem_ofPred_eq]
  refine and_congr_right fun _ => ⟨?_, fun h => ?_⟩
  · rintro (h | h)
    · rw [h]
      exact ⟨isIntegralVarifold_zero 1 g, isStationary_zero_varifold g⟩
    · exact h.2
  · by_cases h0 : (V : Measure (Plane n M)) = 0
    · exact Or.inl h0
    · exact Or.inr ⟨h0, h⟩

/-- The total mass is a continuous function of a finite measure. -/
theorem continuous_finiteMeasure_real_univ {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [OpensMeasurableSpace X] :
    Continuous fun V : FiniteMeasure X => (V : Measure X).real univ := by
  have h1 : (fun V : FiniteMeasure X => (V : Measure X).real univ) =
      fun V : FiniteMeasure X => (V.mass : ℝ) := by
    funext V
    rw [measureReal_def, ← FiniteMeasure.ennreal_mass, ENNReal.coe_toReal]
  rw [h1]
  exact NNReal.continuous_coe.comp FiniteMeasure.continuous_mass

/-- If the metric has the property (1), a net is determined by its length, and `V = 0` is the only
element of length zero. -/
theorem injOn_mass_netsUpTo (hn : 2 ≤ n) (hg : HasIndependentMasses g) (I : ℝ) :
    InjOn (fun V : FiniteMeasure (Plane n M) => (V : Measure (Plane n M)).real univ)
      (netsUpTo g I) := by
  rintro V ⟨-, hV⟩ W ⟨-, hW⟩ hVW
  have h1 : (V : Measure (Plane n M)) univ = (W : Measure (Plane n M)) univ :=
    (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 hVW
  refine Subtype.ext ?_
  change (V : Measure (Plane n M)) = (W : Measure (Plane n M))
  rcases hV with hV | hV
  · rw [hV, Measure.coe_zero, Pi.zero_apply] at h1
    rw [hV, Measure.measure_univ_eq_zero.1 h1.symm]
  rcases hW with hW | hW
  · rw [hW, Measure.coe_zero, Pi.zero_apply] at h1
    rw [hW, Measure.measure_univ_eq_zero.1 h1]
  exact eq_of_mass_eq hg ⟨1, le_rfl, by omega, hV⟩ ⟨1, le_rfl, by omega, hW⟩ h1

/-- **Corollary 1.2 (e).** Let `g` have the property (1). For every `I ≥ 0` the geodesic nets of
length at most `I`, together with `V = 0`, form a compact set, and it is homeomorphic to a compact
subset of `ℝ` of measure zero. -/
theorem netsUpTo_compact_null (hA : AllardCompactness) (hN : StationaryNetworks) (hn : 2 ≤ n)
    (hgM : g ∈ Met n M) (hg : HasIndependentMasses g) (I : ℝ) :
    IsCompact (netsUpTo g I) ∧
      ∃ C : Set ℝ, IsCompact C ∧ volume C = 0 ∧ Nonempty (netsUpTo g I ≃ₜ C) := by
  have hK : IsCompact (netsUpTo g I) := by
    rw [netsUpTo_eq_stationary]
    exact hA n M g hgM I
  have hc := continuous_finiteMeasure_real_univ (X := Plane n M)
  refine ⟨hK, _, hK.image hc, ?_, ?_⟩
  · refine measure_mono_null ?_ (measure_union_null (measure_singleton (0 : ℝ))
      (volume_net_lengths hN hgM))
    rintro _ ⟨V, ⟨-, hV⟩, rfl⟩
    rcases hV with hV | hV
    · refine Or.inl ?_
      simp [hV]
    · exact Or.inr ⟨_, hV, rfl⟩
  · have : CompactSpace (netsUpTo g I) := isCompact_iff_compactSpace.1 hK
    let e := Equiv.Set.imageOfInjOn _ _ (injOn_mass_netsUpTo hn hg I)
    have he : Continuous e := (hc.comp continuous_subtype_val).subtype_mk _
    exact ⟨he.homeoOfEquivCompactToT2⟩

end DistinctAreas
