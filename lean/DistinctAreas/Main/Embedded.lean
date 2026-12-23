/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Main.Corollaries
public import DistinctAreas.Minimal.Images
public import DistinctAreas.Tensor.Objects

/-!
# Corollary 1.2, part (b)

For a metric with the property (1) the areas of all connected closed embedded minimal
submanifolds, of all dimensions from `1` to `n - 1` together, are linearly independent over `ℚ`.
-/

@[expose] public section

open scoped Manifold ContDiff Topology
open MeasureTheory Set Filter

namespace DistinctAreas

variable {n m : ℕ} {M : ClosedManifold n} {g : SymTensor n M}

/-! ### An immersion in charts -/

/-- The map `f` in the chart of `S` at `p` and the chart of `M` at `q`. -/
noncomputable def chartRep {S : ClosedManifold m} (f : S → M) (p : S) (q : M) (y : Eu m) : Eu n :=
  chartAt (Eu n) q (f ((chartAt (Eu m) p).symm y))

/-- The map in the charts is smooth. -/
theorem contDiffAt_chartRep {S : ClosedManifold m} {f : S → M} (hf : ContMDiff (𝓡 m) (𝓡 n) ∞ f)
    (p : S) (q : M) {y : Eu m} (hy : y ∈ (chartAt (Eu m) p).target)
    (hq : f ((chartAt (Eu m) p).symm y) ∈ (chartAt (Eu n) q).source) :
    ContDiffAt ℝ ∞ (chartRep f p q) y := by
  have h0 : ContMDiffAt (𝓡 m) (𝓡 n) ∞ (f ∘ (chartAt (Eu m) p).symm) y :=
    hf.contMDiffAt.comp y (contMDiffAt_chart_symm S p hy)
  have h1 : ContMDiffAt (𝓡 m) (𝓡 n) ∞ (chartAt (Eu n) q ∘ (f ∘ (chartAt (Eu m) p).symm)) y :=
    (contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas q) hq).comp y h0
  exact contMDiffAt_iff_contDiffAt.1 h1

/-- The derivative of an immersion in the charts is injective. -/
theorem injective_fderiv_chartRep {S : ClosedManifold m} {f : S → M}
    (hf : ContMDiff (𝓡 m) (𝓡 n) ∞ f) (hi : ∀ x, Function.Injective (mfderiv (𝓡 m) (𝓡 n) f x))
    (p : S) (q : M) {y : Eu m} (hy : y ∈ (chartAt (Eu m) p).target)
    (hq : f ((chartAt (Eu m) p).symm y) ∈ (chartAt (Eu n) q).source) :
    Function.Injective (fderiv ℝ (chartRep f p q) y) := by
  set φ := chartAt (Eu m) p with hφ
  set ψ := chartAt (Eu n) q with hψ
  have h1 := contDiffAt_chartRep hf p q hy hq
  have h2 : f ∘ φ.symm =ᶠ[𝓝 y] ψ.symm ∘ chartRep f p q := by
    have h3 : ContinuousAt (f ∘ φ.symm) y :=
      (hf.contMDiffAt.comp y (contMDiffAt_chart_symm S p hy)).continuousAt
    filter_upwards [h3.preimage_mem_nhds (ψ.open_source.mem_nhds hq)] with z hz
    exact (ψ.left_inv hz).symm
  have h4 := injective_mfderiv_chart hf hi p hy
  have h5 : ∀ v : Eu m, (mfderiv (𝓡 m) (𝓡 n) (f ∘ φ.symm) y v : Eu n) =
      chartD q (chartRep f p q y) (fderiv ℝ (chartRep f p q) y v) := by
    intro v
    have h6 : (mfderiv (𝓡 m) (𝓡 n) (f ∘ φ.symm) y v : Eu n) =
        mfderiv (𝓡 m) (𝓡 n) (ψ.symm ∘ chartRep f p q) y v :=
      congrArg (fun L : Eu m →L[ℝ] Eu n => L v) (h2.mfderiv_eq (I := 𝓡 m) (I' := 𝓡 n))
    rw [h6, mfderiv_comp y ((contMDiffAt_chart_symm M q (ψ.map_source hq)).mdifferentiableAt
      (by simp)) (h1.contMDiffAt.mdifferentiableAt (by simp))]
    exact congrArg (fun L : Eu m →L[ℝ] Eu n => chartD q (chartRep f p q y) (L v))
      (mfderiv_eu (h1.differentiableAt (by simp)))
  intro v w hvw
  refine h4 ?_
  change (mfderiv (𝓡 m) (𝓡 n) (f ∘ φ.symm) y v : Eu n) = mfderiv (𝓡 m) (𝓡 n) (f ∘ φ.symm) y w
  rw [h5, h5, hvw]

/-- The metric in a chart is a smooth field of scalar products. -/
theorem metric_in_chart (hg : g ∈ Met n M) (q : M) :
    ContDiffOn ℝ ∞ (SymTensor.coord g q) (chartAt (Eu n) q).target ∧
      (∀ z ∈ (chartAt (Eu n) q).target, ∀ v w,
        SymTensor.coord g q z v w = SymTensor.coord g q z w v) ∧
      ∀ z ∈ (chartAt (Eu n) q).target, ∀ v, v ≠ 0 → 0 < SymTensor.coord g q z v v := by
  refine ⟨isRep_symTensor.smooth g q, fun z _ v w => ?_, fun z hz v hv => ?_⟩
  · rw [coord_eq, pull_apply, pull_apply, form_symm]
  · rw [coord_eq, pull_apply]
    exact hg _ _ fun h0 => hv (chartD_injective q hz (h0.trans (map_zero _).symm))

/-- For a closed minimal immersion `f` the points near the coordinates of `p` lie in the domain of
the map that represents `f` in the charts. -/
theorem eventually_chartRep (hg : g ∈ Met n M) {S : ClosedManifold m} {f : S → M}
    (hf : IsMinimalImmersion g S f) (p : S) (q : M) (hq : f p ∈ (chartAt (Eu n) q).source) :
    ∀ᶠ y in 𝓝 (chartAt (Eu m) p p), y ∈ (chartAt (Eu m) p).target ∧
      f ((chartAt (Eu m) p).symm y) ∈ (chartAt (Eu n) q).source := by
  have _ := hg -- the proof does not need that `g` is positive definite
  have h1 : (chartAt (Eu m) p).target ∈ 𝓝 (chartAt (Eu m) p p) :=
    (chartAt (Eu m) p).open_target.mem_nhds (mem_chart_target _ p)
  have h2 : ContinuousAt (fun y => f ((chartAt (Eu m) p).symm y)) (chartAt (Eu m) p p) :=
    hf.smooth.continuous.continuousAt.comp
      ((chartAt (Eu m) p).continuousAt_symm (mem_chart_target _ p))
  refine inter_mem h1 (h2.preimage_mem_nhds ((chartAt (Eu n) q).open_source.mem_nhds ?_))
  rw [(chartAt (Eu m) p).left_inv (mem_chart_source _ p)]
  exact hq

/-! ### Two minimal submanifolds that share a piece -/

/-- **Two minimal submanifolds that share a piece agree near it.** Let `f` and `f'` be closed
minimal immersions of the same dimension, `f'` injective, and let `x` be in the closure of the
interior of `f⁻¹ (f' (S'))`. Then `f` maps a neighbourhood of `x` into `f' (S')`, and if
`f' x' = f x`, then `f'` maps a neighbourhood of `x'` into `f (S)`. -/
theorem images_agree_near (hg : g ∈ Met n M) {S S' : ClosedManifold m} {f : S → M} {f' : S' → M}
    (hf : IsMinimalImmersion g S f) (hf' : IsMinimalImmersion g S' f')
    (hinj : Function.Injective f') {x : S} (hx : x ∈ closure (interior (f ⁻¹' range f'))) :
    f ⁻¹' range f' ∈ 𝓝 x ∧ ∀ x', f' x' = f x → f' ⁻¹' range f ∈ 𝓝 x' := by
  have hcl : IsClosed (f ⁻¹' range f') :=
    (isCompact_range hf'.smooth.continuous).isClosed.preimage hf.smooth.continuous
  obtain ⟨x₁, hx₁⟩ : f x ∈ range f' := closure_minimal interior_subset hcl hx
  set q := f x with hq
  set φ := chartAt (Eu m) x with hφ
  set φ' := chartAt (Eu m) x₁ with hφ'
  set ψ := chartAt (Eu n) q with hψ
  have hqs : f x ∈ ψ.source := mem_chart_source _ q
  have hqs' : f' x₁ ∈ ψ.source := by rw [hx₁]; exact hqs
  have hxs : x ∈ φ.source := mem_chart_source _ x
  have hxs' : x₁ ∈ φ'.source := mem_chart_source _ x₁
  obtain ⟨hb, hbs, hbp⟩ := metric_in_chart hg q
  have e1 := eventually_chartRep hg hf x q hqs
  have e2 := eventually_chartRep hg hf' x₁ q hqs'
  have hrep : ∀ z ∈ φ.source, chartRep f x q (φ z) = ψ (f z) := fun z hz => by
    simp only [chartRep, ← hφ, φ.left_inv hz, ← hψ]
  have hrep' : ∀ z ∈ φ'.source, chartRep f' x₁ q (φ' z) = ψ (f' z) := fun z hz => by
    simp only [chartRep, ← hφ', φ'.left_inv hz, ← hψ]
  have h1 := images_agree_of_minimal ψ.open_target hb hbs hbp (F := chartRep f x q)
    (G := chartRep f' x₁ q) (x₀ := φ x) (y₀ := φ' x₁)
    (e1.mono fun y hy => ⟨contDiffAt_chartRep hf.smooth x q hy.1 hy.2, ψ.map_source hy.2,
      isMinimalAt_chart hg hf x q hy.1 hy.2⟩)
    (e2.mono fun y hy => ⟨contDiffAt_chartRep hf'.smooth x₁ q hy.1 hy.2, ψ.map_source hy.2,
      isMinimalAt_chart hg hf' x₁ q hy.1 hy.2⟩)
    (injective_fderiv_chartRep hf.smooth hf.immersion x q e1.self_of_nhds.1 e1.self_of_nhds.2)
    (injective_fderiv_chartRep hf'.smooth hf'.immersion x₁ q e2.self_of_nhds.1 e2.self_of_nhds.2)
    (by rw [hrep x hxs, hrep' x₁ hxs', hx₁]) (by
      intro N hN N' hN'
      -- points of the image of `f'` near `f x` come from points near `x₁`
      set W : Set S' := interior (φ'.source ∩ φ' ⁻¹' N') with hW
      have hxW : x₁ ∈ W := mem_interior_iff_mem_nhds.2
        (inter_mem (φ'.open_source.mem_nhds hxs') ((φ'.continuousAt hxs').preimage_mem_nhds hN'))
      have hV : IsOpen (f' '' Wᶜ)ᶜ :=
        ((isOpen_interior.isClosed_compl.isCompact.image
          hf'.smooth.continuous).isClosed).isOpen_compl
      have hxV : f x ∈ (f' '' Wᶜ)ᶜ := by
        rintro ⟨z, hz, hzx⟩
        exact hz (by rwa [hinj (hzx.trans hx₁.symm)])
      set A : Set S :=
        interior (f ⁻¹' range f') ∩ (f ⁻¹' (f' '' Wᶜ)ᶜ ∩ (φ.source ∩ φ ⁻¹' interior N)) with hA
      have hφo : IsOpen (φ.source ∩ φ ⁻¹' interior N) :=
        φ.isOpen_inter_preimage isOpen_interior
      have hB : IsOpen (f ⁻¹' (f' '' Wᶜ)ᶜ ∩ (φ.source ∩ φ ⁻¹' interior N)) :=
        (hV.preimage hf.smooth.continuous).inter hφo
      have hAne : A.Nonempty := by
        rw [hA, inter_comm]
        exact mem_closure_iff.1 hx _ hB ⟨hxV, hxs, mem_interior_iff_mem_nhds.2 hN⟩
      have hAo : IsOpen A := isOpen_interior.inter hB
      refine ⟨φ '' A, ?_, φ.isOpen_image_of_subset_source hAo fun z hz => hz.2.2.1,
        hAne.image _, ?_⟩
      · rintro _ ⟨z, hz, rfl⟩
        exact interior_subset hz.2.2.2
      · rintro _ ⟨z, hz, rfl⟩
        have h5 : z ∈ f ⁻¹' range f' := interior_subset hz.1
        obtain ⟨z', hz'⟩ := h5
        have h2 : z' ∈ W := by
          by_contra h3
          exact hz.2.1 ⟨z', h3, hz'⟩
        have h4 := interior_subset h2
        exact ⟨φ' z', h4.2, by rw [hrep' z' h4.1, hrep z hz.2.2.1, hz']⟩)
  constructor
  · have h2 := (φ.continuousAt hxs).eventually (h1.1 _ e2)
    have h3 : ∀ᶠ z in 𝓝 x, f z ∈ ψ.source :=
      hf.smooth.continuous.continuousAt.eventually_mem (ψ.open_source.mem_nhds hqs)
    filter_upwards [h2, h3, φ.open_source.mem_nhds hxs] with z h4 h5 h6
    obtain ⟨y, hy, hyz⟩ := h4
    rw [hrep z h6] at hyz
    exact ⟨φ'.symm y, ψ.injOn hy.2 h5 hyz⟩
  · intro x' hx'
    obtain rfl : x' = x₁ := hinj (hx'.trans hx₁.symm)
    have h2 := (φ'.continuousAt hxs').eventually (h1.2 _ e1)
    have h3 : ∀ᶠ z in 𝓝 x', f' z ∈ ψ.source :=
      hf'.smooth.continuous.continuousAt.eventually_mem (ψ.open_source.mem_nhds hqs')
    filter_upwards [h2, h3, φ'.open_source.mem_nhds hxs'] with z h4 h5 h6
    obtain ⟨y, hy, hyz⟩ := h4
    rw [hrep' z h6] at hyz
    exact ⟨φ.symm y, ψ.injOn hy.2 h5 hyz⟩

/-- If an open piece of `f (S)` lies in `f' (S')`, then all of `f (S)` does, and an open piece of
`f' (S')` lies in `f (S)`. -/
theorem range_subset_of_interior (hg : g ∈ Met n M) {S S' : ClosedManifold m} [ConnectedSpace S]
    {f : S → M} {f' : S' → M} (hf : IsMinimalImmersion g S f) (hf' : IsMinimalImmersion g S' f')
    (hi' : Function.Injective f') (hne : (interior (f ⁻¹' range f')).Nonempty) :
    range f ⊆ range f' ∧ (interior (f' ⁻¹' range f)).Nonempty := by
  have h1 : IsClosed (interior (f ⁻¹' range f')) := isClosed_of_closure_subset fun x hx =>
    mem_interior_iff_mem_nhds.2 (images_agree_near hg hf hf' hi' hx).1
  have h2 : interior (f ⁻¹' range f') = univ := IsClopen.eq_univ ⟨h1, isOpen_interior⟩ hne
  constructor
  · rintro _ ⟨x, rfl⟩
    have h3 : x ∈ interior (f ⁻¹' range f') := by rw [h2]; exact mem_univ x
    have h4 : x ∈ f ⁻¹' range f' := interior_subset h3
    exact h4
  · obtain ⟨x, hx⟩ := hne
    have h3 : x ∈ f ⁻¹' range f' := interior_subset hx
    obtain ⟨x', hx'⟩ := h3
    exact ⟨x', mem_interior_iff_mem_nhds.2
      ((images_agree_near hg hf hf' hi' (subset_closure hx)).2 x' hx')⟩

/-- **Two different connected closed embedded minimal submanifolds of the same dimension** meet in a
set without interior points. -/
theorem interior_preimage_eq_empty (hg : g ∈ Met n M) {m m' : ℕ} (hm : m = m')
    {S : ClosedManifold m} {S' : ClosedManifold m'} (hS : ConnectedSpace S)
    (hS' : ConnectedSpace S') {f : S → M} {f' : S' → M} (hf : IsMinimalImmersion g S f)
    (hf' : IsMinimalImmersion g S' f') (hi : Function.Injective f) (hi' : Function.Injective f')
    (hne : range f ≠ range f') : interior (f ⁻¹' range f') = ∅ := by
  subst hm
  by_contra h0
  obtain ⟨h1, h2⟩ := range_subset_of_interior hg hf hf' hi' (nonempty_iff_ne_empty.2 h0)
  exact hne (h1.antisymm (range_subset_of_interior hg hf' hf hi h2).1)

/-! ### The areas -/

/-- Nonempty open sets have positive area for an immersion. -/
theorem immersion_area_ne_zero (hg : g ∈ Met n M) {S : ClosedManifold m} {f : S → M}
    (hf : ContMDiff (𝓡 m) (𝓡 n) ∞ f) (hi : ∀ x, Function.Injective (mfderiv (𝓡 m) (𝓡 n) f x))
    {O : Set S} (hO : IsOpen O) (hne : O.Nonempty) : areaMeasure g S f O ≠ 0 := by
  obtain ⟨p, hp⟩ := hne
  set φ := chartAt (Eu m) p with hφ
  have hU : IsOpen (φ.source ∩ O) := φ.open_source.inter hO
  have himg : IsOpen (φ '' (φ.source ∩ O)) :=
    φ.isOpen_image_of_subset_source hU inter_subset_left
  have hsub : φ '' (φ.source ∩ O) ⊆ φ.target := by
    rintro _ ⟨z, hz, rfl⟩
    exact φ.map_source hz.1
  intro h0
  have h1 : areaMeasure g S f (φ.source ∩ O) = 0 := measure_mono_null inter_subset_right h0
  rw [isAreaMeasure_areaMeasure g S hf p _ hU.measurableSet inter_subset_left] at h1
  have hmeas : AEMeasurable (fun y => ENNReal.ofReal (areaDensity g (f ∘ φ.symm) y))
      (volume.restrict (φ '' (φ.source ∩ O))) :=
    (((continuousOn_areaDensity_chart g S hf p).mono hsub).aemeasurable
      himg.measurableSet).ennreal_ofReal
  rw [lintegral_eq_zero_iff' hmeas, EventuallyEq, ae_restrict_iff' himg.measurableSet] at h1
  have h2 : volume (φ '' (φ.source ∩ O)) = 0 := by
    refine measure_mono_null (fun y hy => ?_) (ae_iff.1 h1)
    simp only [mem_ofPred_eq, Classical.not_imp]
    exact ⟨hy, (ENNReal.ofReal_pos.2
      (areaDensity_pos hg (injective_mfderiv_chart hf hi p (hsub hy)))).ne'⟩
  exact (himg.measure_pos volume ⟨φ p, p, ⟨mem_chart_source _ p, hp⟩, rfl⟩).ne' h2

/-- The weight of an immersed varifold. -/
theorem immersedVarifold_real_pt {S : ClosedManifold m} {f : S → M}
    (hf : ContMDiff (𝓡 m) (𝓡 n) ∞ f) (hi : ∀ x, Function.Injective (mfderiv (𝓡 m) (𝓡 n) f x))
    {B : Set M} (hB : MeasurableSet B) :
    (immersedVarifold g S f).real {P | P.pt ∈ B} = (areaMeasure g S f).real (f ⁻¹' B) := by
  have h1 := Measure.map_apply (μ := areaMeasure g S f) (measurable_tangentPlane hf hi)
    (continuous_plane_pt.measurable hB)
  exact congrArg ENNReal.toReal h1

/-- **Corollary 1.2 (b) for finitely many submanifolds.** Let `g` have the property (1). A
rational linear relation between the areas of finitely many different connected closed embedded
minimal submanifolds of dimensions `1 ≤ m ≤ n - 1` has only the coefficients zero. -/
theorem coeff_eq_zero_of_areas (hgM : g ∈ Met n M) (hg : HasIndependentMasses g) {N : ℕ}
    (m : Fin N → ℕ) (hm : ∀ a, 1 ≤ m a ∧ m a ≤ n - 1) (S : ∀ a, ClosedManifold (m a))
    (hS : ∀ a, ConnectedSpace (S a)) (f : ∀ a, S a → M) (hf : ∀ a, IsMinimalImmersion g (S a) (f a))
    (hi : ∀ a, Function.Injective (f a)) (hne : Function.Injective fun a => range (f a))
    (c : Fin N → ℚ) (h0 : ∑ a, (c a : ℝ) * (areaMeasure g (S a) (f a)).real univ = 0) (a : Fin N) :
    c a = 0 := by
  -- the relation between the varifolds
  have hrel := hg N (fun a => immersedVarifold g (S a) (f a)) c
    (fun a => ⟨m a, (hm a).1, (hm a).2, immersedVarifold_mem hgM (hf a)⟩)
    (by simpa only [immersedVarifold_real_univ (hf _).smooth (hf _).immersion] using h0)
  -- an open piece of `Σ_a` that does not meet the other submanifolds of the same dimension
  set J : Set (Fin N) := {b | b ≠ a ∧ m b = m a} with hJ
  set O : Set (S a) := ⋂ b ∈ J, (f a ⁻¹' range (f b))ᶜ with hO
  have hclosed : ∀ b, IsClosed (f a ⁻¹' range (f b)) := fun b =>
    (isCompact_range (hf b).smooth.continuous).isClosed.preimage (hf a).smooth.continuous
  have hOo : IsOpen O := (toFinite J).isOpen_biInter fun b _ => (hclosed b).isOpen_compl
  have hOd : Dense O := by
    refine dense_biInter_of_isOpen (fun b _ => (hclosed b).isOpen_compl) (toFinite J).countable
      fun b hb => ?_
    rw [← interior_eq_empty_iff_dense_compl]
    exact interior_preimage_eq_empty hgM hb.2.symm (hS a) (hS b) (hf a) (hf b) (hi a) (hi b)
      fun h => hb.1 (hne h).symm
  have hOne : O.Nonempty := hOd.nonempty
  have himg : MeasurableSet (f a '' O) := by
    have h1 : f a '' O = range (f a) \ ⋃ b ∈ J, range (f b) := by
      ext z
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨mem_range_self x, fun hz => ?_⟩
        obtain ⟨b, hb, hbz⟩ := mem_iUnion₂.1 hz
        exact mem_iInter₂.1 hx b hb hbz
      · rintro ⟨⟨x, rfl⟩, hz⟩
        exact ⟨x, mem_iInter₂.2 fun b hb hbx => hz (mem_iUnion₂.2 ⟨b, hb, hbx⟩), rfl⟩
    rw [h1]
    exact (isCompact_range (hf a).smooth.continuous).isClosed.measurableSet.diff
      ((toFinite J).measurableSet_biUnion fun b _ =>
        (isCompact_range (hf b).smooth.continuous).isClosed.measurableSet)
  -- only planes of dimension `m a` over this piece
  obtain ⟨B, hB, hBV⟩ := integralVarifold_borel_dimension_slice
    (fun b => immersedVarifold g (S b) (f b)) m
    (fun b => isIntegralVarifold_immersedVarifold g (hf b).smooth (hf b).immersion)
    {P | P.pt ∈ f a '' O} (continuous_plane_pt.measurable himg) (m a)
  have h1 := hrel {P | P.pt ∈ B} (continuous_plane_pt.measurable hB)
  simp only [hBV] at h1
  rw [Finset.sum_eq_single a] at h1
  · rw [ite_eq_left rfl, immersedVarifold_real_pt (hf a).smooth (hf a).immersion himg,
      (hi a).preimage_image] at h1
    have h2 : (areaMeasure g (S a) (f a)).real O ≠ 0 := by
      rw [measureReal_def, ENNReal.toReal_ne_zero]
      exact ⟨immersion_area_ne_zero hgM (hf a).smooth (hf a).immersion hOo hOne,
        measure_ne_top_of_subset (subset_univ _) (areaMeasure_univ_ne_top g (S a) (hf a).smooth)⟩
    exact_mod_cast (mul_eq_zero.1 h1).resolve_right h2
  · intro b _ hba
    split_ifs with hmb
    · have h2 : f b ⁻¹' (f a '' O) = ∅ := by
        refine eq_empty_of_forall_notMem ?_
        rintro z ⟨x, hx, hxz⟩
        exact mem_iInter₂.1 hx b ⟨hba, hmb⟩ ⟨z, hxz.symm⟩
      rw [immersedVarifold_real_pt (hf b).smooth (hf b).immersion himg, h2, measureReal_empty,
        mul_zero]
    · rw [mul_zero]
  · intro ha
    exact absurd (Finset.mem_univ a) ha

/-- **Corollary 1.2 (b).** Let `g` have the property (1). The areas of connected closed embedded
minimal submanifolds of dimensions `1 ≤ m ≤ n - 1` are linearly independent over `ℚ`. The family is
arbitrary: `Σ_a` is the image of an injective minimal immersion `f a` of a connected closed manifold
`S a` of dimension `m a`, and different indices belong to different subsets `Σ_a` of `M`. -/
theorem linearIndependent_areas (hgM : g ∈ Met n M) (hg : HasIndependentMasses g) {ι : Type*}
    (m : ι → ℕ) (hm : ∀ a, 1 ≤ m a ∧ m a ≤ n - 1) (S : ∀ a, ClosedManifold (m a))
    (hS : ∀ a, ConnectedSpace (S a)) (f : ∀ a, S a → M) (hf : ∀ a, IsMinimalImmersion g (S a) (f a))
    (hi : ∀ a, Function.Injective (f a)) (hne : Function.Injective fun a => range (f a)) :
    LinearIndependent ℚ fun a => (areaMeasure g (S a) (f a)).real univ := by
  rw [linearIndependent_iff']
  intro s c h0 a ha
  let e := s.equivFin.symm
  have h1 := coeff_eq_zero_of_areas hgM hg (fun j => m (e j)) (fun j => hm _) (fun j => S (e j))
    (fun j => hS _) (fun j => f (e j)) (fun j => hf _) (fun j => hi _)
    (fun j k hjk => e.injective (Subtype.ext (hne hjk))) (fun j => c (e j)) (by
      rw [← h0, ← Finset.sum_coe_sort s, ← e.sum_comp]
      exact Finset.sum_congr rfl fun j _ => (Rat.smul_def _ _).symm) (s.equivFin ⟨a, ha⟩)
  simpa [e] using h1

/-- Corollary 1.2 (b) in short form. -/
theorem HasIndependentMasses.hasIndependentAreas (hgM : g ∈ Met n M)
    (hg : HasIndependentMasses g) : HasIndependentAreas g := fun _ m S f h hne =>
  linearIndependent_areas hgM hg m (fun a => ⟨(h a).1, (h a).2.1⟩) S (fun a => (h a).2.2.1) f
    (fun a => (h a).2.2.2.1) (fun a => (h a).2.2.2.2) hne

/-- **The main sentence of the abstract** follows from Theorem 1.1 and Corollary 1.2 (b). -/
theorem abstractClaim_of_theoremMain (h : TheoremMain) : AbstractClaim := by
  intro n M hn hconn
  obtain ⟨h1, h2, -⟩ := h n M hn hconn
  exact ⟨mem_of_superset h1 fun g hg => HasIndependentMasses.hasIndependentAreas g.2 hg,
    {g | g ∈ Met n M ∧ ¬ HasIndependentMasses g},
    fun g hg => ⟨hg.1, fun h3 => hg.2 (h3.hasIndependentAreas hg.1)⟩, h2⟩

end DistinctAreas
