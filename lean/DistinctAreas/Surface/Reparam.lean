/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Surface.Frame
public import DistinctAreas.Geometry.AreaVarifold
public import DistinctAreas.Geometry.AmbientPos

/-!
# Reparametrization of minimal immersions, and jets of smooth families

The area of an immersion does not change under a diffeomorphism of the source, and a minimal
immersion remains minimal. We also show that the maps of a smooth family are immersions for small
times, and that a smooth family of functions that vanishes at the time `0` tends to zero in the
space of jets.
-/

@[expose] public section

open scoped Manifold ContDiff Topology
open MeasureTheory Set Filter

namespace DistinctAreas

variable {m n : ℕ} {M : ClosedManifold n}

section Immersions

/-- The maps of a smooth family are immersions for small times if the first one is an immersion. -/
theorem eventually_immersion {T : ClosedManifold m} {F : ℝ × T → M}
    (hF : ContMDiff (𝓘(ℝ).prod (𝓡 m)) (𝓡 n) ∞ F)
    (hi : ∀ y, Function.Injective (mfderiv (𝓡 m) (𝓡 n) (fun y => F (0, y)) y)) :
    ∀ᶠ s in 𝓝 (0 : ℝ), ∀ y ∈ (univ : Set T),
      Function.Injective (mfderiv (𝓡 m) (𝓡 n) (fun y => F (s, y)) y) := by
  obtain ⟨A⟩ := nonempty_ambient M
  let h : ℝ × T → Eu A.N := fun p => A.e.1 (F p)
  have hh : ContMDiff (𝓘(ℝ).prod (𝓡 m)) (𝓡 A.N) ∞ h := A.e.2.1.comp hF
  have hFs : ∀ s, ContMDiff (𝓡 m) (𝓡 n) ∞ fun y => F (s, y) := fun s =>
    hF.comp (contMDiff_const.prodMk contMDiff_id)
  have hhs : ∀ s, ContMDiff (𝓡 m) (𝓡 A.N) ∞ fun y => h (s, y) := fun s =>
    A.e.2.1.comp (hFs s)
  have hder : ∀ s y v, mfderiv (𝓡 m) (𝓡 A.N) (fun y => h (s, y)) y v =
      mfderiv (𝓡 n) (𝓡 A.N) A.e.1 (F (s, y)) (mfderiv (𝓡 m) (𝓡 n) (fun y => F (s, y)) y v) :=
    fun s y v => mfderiv_comp_apply y (A.e.2.1.mdifferentiableAt (by simp))
      ((hFs s).mdifferentiableAt (by simp)) v
  refine isCompact_univ.eventually_forall_of_forall_eventually fun y₀ _ => ?_
  let φ := chartAt (Eu m) y₀
  let k : ℝ × Eu m → Eu A.N := fun z => h (z.1, φ.symm z.2)
  have hk : ContDiffOn ℝ ∞ k (univ ×ˢ φ.target) := (contMDiff_prod_iff h).1 hh y₀
  have hopen : IsOpen ((univ : Set ℝ) ×ˢ φ.target) := isOpen_univ.prod φ.open_target
  let L : ℝ × Eu m → Eu m →L[ℝ] Eu A.N := fun z => fderiv ℝ k z ∘L .inr ℝ ℝ (Eu m)
  have hL : ContinuousOn L (univ ×ˢ φ.target) :=
    (hk.continuousOn_fderiv_of_isOpen hopen (by simp)).clm_comp continuousOn_const
  have hLk : ∀ s, ∀ y ∈ φ.source, ∃ T' : TangentSpace (𝓡 m) y →L[ℝ] Eu m, Function.Bijective T' ∧
      ∀ v, mfderiv (𝓡 m) (𝓡 A.N) (fun y => h (s, y)) y v = L (s, φ y) (T' v) := by
    intro s y hy
    obtain ⟨T', hT', hT''⟩ := mfderiv_eq_chart T (hhs s) y₀ hy
    refine ⟨T', hT', fun v => (hT'' v).trans ?_⟩
    have h1 : HasFDerivAt ((fun y => h (s, y)) ∘ φ.symm) (L (s, φ y)) (φ y) :=
      (((hk.contDiffAt (hopen.mem_nhds ⟨mem_univ s, φ.map_source hy⟩)).differentiableAt
        (by simp)).hasFDerivAt).comp (φ y) (hasFDerivAt_prodMk_right s (φ y))
    exact DFunLike.congr_fun h1.fderiv _
  have hy₀ : y₀ ∈ φ.source := mem_chart_source _ y₀
  have h0 : Function.Injective (L (0, φ y₀)) := by
    obtain ⟨T', hT', hT''⟩ := hLk 0 y₀ hy₀
    intro v w hvw
    obtain ⟨v, rfl⟩ := hT'.2 v
    obtain ⟨w, rfl⟩ := hT'.2 w
    rw [← hT'', ← hT'', hder, hder] at hvw
    rw [hi y₀ (A.e.2.2.2 _ hvw)]
  have h1 : ∀ᶠ z in 𝓝 ((0 : ℝ), φ y₀), Function.Injective (L z) :=
    (hL.continuousAt (hopen.mem_nhds ⟨mem_univ _, φ.map_source hy₀⟩)).eventually
      (ContinuousLinearMap.isOpen_injective.mem_nhds h0)
  have h2 : Tendsto (fun z : ℝ × T => (z.1, φ z.2)) (𝓝 (0, y₀)) (𝓝 (0, φ y₀)) :=
    continuousAt_fst.prodMk ((φ.continuousAt hy₀).comp continuousAt_snd)
  have h3 : ∀ᶠ z : ℝ × T in 𝓝 (0, y₀), z.2 ∈ φ.source :=
    continuousAt_snd.eventually (φ.open_source.mem_nhds hy₀)
  filter_upwards [h2.eventually h1, h3] with z hz1 hz2
  obtain ⟨T', hT', hT''⟩ := hLk z.1 z.2 hz2
  intro v w hvw
  refine hT'.1 (hz1 ?_)
  rw [← hT'', ← hT'', hder, hder, hvw]

/-- The mass of the varifold of an immersion is the area. -/
theorem immersedVarifold_univ (g : SymTensor n M) {S : ClosedManifold m} {f : S → M}
    (hf : ContMDiff (𝓡 m) (𝓡 n) ∞ f) (hi : ∀ x, Function.Injective (mfderiv (𝓡 m) (𝓡 n) f x)) :
    immersedVarifold g S f univ = areaMeasure g S f univ := by
  rw [immersedVarifold, Measure.map_apply (measurable_tangentPlane hf hi) MeasurableSet.univ,
    preimage_univ]

/-- The derivative of a diffeomorphism is injective. -/
theorem injective_mfderiv_diffeo {S T : ClosedManifold m} (ψ : S ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ T) (x : S) :
    Function.Injective (mfderiv (𝓡 m) (𝓡 m) ψ x) := by
  rw [← ψ.mfderivToContinuousLinearEquiv_coe (by simp)]
  exact (ψ.mfderivToContinuousLinearEquiv (by simp) x).injective

/-- The area of an immersion does not change under a diffeomorphism of the source. -/
theorem areaMeasure_comp_univ (g : SymTensor n M) {S T : ClosedManifold m} {f : T → M}
    (hf : ContMDiff (𝓡 m) (𝓡 n) ∞ f) (hi : ∀ x, Function.Injective (mfderiv (𝓡 m) (𝓡 n) f x))
    (ψ : S ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ T) :
    areaMeasure g S (f ∘ ψ) univ = areaMeasure g T f univ := by
  have h1 : ∀ x, Function.Injective (mfderiv (𝓡 m) (𝓡 n) (f ∘ ψ) x) := by
    intro x
    rw [mfderiv_comp x (hf.mdifferentiableAt (by simp)) (ψ.contMDiff.mdifferentiableAt (by simp))]
    exact (hi _).comp (injective_mfderiv_diffeo ψ x)
  rw [← immersedVarifold_univ g (hf.comp ψ.contMDiff) h1, immersedVarifold_comp g hf hi ψ,
    immersedVarifold_univ g hf hi]

end Immersions

/-- The composition of a minimal immersion and a diffeomorphism is a minimal immersion. -/
theorem IsMinimalImmersion.comp_diffeo {g : SymTensor n M} {S T : ClosedManifold m} {f : T → M}
    (hf : IsMinimalImmersion g T f) (ψ : S ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ T) :
    IsMinimalImmersion g S (f ∘ ψ) := by
  refine ⟨hf.smooth.comp ψ.contMDiff, fun x => ?_, fun G hG hG0 => ?_⟩
  · rw [mfderiv_comp x (hf.smooth.mdifferentiableAt (by simp))
      (ψ.contMDiff.mdifferentiableAt (by simp))]
    exact (hf.immersion _).comp (injective_mfderiv_diffeo ψ x)
  · let F : ℝ × T → M := fun p => G (p.1, ψ.symm p.2)
    have hF : ContMDiff (𝓘(ℝ).prod (𝓡 m)) (𝓡 n) ∞ F :=
      hG.comp (contMDiff_fst.prodMk (ψ.symm.contMDiff.comp contMDiff_snd))
    have hF0 : ∀ y, F (0, y) = f y := fun y => by simp [F, hG0]
    have hi : ∀ y, Function.Injective (mfderiv (𝓡 m) (𝓡 n) (fun y => F (0, y)) y) := by
      rw [show (fun y => F (0, y)) = f from funext hF0]
      exact hf.immersion
    refine (hf.critical F hF hF0).congr_of_eventuallyEq ?_
    filter_upwards [eventually_immersion hF hi] with s hs
    have h1 : (fun x => G (s, x)) = (fun y => F (s, y)) ∘ ψ := by
      funext x
      simp [F]
    have h2 := areaMeasure_comp_univ g (f := fun y => F (s, y))
      (hF.comp (contMDiff_const.prodMk contMDiff_id)) (fun y => hs y (mem_univ y)) ψ
    simp only [Measure.real]
    rw [h1, h2]

section Jets

namespace Ambient

variable {S : ClosedManifold m} (B : Ambient S) {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The derivatives in the directions `e_a` of a family of functions. -/
noncomputable def famD (Φ : ℝ × S → W) (p : ℝ × S) : Fin B.N → W :=
  B.D (fun x => Φ (p.1, x)) p.2

/-- The extension of a smooth family of functions to the neighbourhood of `S` is smooth. -/
theorem contDiffOn_family {ε : ℝ} {Φ : ℝ × S → W}
    (hΦ : ContMDiffOn (𝓘(ℝ).prod (𝓡 m)) 𝓘(ℝ, W) ∞ Φ (Ioo (-ε) ε ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun q : ℝ × Eu B.N => Φ (q.1, B.ρ q.2)) (Ioo (-ε) ε ×ˢ B.O) := by
  have h1 : ContMDiffOn 𝓘(ℝ, ℝ × Eu B.N) (𝓘(ℝ).prod (𝓡 m)) ∞
      (fun q : ℝ × Eu B.N => (q.1, B.ρ q.2)) (Ioo (-ε) ε ×ˢ B.O) :=
    contDiff_fst.contMDiff.contMDiffOn.prodMk
      (B.smooth.comp contDiff_snd.contMDiff.contMDiffOn fun q hq => hq.2)
  exact contMDiffOn_iff_contDiffOn.1 (hΦ.comp h1 fun q hq => ⟨hq.1, mem_univ _⟩)

private theorem mem_O (x : S) : B.e.1 x ∈ B.O := B.subset_O (B.range_subset (mem_range_self x))

/-- The derivatives of a smooth family of functions form a smooth family. -/
theorem contMDiffOn_famD {ε : ℝ} {Φ : ℝ × S → W}
    (hΦ : ContMDiffOn (𝓘(ℝ).prod (𝓡 m)) 𝓘(ℝ, W) ∞ Φ (Ioo (-ε) ε ×ˢ univ)) :
    ContMDiffOn (𝓘(ℝ).prod (𝓡 m)) 𝓘(ℝ, Fin B.N → W) ∞ (B.famD Φ) (Ioo (-ε) ε ×ˢ univ) := by
  let Ψ : ℝ × Eu B.N → W := fun q => Φ (q.1, B.ρ q.2)
  have h1 : ContDiffOn ℝ ∞ Ψ (Ioo (-ε) ε ×ˢ B.O) := B.contDiffOn_family hΦ
  have hopen : IsOpen (Ioo (-ε) ε ×ˢ B.O) := isOpen_Ioo.prod B.isOpen
  have h2 : ContDiffOn ℝ ∞ (fderiv ℝ Ψ) (Ioo (-ε) ε ×ˢ B.O) := h1.fderiv_of_isOpen hopen (by simp)
  have h3 : ContDiffOn ℝ ∞ (fun q => fun a : Fin B.N =>
      fderiv ℝ Ψ q ((0 : ℝ), (EuclideanSpace.single a (1 : ℝ) : Eu B.N))) (Ioo (-ε) ε ×ˢ B.O) :=
    contDiffOn_pi.2 fun a => h2.clm_apply contDiffOn_const
  have h4 : ContMDiff (𝓘(ℝ).prod (𝓡 m)) 𝓘(ℝ, ℝ × Eu B.N) ∞
      fun p : ℝ × S => (p.1, B.e.1 p.2) :=
    contMDiff_fst.prodMk_space (B.e.2.1.comp contMDiff_snd)
  refine ((contMDiffOn_iff_contDiffOn.2 h3).comp h4.contMDiffOn
    fun p hp => ⟨hp.1, B.mem_O p.2⟩).congr fun p hp => ?_
  funext a
  have h5 : HasFDerivAt (fun z => Φ (p.1, B.ρ z))
      (fderiv ℝ Ψ (p.1, B.e.1 p.2) ∘L .inr ℝ ℝ (Eu B.N)) (B.e.1 p.2) :=
    HasFDerivAt.comp (g := Ψ) (B.e.1 p.2)
      ((h1.contDiffAt (hopen.mem_nhds ⟨hp.1, B.mem_O p.2⟩)).differentiableAt (by simp)).hasFDerivAt
      (hasFDerivAt_prodMk_right p.1 (B.e.1 p.2))
  exact DFunLike.congr_fun h5.fderiv _

/-- The Hölder quotients of a smooth family of functions that vanishes at the time `0` are small for
small times. -/
theorem eventually_holder {ε : ℝ} (hε : 0 < ε) {Φ : ℝ × S → W}
    (hΦ : ContMDiffOn (𝓘(ℝ).prod (𝓡 m)) 𝓘(ℝ, W) ∞ Φ (Ioo (-ε) ε ×ˢ univ))
    (h0 : ∀ x, Φ (0, x) = 0) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ s in 𝓝 (0 : ℝ), ∀ p ∈ (univ : Set (S × S)),
      ‖Φ (s, p.1) - Φ (s, p.2)‖ ≤ η * dist (B.e.1 p.1) (B.e.1 p.2) ^ holderExp := by
  have hc : ∀ x, ContinuousAt Φ (0, x) := fun x => hΦ.continuousOn.continuousAt
    ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨by simp [hε], mem_univ _⟩)
  have he : Continuous B.e.1 := B.e.2.1.continuous
  have hd : Continuous fun z : ℝ × S × S => dist (B.e.1 z.2.1) (B.e.1 z.2.2) := by fun_prop
  refine isCompact_univ.eventually_forall_of_forall_eventually fun p _ => ?_
  obtain ⟨x, y⟩ := p
  rcases eq_or_ne x y with rfl | hxy
  · have h1 : ContDiffAt ℝ ∞ (fun q : ℝ × Eu B.N => Φ (q.1, B.ρ q.2)) (0, B.e.1 x) :=
      (B.contDiffOn_family hΦ).contDiffAt
        ((isOpen_Ioo.prod B.isOpen).mem_nhds ⟨by simp [hε], B.mem_O x⟩)
    obtain ⟨K, U, hU, hK⟩ := (h1.of_le (m := 1) (by simp)).exists_lipschitzOnWith
    have h2 : ∀ᶠ z : ℝ × S × S in 𝓝 (0, x, x), (z.1, B.e.1 z.2.1) ∈ U := by
      have : Continuous fun z : ℝ × S × S => (z.1, B.e.1 z.2.1) := by fun_prop
      exact this.continuousAt.eventually hU
    have h3 : ∀ᶠ z : ℝ × S × S in 𝓝 (0, x, x), (z.1, B.e.1 z.2.2) ∈ U := by
      have : Continuous fun z : ℝ × S × S => (z.1, B.e.1 z.2.2) := by fun_prop
      exact this.continuousAt.eventually hU
    have h4 : ∀ᶠ z : ℝ × S × S in 𝓝 (0, x, x), K * √(dist (B.e.1 z.2.1) (B.e.1 z.2.2)) < η := by
      have : Continuous fun z : ℝ × S × S => K * √(dist (B.e.1 z.2.1) (B.e.1 z.2.2)) :=
        continuous_const.mul hd.sqrt
      exact this.continuousAt.eventually_lt continuousAt_const (by simpa using hη)
    filter_upwards [h2, h3, h4] with z hz2 hz3 hz4
    have h5 := hK.dist_le_mul _ hz2 _ hz3
    simp only [B.retract, dist_eq_norm (Φ _)] at h5
    refine h5.trans ?_
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, holderExp, ← Real.sqrt_eq_rpow]
    set d := dist (B.e.1 z.2.1) (B.e.1 z.2.2) with hd'
    have h6 : 0 ≤ d := dist_nonneg
    calc (K : ℝ) * d = K * √d * √d := by rw [mul_assoc, Real.mul_self_sqrt h6]
      _ ≤ η * √d := by gcongr
  · have h1 : ContinuousAt (fun z : ℝ × S × S => ‖Φ (z.1, z.2.1) - Φ (z.1, z.2.2)‖) (0, x, y) := by
      have h2 : ContinuousAt (fun z : ℝ × S × S => Φ (z.1, z.2.1)) (0, x, y) :=
        ContinuousAt.comp (f := fun z : ℝ × S × S => (z.1, z.2.1)) (hc x)
          (by fun_prop)
      have h3 : ContinuousAt (fun z : ℝ × S × S => Φ (z.1, z.2.2)) (0, x, y) :=
        ContinuousAt.comp (f := fun z : ℝ × S × S => (z.1, z.2.2)) (hc y)
          (by fun_prop)
      exact (h2.sub h3).norm
    have h2 : ContinuousAt (fun z : ℝ × S × S =>
        η * dist (B.e.1 z.2.1) (B.e.1 z.2.2) ^ holderExp) (0, x, y) := by
      refine continuousAt_const.mul (hd.continuousAt.rpow_const (Or.inr ?_))
      norm_num [holderExp]
    refine (h1.eventually_lt h2 ?_).mono fun _ => le_of_lt
    have h3 : 0 < dist (B.e.1 x) (B.e.1 y) := dist_pos.2 fun h => hxy (B.e.2.2.1 h)
    simp only [h0, sub_self, norm_zero]
    positivity

/-- The functions of a smooth family that vanishes at the time `0` tend to zero in the Hölder
space. -/
theorem tendsto_hol {ε : ℝ} (hε : 0 < ε) {Φ : ℝ × S → W}
    (hΦ : ContMDiffOn (𝓘(ℝ).prod (𝓡 m)) 𝓘(ℝ, W) ∞ Φ (Ioo (-ε) ε ×ˢ univ))
    (h0 : ∀ x, Φ (0, x) = 0) {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 0)) (w : ℕ → Smth S W)
    (hw : ∀ j x, w j x = Φ (t j, x)) : Tendsto (fun j => B.hol (w j)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  have h1 : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x ∈ (univ : Set S), ‖Φ (s, x)‖ ≤ η / 2 := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun x _ => ?_
    have hc : ContinuousAt Φ (0, x) := hΦ.continuousOn.continuousAt
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨by simp [hε], mem_univ _⟩)
    exact (hc.norm.eventually_lt continuousAt_const (by simp [h0, hη])).mono fun _ => le_of_lt
  filter_upwards [ht.eventually h1, ht.eventually (B.eventually_holder hε hΦ h0 (half_pos hη))]
    with j hj1 hj2
  rw [dist_zero_right]
  refine lt_of_le_of_lt ?_ (half_lt_self hη)
  refine max_le ?_ ?_
  · refine (BoundedContinuousFunction.norm_le (half_pos hη).le).2 fun x => ?_
    have h2 : (B.hol (w j)).1.1 x = Φ (t j, x) := (B.hol_apply (w j) x).trans (hw j x)
    exact (congrArg norm h2).trans_le (hj1 x (mem_univ _))
  · refine (BoundedContinuousFunction.norm_le (half_pos hη).le).2 fun p => ?_
    have h2 := (B.hol (w j)).2 p
    have h3 : 0 < dist p.1.1 p.1.2 ^ holderExp := Real.rpow_pos_of_pos (dist_pos.2 p.2) _
    have h4 : dist p.1.1 p.1.2 ^ holderExp * ‖(B.hol (w j)).1.2 p‖ =
        ‖Φ (t j, p.1.1) - Φ (t j, p.1.2)‖ := by
      rw [← Real.norm_of_nonneg h3.le, ← norm_smul, h2]
      congr 2
      · exact (B.hol_apply (w j) p.1.1).trans (hw j _)
      · exact (B.hol_apply (w j) p.1.2).trans (hw j _)
    have h5 := hj2 (p.1.1, p.1.2) (mem_univ _)
    rw [← h4, mul_comm (η / 2)] at h5
    exact le_of_mul_le_mul_left h5 h3

end Ambient

end Jets

/-- The jets of a smooth family of functions that vanishes at the time `0` tend to zero for `t →
0`. -/
theorem Ambient.tendsto_toJet {S : ClosedManifold m} (B : Ambient S) {W : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {ε : ℝ} (hε : 0 < ε)
    {Φ : ℝ × S → W} (hΦ : ContMDiffOn (𝓘(ℝ).prod (𝓡 m)) 𝓘(ℝ, W) ∞ Φ (Ioo (-ε) ε ×ˢ univ))
    (h0 : ∀ x, Φ (0, x) = 0) {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 0)) (w : ℕ → Smth S W)
    (hw : ∀ j x, w j x = Φ (t j, x)) :
    Tendsto (fun j => B.toJet W (w j)) atTop (𝓝 0) := by
  let J : ℝ × S → Jet2 B.N W := fun p => (Φ p, B.famD Φ p, B.famD (B.famD Φ) p)
  have hJ : ContMDiffOn (𝓘(ℝ).prod (𝓡 m)) 𝓘(ℝ, Jet2 B.N W) ∞ J (Ioo (-ε) ε ×ˢ univ) :=
    hΦ.prodMk_space ((B.contMDiffOn_famD hΦ).prodMk_space
      (B.contMDiffOn_famD (B.contMDiffOn_famD hΦ)))
  have hD : ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] (Ψ : ℝ × S → V),
      (∀ x, Ψ (0, x) = 0) → ∀ x, B.famD Ψ (0, x) = 0 := by
    intro V _ _ Ψ hΨ x
    funext a
    have h1 : (fun x => Ψ (0, x)) ∘ B.ρ = fun _ => (0 : V) := funext fun z => hΨ _
    change fderiv ℝ ((fun x => Ψ (0, x)) ∘ B.ρ) (B.e.1 x) _ = 0
    rw [h1]
    simp
  have hJ0 : ∀ x, J (0, x) = 0 := fun x =>
    Prod.ext (h0 x) (Prod.ext (hD _ Φ h0 x) (hD _ _ (hD _ Φ h0) x))
  have h1 := B.tendsto_hol hε hJ hJ0 ht (fun j => B.jetS (W := W) (w j)) fun j x => by
    have h2 : ⇑(w j) = fun x => Φ (t j, x) := funext (hw j)
    change B.jet2 (w j) x = _
    rw [h2]
    rfl
  rw [tendsto_zero_iff_norm_tendsto_zero] at h1 ⊢
  exact h1

end DistinctAreas
