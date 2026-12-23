/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Geometry.CountableManifolds
public import DistinctAreas.Main.Borel
public import DistinctAreas.Main.ClosedModel
public import DistinctAreas.Surface.HasModels
public import DistinctAreas.Surface.MinimalGraph
public import DistinctAreas.Surface.SmoothCritical

/-!
# Sound local models for closed minimal immersions

Near the base immersion every zero `u` of the gradient of the area functional with a graph in `M`
comes from a minimal immersion: `u` is smooth, it is normal, its graph is an immersion into `M`, and
this immersion is minimal. So the set `S_m(g)`, `m ≥ 2`, has countably many sound local models.
-/

@[expose] public section

open scoped Manifold ContDiff Topology
open MeasureTheory Set Filter Metric

namespace DistinctAreas

variable {m n : ℕ} {M : ClosedManifold n} {S : ClosedManifold m}

namespace Base

variable (𝓑 : Base M S)

/-- The elements of the space of jets with a graph in `M`. -/
def graphSet : Set 𝓑.U := {u | ∀ x : S, 𝓑.position (𝓑.B.e.1 x) (𝓑.B.jet1At u x) ∈ range 𝓑.A.e.1}

/-- The jets with a graph in `M` form a closed set. -/
theorem isClosed_graphSet : IsClosed 𝓑.graphSet := by
  have h1 : 𝓑.graphSet = ⋂ x : S,
      (fun u : 𝓑.U => 𝓑.position (𝓑.B.e.1 x) (𝓑.B.jet1At u x)) ⁻¹' range 𝓑.A.e.1 := by
    ext u
    simp [graphSet]
  rw [h1]
  refine isClosed_iInter fun x => ?_
  have h2 : Continuous fun u : 𝓑.U => 𝓑.B.jetAt u x := by
    refine (LipschitzWith.mk_one fun u v => ?_).continuous
    rw [dist_eq_norm, dist_eq_norm]
    exact 𝓑.B.norm_jetAt_sub_le u v x
  have h3 : Continuous fun u : 𝓑.U => 𝓑.B.jet1At u x := h2.fst.prodMk h2.snd.fst
  exact (isCompact_range 𝓑.A.e.2.1.continuous).isClosed.preimage
    (𝓑.continuous_position.comp (continuous_const.prodMk h3))

/-- The jet of a smooth function `φ` belongs to this set if and only if the graph of `φ` lies in
`M`. -/
theorem toJet_mem_graphSet {φ : Smth S (Eu 𝓑.A.N)} :
    𝓑.B.toJet (Eu 𝓑.A.N) φ ∈ 𝓑.graphSet ↔ ∀ x, 𝓑.graph φ x ∈ range 𝓑.A.e.1 := by
  refine forall_congr' fun x => ?_
  rw [𝓑.B.jet1At_toJet φ x, position_jet1]

/-- **Zeros of the gradient are minimal immersions**, for metrics near `g₀` and in a small ball, if
the graph lies in `M`. The areas and their derivatives agree with the values of the functional. The
solvability of the Laplace equation and the Schauder estimate are hypotheses, and `S` has dimension
`m ≥ 1`. -/
theorem exists_sound_region (hL : LaplaceSolvability) (hE : SchauderEstimate) (hm : 1 ≤ m) :
    ∃ U ∈ 𝓝 𝓑.g₀, ∃ r > (0 : ℝ), ∀ g ∈ U ∩ Met n M, ∀ u : 𝓑.U, ‖u‖ ≤ r →
      𝓑.family.grad g u = 0 → u ∈ 𝓑.graphSet → ∃ f : S → M, IsMinimalImmersion g S f ∧
        (immersedVarifold g S f).real univ = 𝓑.family.energy g u ∧
        ∀ k, massDerivative g k (immersedVarifold g S f) = 𝓑.family.deriv g k u := by
  obtain ⟨U₁, hU₁, r₁, hr₁, hreg⟩ := 𝓑.exists_region
  obtain ⟨U₂, hU₂, r₂, hr₂, hfred⟩ := 𝓑.family.exists_fredholm_nhds (𝓑.isFredholm_grad hL hE hm)
  obtain ⟨U₃, hU₃, r₃, hr₃, hmin⟩ := 𝓑.exists_minimal_region
  refine ⟨U₁ ∩ (U₂ ∩ U₃), inter_mem hU₁ (inter_mem hU₂ hU₃), min (min (r₁ / 2) (r₂ / 2)) r₃,
    lt_min (lt_min (half_pos hr₁) (half_pos hr₂)) hr₃, fun g hg u hu hz hZ => ?_⟩
  have hu₁ : ‖u‖ < r₁ :=
    (hu.trans ((min_le_left _ _).trans (min_le_left _ _))).trans_lt (half_lt_self hr₁)
  have hu₂ : u ∈ closedBall (0 : 𝓑.U) r₂ := by
    rw [mem_closedBall, dist_zero_right]
    exact (hu.trans ((min_le_left _ _).trans (min_le_right _ _))).trans (half_le_self hr₂.le)
  have hu₃ : ‖u‖ ≤ r₃ := hu.trans (min_le_right _ _)
  have hcrit : ∀ ψ : Smth S (Eu 𝓑.A.N), fderiv ℝ (𝓑.B.lagEnergy (𝓑.B.vol 𝓑.pull) (𝓑.lag g)) u
      (𝓑.B.toJet (Eu 𝓑.A.N) ψ) = 0 := by
    intro ψ
    have h1 := 𝓑.areaGrad_spec g u (𝓑.B.toJet (Eu 𝓑.A.N) ψ)
    have h2 : 𝓑.areaGrad g u = 0 := hz
    rw [h2, map_zero] at h1
    exact h1
  obtain ⟨d, hd⟩ := 𝓑.B.exists_divergence 𝓑.pull_mem
  obtain ⟨φ, rfl⟩ := 𝓑.B.exists_smooth_of_isFredholm 𝓑.μ hd (𝓑.contDiff_lag_const g)
    (𝓑.areaGrad_spec g) hz (hfred g hg.1.2.1 u hu₂)
  have hr : ∀ x, 1 / 2 < 𝓑.quot g x (𝓑.B.jet1 φ x) := fun x =>
    (hreg g hg.1.1 x _ ((𝓑.B.norm_jet1_le φ x).trans_lt hu₁)).2
  have hφ := 𝓑.normal_of_critical hr hcrit
  obtain ⟨f, hf, hi, hgr⟩ := 𝓑.exists_immersion_of_graph hr (𝓑.toJet_mem_graphSet.1 hZ)
  refine ⟨f, hmin g hg.1.2.2 φ hu₃ hφ hcrit f hf hi hgr, ?_,
    fun k => 𝓑.massDerivative_eq hg.2 k hf hi hgr hr⟩
  rw [Measure.real, immersedVarifold_univ g hf hi]
  exact 𝓑.area_eq_lagEnergy hφ hr hf hgr

/-- **Minimal immersions near the base immersion are zeros with a graph in `M`.** Let metrics and
minimal immersions converge to `(g₀, f₀)`. Then for one of them the varifold has the value and the
derivatives of a small zero of the gradient with a graph in `M`. -/
theorem exists_normal_zero {φ₀ : Fin 𝓑.A.N → SmoothFun m S} (h₀ : Coordinates 𝓑.A 𝓑.f₀ φ₀)
    {s : ℕ → SymTensor n M} {f : ℕ → S → M} {φ : ℕ → Fin 𝓑.A.N → SmoothFun m S}
    (hs : ∀ j, s j ∈ Met n M) (hf : ∀ j, IsMinimalImmersion (s j) S (f j))
    (hφ : ∀ j, Coordinates 𝓑.A (f j) (φ j)) (hsg : Tendsto s atTop (𝓝 𝓑.g₀))
    (hφ₀ : Tendsto φ atTop (𝓝 φ₀)) {V : Set (SymTensor n M)} (hV : V ∈ 𝓝 𝓑.g₀) {r : ℝ}
    (hr : 0 < r) : ∃ j, s j ∈ V ∧ ∃ u : 𝓑.U, ‖u‖ ≤ r ∧ u ∈ 𝓑.graphSet ∧
      𝓑.family.grad (s j) u = 0 ∧
      (immersedVarifold (s j) S (f j)).real univ = 𝓑.family.energy (s j) u ∧
      ∀ k, massDerivative (s j) k (immersedVarifold (s j) S (f j)) = 𝓑.family.deriv (s j) k u := by
  obtain ⟨V', hV', r', hr', hcrit⟩ := 𝓑.exists_critical
  obtain ⟨κ, F, hκ, hF, hF0, hF1⟩ := exists_map_path 𝓑.A h₀ hφ hφ₀
  have hFeq : (fun y => F (0, y)) = 𝓑.A.e.1 ∘ 𝓑.f₀ := funext hF0
  have hinj : ∀ x, Function.Injective (mfderiv (𝓡 m) (𝓡 𝓑.A.N) (fun y => F (0, y)) x) := by
    intro x
    rw [hFeq, mfderiv_comp x (I' := 𝓡 n) ((𝓑.A.e.2.1.mdifferentiable (by simp)) (𝓑.f₀ x))
      ((𝓑.smooth.mdifferentiable (by simp)) x)]
    exact (𝓑.A.e.2.2.2 (𝓑.f₀ x)).comp (𝓑.immersion x)
  obtain ⟨ε, hε, Ψ, hΨ, hΨ0, hdiff, horth⟩ := exists_normal_graph S F hF hinj
    (fun x => BForm.bil (𝓑.scal x)) 𝓑.scal.contMDiff 𝓑.scal_symm_pos.1 𝓑.scal_symm_pos.2
  have ht0 : Tendsto (fun j : ℕ => (1 / 2 : ℝ) ^ j) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨j₀, hj₀⟩ := (ht0.eventually (isOpen_Ioo.mem_nhds
    (show (0 : ℝ) ∈ Ioo (-ε) ε from ⟨by linarith, hε⟩))).exists_forall_of_atTop
  let t : ℕ → ℝ := fun j => (1 / 2 : ℝ) ^ (j + j₀)
  have htε : ∀ j, t j ∈ Ioo (-ε) ε := fun j => hj₀ (j + j₀) (Nat.le_add_left _ _)
  have ht : Tendsto t atTop (𝓝 0) := ht0.comp (tendsto_add_atTop_nat j₀)
  choose ψ hψ using fun j => hdiff (t j) (htε j)
  let Φ : ℝ × S → Eu 𝓑.A.N := fun p => F (p.1, Ψ p) - F (0, p.2)
  have hΦ : ContMDiffOn (𝓘(ℝ).prod (𝓡 m)) 𝓘(ℝ, Eu 𝓑.A.N) ∞ Φ (Ioo (-ε) ε ×ˢ univ) := by
    have h1 : ContMDiffOn (𝓘(ℝ).prod (𝓡 m)) (𝓡 𝓑.A.N) ∞ (fun p : ℝ × S => F (p.1, Ψ p))
        (Ioo (-ε) ε ×ˢ univ) := hF.comp_contMDiffOn (contMDiffOn_fst.prodMk hΨ)
    have h2 : ContMDiffOn (𝓘(ℝ).prod (𝓡 m)) (𝓡 𝓑.A.N) ∞ (fun p : ℝ × S => F (0, p.2))
        (Ioo (-ε) ε ×ˢ univ) := hF.comp_contMDiffOn (contMDiffOn_const.prodMk contMDiffOn_snd)
    exact h1.sub h2
  have hw : ∀ j, ∃ w : Smth S (Eu 𝓑.A.N), ∀ x, w x = Φ (t j, x) := fun j => by
    have h1 : ContMDiff (𝓡 m) 𝓘(ℝ, Eu 𝓑.A.N) ∞ fun x : S => Φ (t j, x) := by
      rw [← contMDiffOn_univ]
      exact hΦ.comp (contMDiffOn_const.prodMk contMDiffOn_id) fun x _ => ⟨htε j, mem_univ _⟩
    exact ⟨⟨_, h1⟩, fun x => rfl⟩
  choose w hw using hw
  have hw0 := 𝓑.B.tendsto_toJet hε hΦ (fun x => by simp [Φ, hΨ0]) ht w hw
  have hs' : Tendsto (fun j => s (κ (j + j₀))) atTop (𝓝 𝓑.g₀) :=
    hsg.comp (hκ.comp (tendsto_add_atTop_nat j₀))
  have hball : ∀ᶠ j in atTop, ‖𝓑.B.toJet (Eu 𝓑.A.N) (w j)‖ ≤ min r r' := by
    have h1 := hw0.norm
    rw [norm_zero] at h1
    exact (h1.eventually (gt_mem_nhds (lt_min hr hr'))).mono fun j hj => hj.le
  obtain ⟨j, hjV, hjV', hjb⟩ := ((hs'.eventually hV).and ((hs'.eventually hV').and hball)).exists
  refine ⟨κ (j + j₀), hjV, 𝓑.B.toJet (Eu 𝓑.A.N) (w j), hjb.trans (min_le_left _ _), ?_⟩
  set g := s (κ (j + j₀)) with hg
  have hmin := (hf (κ (j + j₀))).comp_diffeo (ψ j)
  have hvar : immersedVarifold g S (f (κ (j + j₀)) ∘ ψ j) = immersedVarifold g S (f (κ (j + j₀))) :=
    immersedVarifold_comp g (hf _).smooth (hf _).immersion (ψ j)
  have hgraph : ∀ x, 𝓑.A.e.1 ((f (κ (j + j₀)) ∘ ψ j) x) = 𝓑.F₀ x + w j x := by
    intro x
    rw [hw]
    change 𝓑.A.e.1 (f (κ (j + j₀)) (ψ j x)) =
      𝓑.A.e.1 (𝓑.f₀ x) + (F (t j, Ψ (t j, x)) - F (0, x))
    rw [hψ, hF0, ← hF1 (j + j₀)]
    simp [t]
  have hnormal : ∀ x, 𝓑.P x (w j x) = w j x := by
    intro x
    refine (𝓑.exists_normalProj.choose_spec x).2.2 (w j x) fun v => ?_
    have h1 := horth (t j) (htε j) x v
    rw [hFeq] at h1
    rw [hw]
    exact h1
  obtain ⟨hz, hval, hder⟩ := hcrit g ⟨hjV', hs _⟩ (w j) (hjb.trans (min_le_right _ _)) hnormal _
    hmin hgraph
  rw [hvar] at hval hder
  refine ⟨𝓑.toJet_mem_graphSet.2 fun x => ⟨_, (hgraph x).trans ?_⟩, 𝓑.grad_eq_zero hz, hval, hder⟩
  change 𝓑.F₀ x + w j x = 𝓑.F₀ x + 𝓑.P x (w j x)
  rw [hnormal]

end Base

/-- **One sound model near one immersion.** Let `m ≥ 2`, let `g₀` be a Riemannian metric and `f₀` a
smooth immersion. The model realizes, for every sequence of metrics and minimal immersions that
converges to `(g₀, f₀)`, at least one member of the sequence. The solvability of the Laplace
equation and the Schauder estimate are hypotheses. -/
theorem exists_sound_model_near (hL : LaplaceSolvability) (hE : SchauderEstimate) (hm : 2 ≤ m)
    (A : Ambient M) (B : Ambient S) {g₀ : SymTensor n M} (hg₀ : g₀ ∈ Met n M) {f₀ : S → M}
    (hf₀ : ContMDiff (𝓡 m) (𝓡 n) ∞ f₀)
    (hi₀ : ∀ x, Function.Injective (mfderiv (𝓡 m) (𝓡 n) f₀ x)) {φ₀ : Fin A.N → SmoothFun m S}
    (h₀ : Coordinates A f₀ φ₀) :
    ∃ 𝓜 : Model M, 𝓜.IsSound m ∧
      ∀ (s : ℕ → SymTensor n M) (f : ℕ → S → M) (φ : ℕ → Fin A.N → SmoothFun m S),
      (∀ j, s j ∈ Met n M) → (∀ j, IsMinimalImmersion (s j) S (f j)) →
      (∀ j, Coordinates A (f j) (φ j)) → Tendsto s atTop (𝓝 g₀) → Tendsto φ atTop (𝓝 φ₀) →
      ∃ j, RealizesImmersion 𝓜 (s j) (f j) := by
  let 𝓑 : Base M S := ⟨A, B, g₀, hg₀, f₀, hf₀, hi₀⟩
  obtain ⟨U, hU, r₀, hr₀, hsound⟩ := 𝓑.exists_sound_region hL hE (by omega)
  obtain ⟨V, hV, r, hr, 𝓜, hreal, hzero⟩ := 𝓑.family.exists_model_on
    (𝓑.isFredholm_grad hL hE (by omega)) 𝓑.isClosed_graphSet hU hr₀
  refine ⟨𝓜, fun g hgM hg v hv => ?_, fun s f φ hs hf hφ hsg hφ₀ => ?_⟩
  · obtain ⟨⟨hgU, -⟩, u, hu, huZ, hz, hval, hder⟩ := hzero g hg v hv
    rw [mem_closedBall, dist_zero_right] at hu
    obtain ⟨f, hf, hfv, hfd⟩ := hsound g ⟨hgU, hgM⟩ u hu hz huZ
    refine ⟨immersedVarifold g S f, Or.inr ?_, hfv.trans hval.symm,
      fun k => (hfd k).trans (hder k).symm⟩
    unfold stationaryClass
    rw [ite_eq_right (by omega)]
    exact ⟨S, f, hf, rfl⟩
  · obtain ⟨j, hj, u, hu, huZ, hz, hval, hder⟩ := 𝓑.exists_normal_zero h₀ hs hf hφ hsg hφ₀ hV hr
    refine ⟨j, ?_⟩
    unfold RealizesImmersion
    rw [hval, funext hder]
    exact hreal (s j) ⟨hj, hs j⟩ u (by rwa [mem_closedBall, dist_zero_right]) huZ hz

/-- **Countably many sound models for one closed manifold** `S` of dimension `m ≥ 2` realize all
minimal immersions of `S` for all metrics. The solvability of the Laplace equation and the Schauder
estimate are hypotheses. -/
theorem exists_sound_models_fixed (hL : LaplaceSolvability) (hE : SchauderEstimate) (hm : 2 ≤ m)
    (A : Ambient M) (S : ClosedManifold m) :
    ∃ 𝓜 : ℕ → Model M, (∀ i, (𝓜 i).IsSound m) ∧
      ∀ g ∈ Met n M, ∀ f : S → M, IsMinimalImmersion g S f → ∃ i, RealizesImmersion (𝓜 i) g f := by
  classical
  obtain ⟨B⟩ := nonempty_ambient S
  let E : Type := SymTensor n M × (Fin A.N → SmoothFun m S)
  have h1 : SecondCountableTopology (SymTensor n M) := secondCountable_symTensor
  have h2 : SecondCountableTopology (Fin A.N → SmoothFun m S) := inferInstance
  have h3 : SecondCountableTopology E := inferInstanceAs (SecondCountableTopology
    (SymTensor n M × (Fin A.N → SmoothFun m S)))
  have h4 : FirstCountableTopology E :=
    @TopologicalSpace.SecondCountableTopology.to_firstCountableTopology E _ h3
  let Z : Set E :=
    {z | z.1 ∈ Met n M ∧ ∃ f : S → M, IsMinimalImmersion z.1 S f ∧ Coordinates A f z.2}
  have hloc : ∀ z : Z, ∃ 𝓜 : Model M, 𝓜.IsSound m ∧ ∃ V ∈ 𝓝 (z : E), ∀ z' ∈ V, z'.1 ∈ Met n M →
      ∀ f : S → M, IsMinimalImmersion z'.1 S f → Coordinates A f z'.2 →
        RealizesImmersion 𝓜 z'.1 f := by
    rintro ⟨z, hz, f₀, hf₀, h₀⟩
    obtain ⟨𝓜, hs𝓜, h𝓜⟩ :=
      exists_sound_model_near hL hE hm A B hz hf₀.smooth hf₀.immersion h₀
    refine ⟨𝓜, hs𝓜, ?_⟩
    obtain ⟨b, hb⟩ := (𝓝 z).exists_antitone_basis
    by_contra! hcon
    choose z' hz' hzM f hf hfc hn using fun j => hcon (b j) (hb.mem j)
    have hlim : Tendsto z' atTop (𝓝 z) := hb.tendsto hz'
    obtain ⟨j, hj⟩ := h𝓜 (fun j => (z' j).1) f (fun j => (z' j).2) hzM hf hfc
      ((continuous_fst.tendsto z).comp hlim) ((continuous_snd.tendsto z).comp hlim)
    exact hn j hj
  choose 𝓜 hs𝓜 V hV h𝓜 using hloc
  obtain ⟨I, hI, hcov⟩ := TopologicalSpace.isOpen_iUnion_countable (fun z : Z => interior (V z))
    fun z => isOpen_interior
  rcases isEmpty_or_nonempty Z with hZ | ⟨⟨z₀⟩⟩
  · refine ⟨fun _ => {
      U := Unit
      domain := ∅
      domain_closed := ⟨∅, isClosed_empty, by simp⟩
      zeros := fun _ => ∅
      value := fun _ _ => 0
      deriv := fun _ _ _ => 0
      compact := fun _ _ _ _ h => h.elim
      chart := fun _ _ _ _ h => h.elim }, fun _ _ _ h => h.elim, fun g hg f hf => ?_⟩
    obtain ⟨φ, hφ⟩ := exists_coordinates A hf.smooth
    exact (hZ.false ⟨(g, φ), hg, f, hf, hφ⟩).elim
  · obtain ⟨c, hc⟩ := (hI.insert z₀).exists_eq_range (insert_nonempty _ _)
    refine ⟨fun i => 𝓜 (c i), fun i => hs𝓜 (c i), fun g hg f hf => ?_⟩
    obtain ⟨φ, hφ⟩ := exists_coordinates A hf.smooth
    let z : Z := ⟨(g, φ), hg, f, hf, hφ⟩
    have h5 : (z : E) ∈ ⋃ z ∈ I, interior (V z) := by
      rw [hcov]
      exact mem_iUnion.2 ⟨z, mem_interior_iff_mem_nhds.2 (hV z)⟩
    obtain ⟨z₁, hz₁, hz₁'⟩ := mem_iUnion₂.1 h5
    have h6 : z₁ ∈ range c := hc ▸ mem_insert_of_mem _ hz₁
    obtain ⟨i, rfl⟩ := h6
    exact ⟨i, h𝓜 (c i) (z : E) (interior_subset hz₁') hg f hf hφ⟩

/-- **The elements of `S_m(g)`, `m ≥ 2`, are realized by countably many sound local models.** The
solvability of the Laplace equation and the Schauder estimate are hypotheses. -/
theorem hasSoundModels_surface {m : ℕ} (hL : LaplaceSolvability) (hE : SchauderEstimate)
    (hm : 2 ≤ m) : HasSoundModels M m := by
  obtain ⟨A⟩ := nonempty_ambient M
  obtain ⟨T, hT⟩ := countablyManyClosedManifolds m
  choose 𝓜 hs𝓜 h𝓜 using fun j => exists_sound_models_fixed hL hE hm A (T j)
  refine ⟨fun i => 𝓜 i.unpair.1 i.unpair.2, fun i => hs𝓜 _ _, fun g hg V hV => ?_⟩
  unfold stationaryClass at hV
  rw [ite_eq_right (by omega)] at hV
  obtain ⟨S, f, hf, rfl⟩ := hV
  obtain ⟨j, ⟨ψ⟩⟩ := hT S
  have hmin := hf.comp_diffeo ψ.symm
  have hvar : immersedVarifold g (T j) (f ∘ ψ.symm) = immersedVarifold g S f :=
    immersedVarifold_comp g hf.smooth hf.immersion ψ.symm
  obtain ⟨i, hi⟩ := h𝓜 j g hg _ hmin
  unfold RealizesImmersion at hi
  rw [hvar] at hi
  refine ⟨1, fun _ => Nat.pair j i, fun _ => (immersedVarifold g S f).real univ,
    fun _ k => massDerivative g k (immersedVarifold g S f), fun _ => ?_, by simp, fun k => by simp⟩
  beta_reduce
  rw [Nat.unpair_pair]
  exact hi

end DistinctAreas
