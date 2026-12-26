/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Geometry.CountableManifolds
public import DistinctAreas.Surface.Family
public import DistinctAreas.Surface.MinimalZero
public import DistinctAreas.Surface.Reparam
public import DistinctAreas.Inputs.Textbook

/-!
# Local models for closed minimal immersions

For a fixed closed manifold `S` countably many local models realize all minimal immersions of `S`
for all metrics. With the countably many closed manifolds of dimension `m` this gives the local
models for the set `S_m(g)`, `m ≥ 2`.
-/

@[expose] public section

open scoped Manifold ContDiff Topology
open MeasureTheory Set Filter Metric

namespace DistinctAreas

variable {m n : ℕ} {M : ClosedManifold n} {S : ClosedManifold m}

/-- The functions `φ i` are the coordinates of the map `f` into the Euclidean space of the
embedding. -/
def Coordinates (A : Ambient M) (f : S → M) (φ : Fin A.N → SmoothFun m S) : Prop :=
  ∀ x i, φ i x = A.e.1 (f x) i

/-- A smooth map has smooth coordinates. -/
theorem exists_coordinates (A : Ambient M) {f : S → M} (hf : ContMDiff (𝓡 m) (𝓡 n) ∞ f) :
    ∃ φ, Coordinates A f φ :=
  ⟨fun i => ⟨fun x => A.e.1 (f x) i,
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contMDiff).comp (A.e.2.1.comp hf)⟩, fun _ _ => rfl⟩

/-- The model realizes the varifold of the immersion `f` for the metric `g`. -/
def RealizesImmersion (𝓜 : Model M) (g : SymTensor n M) (f : S → M) : Prop :=
  𝓜.Realizes g ((immersedVarifold g S f).real univ)
    fun k => massDerivative g k (immersedVarifold g S f)

/-- A smooth path through the coordinates of a convergent sequence of maps. -/
theorem exists_map_path (A : Ambient M) {f₀ : S → M} {φ₀ : Fin A.N → SmoothFun m S}
    (h₀ : Coordinates A f₀ φ₀) {f : ℕ → S → M} {φ : ℕ → Fin A.N → SmoothFun m S}
    (hφ : ∀ j, Coordinates A (f j) (φ j)) (hlim : Tendsto φ atTop (𝓝 φ₀)) :
    ∃ (κ : ℕ → ℕ) (F : ℝ × S → Eu A.N), Tendsto κ atTop atTop ∧
      ContMDiff (𝓘(ℝ).prod (𝓡 m)) (𝓡 A.N) ∞ F ∧ (∀ x, F (0, x) = A.e.1 (f₀ x)) ∧
      ∀ (j : ℕ) (x : S), F ((1 / 2) ^ j, x) = A.e.1 (f (κ j) x) := by
  have h1 : ∀ i, Tendsto (fun j => φ j i) atTop (𝓝 (φ₀ i)) := fun i => tendsto_pi_nhds.1 hlim i
  choose ν hν using fun i => exists_smoothFunPath (h1 i)
  let κ : ℕ → ℕ := fun j => (∑ i, ν i j) + j
  have hκ : ∀ i j, ν i j ≤ κ j := fun i j =>
    (Finset.single_le_sum (f := fun i => ν i j) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)).trans (Nat.le_add_right _ _)
  choose γ hγ hγ1 hγ0 using fun i => hν i κ (hκ i)
  refine ⟨κ, fun p => WithLp.toLp 2 fun i => γ i p.1 p.2,
    tendsto_atTop_mono (fun j => Nat.le_add_left j _) tendsto_id, ?_, fun x => ?_, fun j x => ?_⟩
  · have h2 : ContMDiff (𝓘(ℝ).prod (𝓡 m)) 𝓘(ℝ, Fin A.N → ℝ) ∞
        fun p : ℝ × S => fun i => γ i p.1 p.2 := contMDiff_pi_module_iff.2 fun i => hγ i
    exact ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin A.N => ℝ).symm.contDiff.contMDiff).comp h2
  · ext i
    change γ i 0 x = _
    rw [hγ0]
    exact h₀ x i
  · ext i
    change γ i ((1 / 2) ^ j) x = _
    rw [hγ1]
    exact hφ (κ j) x i

/-- **One model near one immersion.** A model that realizes, for every sequence of metrics and
minimal immersions that converges to `(g₀, f₀)`, at least one member of the sequence. Here `g₀` is a
Riemannian metric and `f₀` a smooth immersion. The solvability of the Laplace equation and the
Schauder estimate are hypotheses, and `S` has dimension `m ≥ 1`. -/
theorem exists_model_near (hL : LaplaceSolvability) (hE : SchauderEstimate) (hm : 1 ≤ m)
    (A : Ambient M) (B : Ambient S) {g₀ : SymTensor n M} (hg₀ : g₀ ∈ Met n M) {f₀ : S → M}
    (hf₀ : ContMDiff (𝓡 m) (𝓡 n) ∞ f₀)
    (hi₀ : ∀ x, Function.Injective (mfderiv (𝓡 m) (𝓡 n) f₀ x)) {φ₀ : Fin A.N → SmoothFun m S}
    (h₀ : Coordinates A f₀ φ₀) :
    ∃ 𝓜 : Model M, ∀ (s : ℕ → SymTensor n M) (f : ℕ → S → M) (φ : ℕ → Fin A.N → SmoothFun m S),
      (∀ j, s j ∈ Met n M) → (∀ j, IsMinimalImmersion (s j) S (f j)) →
      (∀ j, Coordinates A (f j) (φ j)) → Tendsto s atTop (𝓝 g₀) → Tendsto φ atTop (𝓝 φ₀) →
      ∃ j, RealizesImmersion 𝓜 (s j) (f j) := by
  let 𝓑 : Base M S := ⟨A, B, g₀, hg₀, f₀, hf₀, hi₀⟩
  obtain ⟨V, hV, r, hr, 𝓜, h𝓜⟩ := 𝓑.family.exists_model (𝓑.isFredholm_grad hL hE hm)
  obtain ⟨V', hV', r', hr', hcrit⟩ := 𝓑.exists_critical
  refine ⟨𝓜, fun s f φ hs hf hφ hsg hφ₀ => ?_⟩
  obtain ⟨κ, F, hκ, hF, hF0, hF1⟩ := exists_map_path A h₀ hφ hφ₀
  have hFeq : (fun y => F (0, y)) = fun y => A.e.1 (f₀ y) := funext hF0
  have hinj : ∀ x, Function.Injective (mfderiv (𝓡 m) (𝓡 A.N) (fun y => F (0, y)) x) := by
    intro x
    rw [hFeq]
    have h1 := mfderiv_comp x (I' := 𝓡 n) ((A.e.2.1.mdifferentiable (by simp)) (f₀ x))
      ((hf₀.mdifferentiable (by simp)) x)
    have h2 : mfderiv (𝓡 m) (𝓡 A.N) (fun y => A.e.1 (f₀ y)) x =
        (mfderiv (𝓡 n) (𝓡 A.N) A.e.1 (f₀ x)).comp (mfderiv (𝓡 m) (𝓡 n) f₀ x) := h1
    rw [h2]
    exact (A.e.2.2.2 (f₀ x)).comp (hi₀ x)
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
  let Φ : ℝ × S → Eu A.N := fun p => F (p.1, Ψ p) - F (0, p.2)
  have hΦ : ContMDiffOn (𝓘(ℝ).prod (𝓡 m)) 𝓘(ℝ, Eu A.N) ∞ Φ (Ioo (-ε) ε ×ˢ univ) := by
    have h1 : ContMDiffOn (𝓘(ℝ).prod (𝓡 m)) (𝓡 A.N) ∞ (fun p : ℝ × S => F (p.1, Ψ p))
        (Ioo (-ε) ε ×ˢ univ) := hF.comp_contMDiffOn (contMDiffOn_fst.prodMk hΨ)
    have h2 : ContMDiffOn (𝓘(ℝ).prod (𝓡 m)) (𝓡 A.N) ∞ (fun p : ℝ × S => F (0, p.2))
        (Ioo (-ε) ε ×ˢ univ) := hF.comp_contMDiffOn (contMDiffOn_const.prodMk contMDiffOn_snd)
    exact h1.sub h2
  have hw : ∀ j, ∃ w : Smth S (Eu A.N), ∀ x, w x = Φ (t j, x) := fun j => by
    have h1 : ContMDiff (𝓡 m) 𝓘(ℝ, Eu A.N) ∞ fun x : S => Φ (t j, x) := by
      rw [← contMDiffOn_univ]
      exact hΦ.comp (contMDiffOn_const.prodMk contMDiffOn_id) fun x _ => ⟨htε j, mem_univ _⟩
    exact ⟨⟨_, h1⟩, fun x => rfl⟩
  choose w hw using hw
  have hw0 := B.tendsto_toJet hε hΦ (fun x => by simp [Φ, hΨ0]) ht w hw
  have hs' : Tendsto (fun j => s (κ (j + j₀))) atTop (𝓝 g₀) :=
    hsg.comp (hκ.comp (tendsto_add_atTop_nat j₀))
  have hball : ∀ᶠ j in atTop, ‖B.toJet (Eu A.N) (w j)‖ ≤ min r r' := by
    have h1 := hw0.norm
    rw [norm_zero] at h1
    exact (h1.eventually (gt_mem_nhds (lt_min hr hr'))).mono fun j hj => hj.le
  obtain ⟨j, hjV, hjV', hjb⟩ := ((hs'.eventually hV).and ((hs'.eventually hV').and hball)).exists
  refine ⟨κ (j + j₀), ?_⟩
  set g := s (κ (j + j₀)) with hg
  have hgM : g ∈ Met n M := hs _
  have hmin := (hf (κ (j + j₀))).comp_diffeo (ψ j)
  have hvar : immersedVarifold g S (f (κ (j + j₀)) ∘ ψ j) = immersedVarifold g S (f (κ (j + j₀))) :=
    immersedVarifold_comp g (hf _).smooth (hf _).immersion (ψ j)
  have hgraph : ∀ x, A.e.1 ((f (κ (j + j₀)) ∘ ψ j) x) = 𝓑.F₀ x + w j x := by
    intro x
    rw [hw]
    change A.e.1 (f (κ (j + j₀)) (ψ j x)) = A.e.1 (f₀ x) + (F (t j, Ψ (t j, x)) - F (0, x))
    rw [hψ, hF0, ← hF1 (j + j₀)]
    simp [t]
  have hnormal : ∀ x, 𝓑.P x (w j x) = w j x := by
    intro x
    refine (𝓑.exists_normalProj.choose_spec x).2.2 (w j x) fun v => ?_
    have h1 := horth (t j) (htε j) x v
    rw [hFeq] at h1
    rw [hw]
    exact h1
  obtain ⟨hz, hval, hder⟩ := hcrit g ⟨hjV', hgM⟩ (w j) (hjb.trans (min_le_right _ _)) hnormal _ hmin
    hgraph
  have hzero : 𝓑.family.grad g (B.toJet (Eu A.N) (w j)) = 0 := 𝓑.grad_eq_zero hz
  have hreal := h𝓜 g ⟨hjV, hgM⟩ (B.toJet (Eu A.N) (w j))
    (by rw [mem_closedBall, dist_zero_right]; exact hjb.trans (min_le_left _ _)) hzero
  rw [hvar] at hval hder
  unfold RealizesImmersion
  rw [hval, funext hder]
  exact hreal

/-- **Countably many models for one closed manifold** `S` realize all minimal immersions of `S` for
all metrics. The solvability of the Laplace equation and the Schauder estimate are hypotheses, and
`S` has dimension `m ≥ 1`. -/
theorem exists_models_fixed (hL : LaplaceSolvability) (hE : SchauderEstimate) (hm : 1 ≤ m)
    (A : Ambient M) (S : ClosedManifold m) :
    ∃ 𝓜 : ℕ → Model M, ∀ g ∈ Met n M, ∀ f : S → M, IsMinimalImmersion g S f →
      ∃ i, RealizesImmersion (𝓜 i) g f := by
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
  have hloc : ∀ z : Z, ∃ 𝓜 : Model M, ∃ V ∈ 𝓝 (z : E), ∀ z' ∈ V, z'.1 ∈ Met n M →
      ∀ f : S → M, IsMinimalImmersion z'.1 S f → Coordinates A f z'.2 →
        RealizesImmersion 𝓜 z'.1 f := by
    rintro ⟨z, hz, f₀, hf₀, h₀⟩
    obtain ⟨𝓜, h𝓜⟩ := exists_model_near hL hE hm A B hz hf₀.smooth hf₀.immersion h₀
    refine ⟨𝓜, ?_⟩
    obtain ⟨b, hb⟩ := (𝓝 z).exists_antitone_basis
    by_contra! hcon
    choose z' hz' hzM f hf hfc hn using fun j => hcon (b j) (hb.mem j)
    have hlim : Tendsto z' atTop (𝓝 z) := hb.tendsto hz'
    obtain ⟨j, hj⟩ := h𝓜 (fun j => (z' j).1) f (fun j => (z' j).2) hzM hf hfc
      ((continuous_fst.tendsto z).comp hlim) ((continuous_snd.tendsto z).comp hlim)
    exact hn j hj
  choose 𝓜 V hV h𝓜 using hloc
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
      chart := fun _ _ _ _ h => h.elim }, fun g hg f hf => ?_⟩
    obtain ⟨φ, hφ⟩ := exists_coordinates A hf.smooth
    exact (hZ.false ⟨(g, φ), hg, f, hf, hφ⟩).elim
  · obtain ⟨c, hc⟩ := (hI.insert z₀).exists_eq_range (insert_nonempty _ _)
    refine ⟨fun i => 𝓜 (c i), fun g hg f hf => ?_⟩
    obtain ⟨φ, hφ⟩ := exists_coordinates A hf.smooth
    let z : Z := ⟨(g, φ), hg, f, hf, hφ⟩
    have h5 : (z : E) ∈ ⋃ z ∈ I, interior (V z) := by
      rw [hcov]
      exact mem_iUnion.2 ⟨z, mem_interior_iff_mem_nhds.2 (hV z)⟩
    obtain ⟨z₁, hz₁, hz₁'⟩ := mem_iUnion₂.1 h5
    have h6 : z₁ ∈ range c := hc ▸ mem_insert_of_mem _ hz₁
    obtain ⟨i, rfl⟩ := h6
    exact ⟨i, h𝓜 (c i) (z : E) (interior_subset hz₁') hg f hf hφ⟩

/-- **The elements of `S_m(g)`, `m ≥ 2`, are realized by countably many local models.** The
solvability of the Laplace equation and the Schauder estimate are hypotheses. -/
theorem hasModels_surface (hL : LaplaceSolvability) (hE : SchauderEstimate)
    (hm : 2 ≤ m) : HasModels M m := by
  obtain ⟨A⟩ := nonempty_ambient M
  obtain ⟨T, hT⟩ := countablyManyClosedManifolds m
  choose 𝓜 h𝓜 using fun j => exists_models_fixed hL hE (by omega : 1 ≤ m) A (T j)
  refine ⟨fun i => 𝓜 i.unpair.1 i.unpair.2, fun g hg V hV => ?_⟩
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
