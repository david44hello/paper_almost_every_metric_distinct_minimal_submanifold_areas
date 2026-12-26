/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.General.Statements
public import DistinctAreas.Main.Geodesics
public import MinimalEquidistribution.Proofs.CycleAlgebra

/-!
# Common cycle-decomposition lemmas and finite 1-cycle sets in stationary geodesic networks

We prove:
1. Topological / support lemmas for `varifoldSupport V` and `RectChain m M` on a `ClosedManifold n`.
2. `finite_cycles_of_decomposition`: abstract finiteness principle from `Mod2CycleConstancy` for
   mod-2 `m`-cycles supported in a closed set `S0 ⊆ F ∪ ⋃ k, W k`.
3. `finite_cycles_curve`: for `n ≥ 2` and any `V ∈ admissibleVarifolds 1 b g`, the set of mod-2
   integral `1`-cycles supported in `varifoldSupport V` is finite (from `StationaryNetworks` and
   `Mod2CycleConstancy`).
-/

@[expose] public section

open scoped Manifold ContDiff Topology ENNReal
open MeasureTheory Set Filter

namespace DistinctAreas

open MinimalEquidistribution

theorem isClosed_varifoldSupport {n : ℕ} {M : ClosedManifold n}
    (V : Measure (Plane n M)) : IsClosed (varifoldSupport V) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro x hx
  simp only [mem_compl_iff, varifoldSupport, mem_ofPred_eq, not_forall] at hx
  rcases hx with ⟨U, hU, hxU, hnot⟩
  refine ⟨U, ?_, hU, hxU⟩
  intro y hyU hy
  exact hnot (hy U hU hyU)

theorem isEmbedding_canonicalAmbient {n : ℕ} (M : ClosedManifold n) :
    Topology.IsEmbedding (canonicalAmbient M).e.1 := by
  let A := canonicalAmbient M
  have hcont : Continuous A.e.1 := A.e.2.1.continuous
  have hinj : Function.Injective A.e.1 := A.e.2.2.1
  exact (hcont.isClosedEmbedding hinj).isEmbedding

theorem secondCountable_closedManifold {n : ℕ} (M : ClosedManifold n) :
    SecondCountableTopology M :=
  (isEmbedding_canonicalAmbient M).secondCountableTopology

theorem normalSpace_closedManifold {n : ℕ} (M : ClosedManifold n) :
    NormalSpace M := inferInstance

theorem varifoldWeight_compl_support_eq_zero {n : ℕ} {M : ClosedManifold n}
    (V : Measure (Plane n M)) : varifoldWeight V (varifoldSupport V)ᶜ = 0 := by
  have : SecondCountableTopology M := secondCountable_closedManifold M
  have hopen : ∀ x : ((varifoldSupport V)ᶜ : Set M), ∃ U : Set M,
      IsOpen U ∧ x.1 ∈ U ∧ varifoldWeight V U = 0 := by
    intro x
    have hx := x.2
    simp only [mem_compl_iff, varifoldSupport, mem_ofPred_eq, not_forall] at hx
    rcases hx with ⟨U, hU, hxU, hnot⟩
    exact ⟨U, hU, hxU, nonpos_iff_eq_zero.mp (not_lt.mp hnot)⟩
  choose U hU_open hxU hU_zero using hopen
  have hcov : (varifoldSupport V)ᶜ ⊆ ⋃ x, U x := fun y hy => mem_iUnion.mpr ⟨⟨y, hy⟩, hxU ⟨y, hy⟩⟩
  rcases TopologicalSpace.isOpen_iUnion_countable U hU_open with ⟨I, hI_cnt, hI_eq⟩
  have hcov' : (varifoldSupport V)ᶜ ⊆ ⋃ x ∈ I, U x := by
    rw [hI_eq]
    exact hcov
  have : Encodable I := hI_cnt.toEncodable
  have hcov'' : (varifoldSupport V)ᶜ ⊆ ⋃ x : I, U x.1 := by
    intro y hy
    rcases mem_iUnion₂.mp (hcov' hy) with ⟨x, hxI, hyx⟩
    exact mem_iUnion.mpr ⟨⟨x, hxI⟩, hyx⟩
  refine nonpos_iff_eq_zero.mp ?_
  calc varifoldWeight V (varifoldSupport V)ᶜ
      ≤ varifoldWeight V (⋃ x : I, U x.1) := measure_mono hcov''
    _ ≤ ∑' x : I, varifoldWeight V (U x.1) := measure_iUnion_le _
    _ = 0 := by simp [hU_zero]

theorem rectChain_varifold_zero {n m : ℕ} {M : ClosedManifold n}
    (g : SymTensor n M) (hg : g ∈ Met n M) :
    (0 : RectChain m M).varifold g hg = 0 := by
  show (RectRep.zero m M).varifold g = 0
  simp [RectRep.varifold, RectRep.zero, pieceVarifold]

theorem rectChain_mass_zero {n m : ℕ} {M : ClosedManifold n}
    (g : SymTensor n M) (hg : g ∈ Met n M) :
    (0 : RectChain m M).mass g hg = 0 := by
  rw [RectChain.mass, rectChain_varifold_zero g hg]
  rfl

/-- Support of `S + T` (equivalently `S - T`) is contained in `S.support ∪ T.support`. -/
theorem rectChain_support_add_subset
    {n m : ℕ} {M : ClosedManifold n} (S T : RectChain m M) :
    (S + T).support ⊆ S.support ∪ T.support := by
  intro x hx
  by_contra hnot
  rw [mem_union, not_or] at hnot
  rcases hnot with ⟨hxS, hxT⟩
  simp only [RectChain.support, mem_ofPred_eq, not_forall] at hxS hxT
  rcases hxS with ⟨U₁, hU₁, hxU₁, g₁, hg₁, hnp₁⟩
  rcases hxT with ⟨U₂, hU₂, hxU₂, g₂, hg₂, hnp₂⟩
  have hz₁ : (S.restrict U₁ hU₁.measurableSet).mass g₁ hg₁ = 0 :=
    nonpos_iff_eq_zero.mp (not_lt.mp hnp₁)
  have hz₂ : (T.restrict U₂ hU₂.measurableSet).mass g₂ hg₂ = 0 :=
    nonpos_iff_eq_zero.mp (not_lt.mp hnp₂)
  have hS0 : S.restrict U₁ hU₁.measurableSet = 0 := RectChain.eq_zero_of_mass_eq_zero hg₁ hz₁
  have hT0 : T.restrict U₂ hU₂.measurableSet = 0 := RectChain.eq_zero_of_mass_eq_zero hg₂ hz₂
  let W : Set M := U₁ ∩ U₂
  have hW_open : IsOpen W := hU₁.inter hU₂
  have hxW : x ∈ W := ⟨hxU₁, hxU₂⟩
  have hSW : S.restrict W hW_open.measurableSet = 0 := by
    have hrr := RectChain.restrict_restrict S hU₁.measurableSet hW_open.measurableSet
    rw [hS0, RectChain.restrict_zero] at hrr
    have hW' : U₁ ∩ W = W := inter_eq_self_of_subset_right inter_subset_left
    simpa [hW'] using hrr.symm
  have hTW : T.restrict W hW_open.measurableSet = 0 := by
    have hrr := RectChain.restrict_restrict T hU₂.measurableSet hW_open.measurableSet
    rw [hT0, RectChain.restrict_zero] at hrr
    have hW' : U₂ ∩ W = W := inter_eq_self_of_subset_right inter_subset_right
    simpa [hW'] using hrr.symm
  have hpos := hx W hW_open hxW g₁ hg₁
  rw [RectChain.restrict_add, hSW, hTW, RectChain.add_zero, rectChain_mass_zero g₁ hg₁] at hpos
  exact lt_irrefl 0 hpos

/-- If a rectifiable chain `D` has support contained in a closed set `S0`, and
`S0 ⊆ F ∪ ⋃ k, W k` with `W k` open, `D ⌞ F` of mass `0`, and `D ⌞ W k` of mass `0` for all `k`,
then `D = 0`. -/
theorem rectChain_eq_zero_of_closed_cover
    {n m : ℕ} {M : ClosedManifold n} {g : SymTensor n M} (hg : g ∈ Met n M)
    {D : RectChain m M} {S0 : Set M} (hS0 : IsClosed S0) (hsupp : D.support ⊆ S0)
    {F : Set M} (hF_meas : MeasurableSet[borel M] F)
    (hF_zero : (D.restrict F hF_meas).mass g hg = 0)
    {K : ℕ} {W : Fin K → Set M} (hW_open : ∀ k, IsOpen (W k))
    (hWk_zero : ∀ k, (D.restrict (W k) (hW_open k).measurableSet).mass g hg = 0)
    (hcov : S0 ⊆ F ∪ ⋃ k, W k) :
    D = 0 := by
  apply RectChain.eq_zero_of_mass_eq_zero hg
  have hS0_meas : MeasurableSet[borel M] S0 := hS0.measurableSet
  have hcompl_zero : (D.restrict S0ᶜ hS0_meas.compl).mass g hg = 0 := by
    have hopen_iff : ∀ x ∈ S0ᶜ, ∃ (V : Set M) (hV : IsOpen V), x ∈ V ∧
        (D.restrict V hV.measurableSet).mass g hg = 0 := by
      intro x hxU
      have hx_not : x ∉ D.support := fun hxD => hxU (hsupp hxD)
      simp only [RectChain.support, mem_ofPred_eq, not_forall] at hx_not
      rcases hx_not with ⟨V, hV, hxV, g₀, hg₀, hnot_pos⟩
      have hz₀ : (D.restrict V hV.measurableSet).mass g₀ hg₀ = 0 :=
        nonpos_iff_eq_zero.mp (not_lt.mp hnot_pos)
      have hzero_chain : D.restrict V hV.measurableSet = 0 :=
        RectChain.eq_zero_of_mass_eq_zero hg₀ hz₀
      exact ⟨V, hV, hxV, by rw [hzero_chain, rectChain_mass_zero g hg]⟩
    have : SecondCountableTopology M := secondCountable_closedManifold M
    choose V hV_open hxV hV_zero using fun x : (S0ᶜ : Set M) => hopen_iff x.1 x.2
    have hcovU : S0ᶜ ⊆ ⋃ x : (S0ᶜ : Set M), V x :=
      fun y hy => mem_iUnion.mpr ⟨⟨y, hy⟩, hxV ⟨y, hy⟩⟩
    rcases TopologicalSpace.isOpen_iUnion_countable V (fun x => hV_open x) with ⟨I, hI_cnt, hI_eq⟩
    have hcovU' : S0ᶜ ⊆ ⋃ x ∈ I, V x := by rw [hI_eq]; exact hcovU
    rw [RectChain.mass_restrict_eq_varifold g hg D hS0_meas.compl]
    have : Encodable I := hI_cnt.toEncodable
    have hpreU : Plane.pt (n := n) ⁻¹' S0ᶜ ⊆ ⋃ x : I, Plane.pt (n := n) ⁻¹' V x.1 := by
      intro P hP
      rcases mem_iUnion₂.mp (hcovU' hP) with ⟨x, hxI, hPx⟩
      exact mem_iUnion.mpr ⟨⟨x, hxI⟩, hPx⟩
    refine nonpos_iff_eq_zero.mp ?_
    calc (D.varifold g hg) (Plane.pt (n := n) ⁻¹' S0ᶜ)
        ≤ (D.varifold g hg) (⋃ x : I, Plane.pt (n := n) ⁻¹' V x.1) := measure_mono hpreU
      _ ≤ ∑' x : I, (D.varifold g hg) (Plane.pt (n := n) ⁻¹' V x.1) := measure_iUnion_le _
      _ = 0 := by
          have hz : ∀ x : I, (D.varifold g hg) (Plane.pt (n := n) ⁻¹' V x.1) = 0 := fun x => by
            rw [← RectChain.mass_restrict_eq_varifold g hg D (hV_open x.1).measurableSet]
            exact hV_zero x.1
          simp [hz]
  rw [RectChain.mass_split g hg D hS0_meas, hcompl_zero, add_zero]
  rw [RectChain.mass_restrict_eq_varifold g hg D hS0_meas]
  have hpre : Plane.pt (n := n) ⁻¹' S0 ⊆
      Plane.pt (n := n) ⁻¹' F ∪ ⋃ k, Plane.pt (n := n) ⁻¹' (W k) := by
    intro P hP
    rcases hcov hP with hPF | hPW
    · exact Or.inl hPF
    · rcases Set.mem_iUnion.mp hPW with ⟨k, hk⟩
      exact Or.inr (Set.mem_iUnion.mpr ⟨k, hk⟩)
  refine nonpos_iff_eq_zero.mp ?_
  calc (D.varifold g hg) (Plane.pt (n := n) ⁻¹' S0)
      ≤ (D.varifold g hg) (Plane.pt (n := n) ⁻¹' F ∪ ⋃ k, Plane.pt (n := n) ⁻¹' (W k)) :=
        measure_mono hpre
    _ ≤ (D.varifold g hg) (Plane.pt (n := n) ⁻¹' F) +
        (D.varifold g hg) (⋃ k, Plane.pt (n := n) ⁻¹' (W k)) :=
        measure_union_le _ _
    _ ≤ (D.varifold g hg) (Plane.pt (n := n) ⁻¹' F) +
        ∑ k : Fin K, (D.varifold g hg) (Plane.pt (n := n) ⁻¹' (W k)) :=
        add_le_add_right (measure_iUnion_fintype_le (D.varifold g hg) _) _
    _ = 0 := by
        have hFz : (D.varifold g hg) (Plane.pt (n := n) ⁻¹' F) = 0 := by
          rw [← RectChain.mass_restrict_eq_varifold g hg D hF_meas]
          exact hF_zero
        have hWz : ∀ k : Fin K, (D.varifold g hg) (Plane.pt (n := n) ⁻¹' (W k)) = 0 := fun k => by
          rw [← RectChain.mass_restrict_eq_varifold g hg D (hW_open k).measurableSet]
          exact hWk_zero k
        simp [hFz, hWz]

/-- Abstract finiteness principle from `Mod2CycleConstancy`: if `S0` is closed and
`S0 ⊆ F ∪ ⋃ k, W k` where every mod-2 cycle has zero `cycleWeight` on `F`, each `W k` is open,
and `S0 ∩ W k ⊆ N k` for a connected relatively-closed smooth embedded `m`-submanifold `N k ⊆ W k`,
then at most `2^K` mod-2 `m`-cycles have support contained in `S0`. -/
theorem finite_cycles_of_decomposition
    (hMC : Mod2CycleConstancy)
    {n m : ℕ} {M : ClosedManifold n}
    (hn2 : 2 ≤ n) (hm1 : 1 ≤ m) (hmn : m ≤ n - 1) (hM : ConnectedSpace M)
    {g : SymTensor n M} (hg : g ∈ Met n M)
    (S0 F : Set M) (hS0_closed : IsClosed S0) (hF_meas : MeasurableSet[borel M] F)
    (hF_zero : ∀ T : Mod2Cycle m M, cycleWeight g hg T F = 0)
    {K : ℕ} (W N : Fin K → Set M)
    (hW_open : ∀ k, IsOpen (W k))
    (hNW : ∀ k, N k ⊆ W k)
    (hN_conn : ∀ k, IsConnected (N k))
    (hN_relCl : ∀ k, ∃ C : Set M, IsClosed C ∧ N k = C ∩ W k)
    (hN_chart : ∀ k, ∀ x ∈ N k, ∃ (U : Set M) (φ : Eu m → M),
      IsOpen U ∧ U ⊆ W k ∧ x ∈ U ∧
      ContMDiff (𝓡 m) (𝓡 n) ∞ φ ∧ Topology.IsEmbedding φ ∧
      (∀ y, Function.Injective (mfderiv (𝓡 m) (𝓡 n) φ y)) ∧
      N k ∩ U = range φ)
    (hS0_cov : S0 ⊆ F ∪ ⋃ k, W k)
    (hS0_inter : ∀ k, S0 ∩ W k ⊆ N k) :
    ({T : Mod2Cycle m M | T.1.support ⊆ S0}).Finite := by
  let Cset : Set (Mod2Cycle m M) := {T : Mod2Cycle m M | T.1.support ⊆ S0}
  classical
  let sig : Cset → (Fin K → Bool) := fun T k => decide (0 < cycleWeight g hg T.1 (W k))
  suffices hinj : Function.Injective sig by
    have : Finite Cset := Finite.of_injective sig hinj
    exact Set.toFinite Cset
  intro T₁ T₂ hsig
  apply Subtype.ext
  apply Subtype.ext
  have hWk_zero : ∀ k : Fin K,
      ((T₁.1.1 - T₂.1.1).restrict (W k) (hW_open k).measurableSet).mass g hg = 0 := by
    intro k
    have hk := congrFun hsig k
    by_cases hpos : 0 < cycleWeight g hg T₁.1 (W k)
    · have hsig1 : sig T₁ k = true := decide_eq_true hpos
      have hsig2 : sig T₂ k = true := hk ▸ hsig1
      have hpos2 : 0 < cycleWeight g hg T₂.1 (W k) := of_decide_eq_true hsig2
      exact hMC n m M hn2 hm1 hmn hM g hg (W k) (N k) (hW_open k) (hNW k) (hN_conn k)
        (hN_relCl k) (hN_chart k) T₁.1 T₂.1
        ((Set.inter_subset_inter_left (W k) T₁.2).trans (hS0_inter k))
        ((Set.inter_subset_inter_left (W k) T₂.2).trans (hS0_inter k))
        hpos hpos2
    · have hsig1 : sig T₁ k = false := decide_eq_false hpos
      have hsig2 : sig T₂ k = false := hk ▸ hsig1
      have hnot2 : ¬ 0 < cycleWeight g hg T₂.1 (W k) := of_decide_eq_false hsig2
      have hz1 : cycleWeight g hg T₁.1 (W k) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hpos)
      have hz2 : cycleWeight g hg T₂.1 (W k) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hnot2)
      have hm1_z : (T₁.1.1.restrict (W k) (hW_open k).measurableSet).mass g hg = 0 := by
        rw [RectChain.mass_restrict_eq_varifold]
        exact hz1
      have hm2_z : (T₂.1.1.restrict (W k) (hW_open k).measurableSet).mass g hg = 0 := by
        rw [RectChain.mass_restrict_eq_varifold]
        exact hz2
      rw [RectChain.sub_eq_add, RectChain.restrict_add]
      refine nonpos_iff_eq_zero.mp ?_
      calc (T₁.1.1.restrict (W k) (hW_open k).measurableSet +
              T₂.1.1.restrict (W k) (hW_open k).measurableSet).mass g hg
          ≤ (T₁.1.1.restrict (W k) (hW_open k).measurableSet).mass g hg +
              (T₂.1.1.restrict (W k) (hW_open k).measurableSet).mass g hg :=
            RectChain.mass_add_le g hg _ _
        _ = 0 := by rw [hm1_z, hm2_z, add_zero]
  have hF_diff_zero : ((T₁.1.1 - T₂.1.1).restrict F hF_meas).mass g hg = 0 := by
    rw [RectChain.sub_eq_add, RectChain.restrict_add]
    refine nonpos_iff_eq_zero.mp ?_
    calc (T₁.1.1.restrict F hF_meas + T₂.1.1.restrict F hF_meas).mass g hg
        ≤ (T₁.1.1.restrict F hF_meas).mass g hg + (T₂.1.1.restrict F hF_meas).mass g hg :=
          RectChain.mass_add_le g hg _ _
      _ = 0 := by
          rw [RectChain.mass_restrict_eq_varifold, RectChain.mass_restrict_eq_varifold]
          have h1 : (T₁.1.1.varifold g hg) (Plane.pt (n := n) ⁻¹' F) = 0 := hF_zero T₁.1
          have h2 : (T₂.1.1.varifold g hg) (Plane.pt (n := n) ⁻¹' F) = 0 := hF_zero T₂.1
          rw [h1, h2, add_zero]
  have hsupp_diff : (T₁.1.1 - T₂.1.1).support ⊆ S0 := by
    rw [RectChain.sub_eq_add]
    exact (rectChain_support_add_subset T₁.1.1 T₂.1.1).trans (union_subset T₁.2 T₂.2)
  have hdiff_zero : T₁.1.1 - T₂.1.1 = 0 :=
    rectChain_eq_zero_of_closed_cover hg hS0_closed hsupp_diff hF_meas hF_diff_zero
      hW_open hWk_zero hS0_cov
  exact sub_eq_zero.mp hdiff_zero

/-! ### Step 1: `admissibleVarifolds 1 b g = IV 1 g` and `varifoldSupport V ⊆ S0` -/

private theorem admissibleVarifolds_one_eq_IV
    {n b : ℕ} {M : ClosedManifold n} (_hn2 : 2 ≤ n) (g : SymTensor n M) :
    admissibleVarifolds 1 b g = IV 1 g := by
  unfold admissibleVarifolds
  rw [ite_eq_right]
  omega

private theorem continuous_planePt {n : ℕ} {M : ClosedManifold n} :
    Continuous (Plane.pt : Plane n M → M) := by
  let A := canonicalAmbient M
  have h1 : Continuous (fun P : Plane n M => A.e.1 P.pt) :=
    continuous_fst.comp (continuous_planeEmbed A)
  have h2 : ContinuousOn A.ρ A.O := A.smooth.continuousOn
  have h3 : Continuous (fun P : Plane n M => A.ρ (A.e.1 P.pt)) :=
    h2.comp_continuous h1 fun P => A.subset_O (A.range_subset ⟨P.pt, rfl⟩)
  simpa [A.retract] using h3

private theorem curveVarifold_preimage_eq_zero_of_disjoint
    {n : ℕ} {M : ClosedManifold n} (g : SymTensor n M) {γ : ℝ → M}
    (hγ : IsGeodesicSegment g γ)
    {U : Set M} (hU : MeasurableSet[borel M] U) (hdisj : Disjoint (γ '' Icc (0 : ℝ) 1) U) :
    curveVarifold g γ (Plane.pt ⁻¹' U) = 0 := by
  have hBm : MeasurableSet (Plane.pt (n := n) ⁻¹' U) := continuous_planePt.measurable hU
  have hi : ∀ t ∈ Icc (0 : ℝ) 1, mfderiv 𝓘(ℝ) (𝓡 n) γ t (1 : ℝ) ≠ 0 :=
    fun t _ => hγ.velocity_ne_zero t
  have hno : ∀ t ∈ Icc (0 : ℝ) 1, curvePlane γ t ∉ Plane.pt ⁻¹' U := by
    intro t ht hmem
    have hpt : (curvePlane γ t).pt = γ t := by
      have htp := tangentPlane_curve_line hγ.smooth (linePoint t)
      rw [linePoint_apply] at htp
      rw [← htp]
      rfl
    have hUγ : γ t ∈ U := by simpa [hpt] using hmem
    exact Set.disjoint_left.mp hdisj ⟨t, ht, rfl⟩ hUγ
  have hreal0 : (curveVarifold g γ).real (Plane.pt ⁻¹' U) = 0 :=
    (curveVarifold_real_tangentLines (g := g) hγ.smooth hi hBm).2 hno
  rcases hγ.speed with ⟨l, hl, hsp⟩
  have hfin_sum := (real_univ_sum_of_speed (g := g) (γ := fun _ : Fin 1 => γ)
    (l := fun _ : Fin 1 => l) (fun _ => hγ.smooth) (fun _ => hl) (fun _ t _ => hsp t)).1
  have hfin : curveVarifold g γ univ ≠ ⊤ := by
    simpa using hfin_sum
  rw [Measure.real, ENNReal.toReal_eq_zero_iff] at hreal0
  rcases hreal0 with h0 | htop
  · exact h0
  · exact absurd (top_unique (htop ▸ measure_mono (subset_univ _))) hfin

private theorem varifoldSupport_sum_curveVarifold_subset
    {n r : ℕ} {M : ClosedManifold n} (g : SymTensor n M)
    (q : Fin r → ℕ) (γ : Fin r → ℝ → M)
    (hγ : ∀ e, IsGeodesicSegment g (γ e)) :
    varifoldSupport (∑ e : Fin r, q e • curveVarifold g (γ e)) ⊆
      ⋃ e : Fin r, (γ e) '' Icc (0 : ℝ) 1 := by
  let S0 : Set M := ⋃ e : Fin r, (γ e) '' Icc (0 : ℝ) 1
  have hS0_closed : IsClosed S0 := by
    refine isClosed_iUnion_of_finite fun e => ?_
    exact (isCompact_Icc.image (hγ e).smooth.continuous).isClosed
  intro x hx
  by_contra hxS0
  have hopen : IsOpen S0ᶜ := hS0_closed.isOpen_compl
  have hpos := hx S0ᶜ hopen hxS0
  have hzero : varifoldWeight (∑ e : Fin r, q e • curveVarifold g (γ e)) S0ᶜ = 0 := by
    have hm : MeasurableSet[borel M] S0ᶜ := hopen.measurableSet
    have hptm : Measurable (Plane.pt : Plane n M → M) := continuous_planePt.measurable
    change ((∑ e : Fin r, q e • curveVarifold g (γ e)).map Plane.pt) S0ᶜ = 0
    rw [Measure.map_apply hptm hm, Measure.finsetSum_apply]
    refine Finset.sum_eq_zero fun e _ => ?_
    have hdisj : Disjoint ((γ e) '' Icc (0 : ℝ) 1) S0ᶜ :=
      disjoint_compl_right_iff_subset.mpr (subset_iUnion (fun e => (γ e) '' Icc (0 : ℝ) 1) e)
    have he0 : curveVarifold g (γ e) (Plane.pt ⁻¹' S0ᶜ) = 0 :=
      curveVarifold_preimage_eq_zero_of_disjoint g (hγ e) hm hdisj
    rw [Measure.smul_apply, he0, smul_zero]
  rw [hzero] at hpos
  exact lt_irrefl 0 hpos

/-! ### Step 2: `cycleWeight g hg T F = 0` for every finite set `F : Set M` -/

private theorem cycleWeight_singleton_eq_zero
    {n : ℕ} {M : ClosedManifold n} (g : SymTensor n M) (hg : g ∈ Met n M)
    (T : Mod2Cycle 1 M) (x : M) :
    cycleWeight g hg T {x} = 0 := by
  have hx_meas : MeasurableSet[borel M] ({x} : Set M) := isClosed_singleton.measurableSet
  change (T.1.varifold g hg) (Plane.pt ⁻¹' {x}) = 0
  obtain ⟨R, hR⟩ := Quotient.exists_rep T.1
  rw [← hR]
  change (R.varifold g) (Plane.pt ⁻¹' {x}) = 0
  unfold RectRep.varifold
  rw [Measure.sum_apply _ (continuous_planePt.measurable hx_meas)]
  suffices h0 : ∀ j : ℕ, pieceVarifold g (R.F j) (R.K j) (Plane.pt ⁻¹' {x}) = 0 by
    simp [h0]
  intro j
  have hsub : Set.Subsingleton (R.K j ∩ R.F j ⁻¹' {x}) := by
    intro y₁ hy₁ y₂ hy₂
    have h1 : R.F j y₁ = x := hy₁.2
    have h2 : R.F j y₂ = x := hy₂.2
    exact (R.piece j).2.2.1 hy₁.1 hy₂.1 (h1.trans h2.symm)
  have hvol0 : volume (R.K j ∩ R.F j ⁻¹' {x}) = 0 := hsub.measure_zero volume
  have hrestr : (pieceVarifold g (R.F j) (R.K j)).restrict (Plane.pt ⁻¹' {x}) =
      pieceVarifold g (R.F j) (R.K j ∩ R.F j ⁻¹' {x}) :=
    pieceVarifold_restrict_pt g (R.piece j) hx_meas
  have happ : pieceVarifold g (R.F j) (R.K j) (Plane.pt ⁻¹' {x}) =
      ((pieceVarifold g (R.F j) (R.K j)).restrict (Plane.pt ⁻¹' {x})) univ := by
    rw [Measure.restrict_apply_univ]
  rw [happ, hrestr]
  unfold pieceVarifold
  have hwd0 : ((volume.restrict (R.K j ∩ R.F j ⁻¹' {x})).withDensity
      fun y => ENNReal.ofReal (areaDensity g (R.F j) y)) = 0 := by
    have hr0 : (volume : Measure (Eu 1)).restrict (R.K j ∩ R.F j ⁻¹' {x}) = 0 :=
      Measure.restrict_eq_zero.mpr hvol0
    rw [hr0]
    simp
  rw [hwd0, Measure.map_zero]
  rfl

private theorem cycleWeight_finite_eq_zero
    {n : ℕ} {M : ClosedManifold n} (g : SymTensor n M) (hg : g ∈ Met n M)
    (T : Mod2Cycle 1 M) {F : Set M} (hF : F.Finite) :
    cycleWeight g hg T F = 0 := by
  change (T.1.varifold g hg) (Plane.pt ⁻¹' F) = 0
  have hcov : Plane.pt (n := n) ⁻¹' F ⊆ ⋃ x : hF.toFinset, Plane.pt (n := n) ⁻¹' ({x.1} : Set M) := by
    intro P hP
    have hxF : P.pt ∈ hF.toFinset := hF.mem_toFinset.mpr hP
    exact mem_iUnion.mpr ⟨⟨P.pt, hxF⟩, rfl⟩
  refine nonpos_iff_eq_zero.mp ?_
  calc (T.1.varifold g hg) (Plane.pt (n := n) ⁻¹' F)
      ≤ (T.1.varifold g hg) (⋃ x : hF.toFinset, Plane.pt (n := n) ⁻¹' ({x.1} : Set M)) :=
        measure_mono hcov
    _ ≤ ∑ x : hF.toFinset, (T.1.varifold g hg) (Plane.pt (n := n) ⁻¹' ({x.1} : Set M)) :=
        measure_iUnion_fintype_le _ _
    _ = 0 := by
        have hz : ∀ x : hF.toFinset,
            (T.1.varifold g hg) (Plane.pt (n := n) ⁻¹' ({x.1} : Set M)) = 0 :=
          fun x => cycleWeight_singleton_eq_zero g hg T x.1
        simp [hz]

/-! ### Step 3: Geodesic ODE on `[0, 1]` and uniqueness on overlapping intervals -/

private theorem eq_of_smooth_ode_on_Icc
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : E → E} (hF : ContDiff ℝ ∞ F) {X Y : ℝ → E} {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b)
    (hX_cont : ContinuousOn X (Icc a b)) (hY_cont : ContinuousOn Y (Icc a b))
    (hX : ∀ t ∈ Icc a b, HasDerivAt X (F (X t)) t)
    (hY : ∀ t ∈ Icc a b, HasDerivAt Y (F (Y t)) t)
    (h0 : X 0 = Y 0) :
    ∀ t ∈ Icc a b, X t = Y t := by
  obtain ⟨R, hR⟩ := (((isCompact_Icc (a := a) (b := b)).image_of_continuousOn hX_cont).union
    ((isCompact_Icc (a := a) (b := b)).image_of_continuousOn hY_cont)).isBounded.exists_norm_le
  let β : ContDiffBump (0 : E) := ⟨|R| + 1, |R| + 2, by positivity, by linarith⟩
  let G : E → E := fun z => β z • F z
  have hG : ContDiff ℝ ∞ G := β.contDiff.smul hF
  have hcG : HasCompactSupport G := β.hasCompactSupport.smul_right
  obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hcG hG (by simp)
  have hGG : ∀ z, ‖z‖ ≤ R → G z = F z := fun z hz => by
    have h1 : z ∈ Metric.closedBall (0 : E) β.rIn := by
      rw [mem_closedBall_zero_iff]
      exact hz.trans ((le_abs_self R).trans (le_add_of_nonneg_right zero_le_one))
    simp only [G, β.one_of_mem_closedBall h1, one_smul]
  intro t ht
  rcases le_total t 0 with ht0 | ht0
  · exact ODE_solution_unique_of_mem_Icc_left (v := fun _ => G) (s := fun _ => univ) (K := K)
      (a := a) (b := 0) (fun _ _ => hK.lipschitzOnWith)
      (hX_cont.mono (Icc_subset_Icc_right hb))
      (fun s hs => by
        have hs' : s ∈ Icc a b := ⟨hs.1.le, hs.2.trans hb⟩
        have hd : HasDerivAt X (G (X s)) s := by
          rw [hGG _ (hR _ (Or.inl (mem_image_of_mem X hs')))]
          exact hX s hs'
        exact hd.hasDerivWithinAt)
      (fun _ _ => mem_univ _)
      (hY_cont.mono (Icc_subset_Icc_right hb))
      (fun s hs => by
        have hs' : s ∈ Icc a b := ⟨hs.1.le, hs.2.trans hb⟩
        have hd : HasDerivAt Y (G (Y s)) s := by
          rw [hGG _ (hR _ (Or.inr (mem_image_of_mem Y hs')))]
          exact hY s hs'
        exact hd.hasDerivWithinAt)
      (fun _ _ => mem_univ _) h0 ⟨ht.1, ht0⟩
  · exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => G) (s := fun _ => univ) (K := K)
      (a := 0) (b := b) (fun _ _ => hK.lipschitzOnWith)
      (hX_cont.mono (Icc_subset_Icc_left ha))
      (fun s hs => by
        have hs' : s ∈ Icc a b := ⟨ha.trans hs.1, hs.2.le⟩
        have hd : HasDerivAt X (G (X s)) s := by
          rw [hGG _ (hR _ (Or.inl (mem_image_of_mem X hs')))]
          exact hX s hs'
        exact hd.hasDerivWithinAt)
      (fun _ _ => mem_univ _)
      (hY_cont.mono (Icc_subset_Icc_left ha))
      (fun s hs => by
        have hs' : s ∈ Icc a b := ⟨ha.trans hs.1, hs.2.le⟩
        have hd : HasDerivAt Y (G (Y s)) s := by
          rw [hGG _ (hR _ (Or.inr (mem_image_of_mem Y hs')))]
          exact hY s hs'
        exact hd.hasDerivWithinAt)
      (fun _ _ => mem_univ _) h0 ⟨ht0, ht.2⟩

private theorem hasDerivAt_of_fixed_ends_weak
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {P Q : ℝ → V} (hP : ContDiff ℝ ∞ P) (hQ : ContDiff ℝ ∞ Q)
    (hweak : ∀ ζ : ℝ → V, ContDiff ℝ ∞ ζ → ζ 0 = 0 → ζ 1 = 0 →
      ∫ t in (0 : ℝ)..1, (inner ℝ (Q t) (ζ t) + inner ℝ (P t) (deriv ζ t)) = 0) :
    ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt P (Q t) t := by
  let D : ℝ → V := fun t => Q t - deriv P t
  have hP' : ContDiff ℝ ∞ (deriv P) := (contDiff_infty_iff_deriv.1 hP).2
  have hD : ContDiff ℝ ∞ D := hQ.sub hP'
  let ζ : ℝ → V := fun t => (t * (1 - t)) • D t
  have hζ : ContDiff ℝ ∞ ζ := (contDiff_id.mul (contDiff_const.sub contDiff_id)).smul hD
  have hζ' : ContDiff ℝ ∞ (deriv ζ) := (contDiff_infty_iff_deriv.1 hζ).2
  have hζ0 : ζ 0 = 0 := by simp [ζ]
  have hζ1 : ζ 1 = 0 := by simp [ζ]
  have hibp : ∫ t in (0 : ℝ)..1, (inner ℝ (Q t) (ζ t) + inner ℝ (P t) (deriv ζ t)) =
      ∫ t in (0 : ℝ)..1, inner ℝ (D t) (ζ t) := by
    have hftc : ∀ t, HasDerivAt (fun s => inner ℝ (P s) (ζ s))
        (inner ℝ (P t) (deriv ζ t) + inner ℝ (deriv P t) (ζ t)) t := fun t =>
      ((hP.differentiable (by simp) t).hasDerivAt).inner ℝ
        ((hζ.differentiable (by simp) t).hasDerivAt)
    have hint_Pζ : IntervalIntegrable
        (fun t => inner ℝ (P t) (deriv ζ t) + inner ℝ (deriv P t) (ζ t)) volume 0 1 :=
      ((hP.continuous.inner hζ'.continuous).add
        (hP'.continuous.inner hζ.continuous)).intervalIntegrable 0 1
    have h0_ibp : ∫ t in (0 : ℝ)..1, (inner ℝ (P t) (deriv ζ t) + inner ℝ (deriv P t) (ζ t)) = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hftc t) hint_Pζ, hζ0, hζ1]
      simp
    have hint1 : IntervalIntegrable (fun t => inner ℝ (Q t) (ζ t) + inner ℝ (P t) (deriv ζ t))
        volume 0 1 :=
      ((hQ.continuous.inner hζ.continuous).add
        (hP.continuous.inner hζ'.continuous)).intervalIntegrable 0 1
    have hsub : (∫ t in (0 : ℝ)..1, (inner ℝ (Q t) (ζ t) + inner ℝ (P t) (deriv ζ t))) -
        (∫ t in (0 : ℝ)..1, (inner ℝ (P t) (deriv ζ t) + inner ℝ (deriv P t) (ζ t))) =
        ∫ t in (0 : ℝ)..1, inner ℝ (D t) (ζ t) := by
      rw [← intervalIntegral.integral_sub hint1 hint_Pζ]
      refine intervalIntegral.integral_congr fun t _ => ?_
      simp only [D, inner_sub_left]
      ring
    linarith
  have hzero : ∫ t in (0 : ℝ)..1, (t * (1 - t)) * ‖D t‖ ^ 2 = 0 := by
    have h1 := hweak ζ hζ hζ0 hζ1
    rw [hibp] at h1
    have hcongr : (fun t : ℝ => inner ℝ (D t) (ζ t)) = fun t => (t * (1 - t)) * ‖D t‖ ^ 2 := by
      funext t
      simp only [ζ, real_inner_smul_right, real_inner_self_eq_norm_sq]
    rwa [hcongr] at h1
  have hf_cont : Continuous (fun t : ℝ => (t * (1 - t)) * ‖D t‖ ^ 2) :=
    (continuous_id.mul (continuous_const.sub continuous_id)).mul (hD.continuous.norm.pow 2)
  have hf_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (t * (1 - t)) * ‖D t‖ ^ 2 := fun t ht =>
    mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) (sq_nonneg _)
  have hD_zero_Ioo : ∀ t ∈ Ioo (0 : ℝ) 1, D t = 0 := by
    intro t ht
    by_contra hne
    have hpos : 0 < (t * (1 - t)) * ‖D t‖ ^ 2 :=
      mul_pos (mul_pos ht.1 (sub_pos.mpr ht.2)) (sq_pos_of_pos (norm_pos_iff.mpr hne))
    have hint_pos := intervalIntegral.integral_pos (f := fun s => (s * (1 - s)) * ‖D s‖ ^ 2)
      zero_lt_one hf_cont.continuousOn (fun s hs => hf_nonneg s (Ioc_subset_Icc_self hs))
      ⟨t, Ioo_subset_Icc_self ht, hpos⟩
    exact hint_pos.ne' hzero
  have hD_zero_Icc : ∀ t ∈ Icc (0 : ℝ) 1, D t = 0 := by
    have hcl : closure (Ioo (0 : ℝ) 1) = Icc (0 : ℝ) 1 := closure_Ioo zero_ne_one
    intro t ht
    rw [← hcl] at ht
    have hsub : Ioo (0 : ℝ) 1 ⊆ D ⁻¹' {0} := fun s hs => hD_zero_Ioo s hs
    exact (isClosed_singleton.preimage hD.continuous).closure_subset_iff.mpr hsub ht
  intro t ht
  have hDt : Q t = deriv P t := sub_eq_zero.mp (hD_zero_Icc t ht)
  rw [hDt]
  exact (hP.differentiable (by simp) t).hasDerivAt

private theorem ode_on_Icc_of_weak {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {K : V → BForm V} (hK : ContDiff ℝ ∞ K)
    (hsymm : ∀ z a b, BForm.bil (K z) a b = BForm.bil (K z) b a)
    {W : ℝ → V} (hW : ContDiff ℝ ∞ W)
    (hcrit : ∀ ζ : ℝ → V, ContDiff ℝ ∞ ζ → ζ 0 = 0 → ζ 1 = 0 →
      ∫ t in (0 : ℝ)..1, (BForm.bil (fderiv ℝ K (W t) (ζ t)) (deriv W t) (deriv W t) +
        BForm.bil (K (W t)) (deriv ζ t) (deriv W t) +
        BForm.bil (K (W t)) (deriv W t) (deriv ζ t)) = 0) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s => momentumMap K (W s) (deriv W s)) (forceVec K (W t) (deriv W t)) t := by
  have hW' : ContDiff ℝ ∞ (deriv W) := (contDiff_infty_iff_deriv.1 hW).2
  have hP : ContDiff ℝ ∞ fun t => momentumMap K (W t) (deriv W t) :=
    (contDiff_apply_pair (contDiff_momentumMap hK)).comp (hW.prodMk hW')
  have hQ : ContDiff ℝ ∞ fun t => forceVec K (W t) (deriv W t) :=
    ContDiff.comp (g := fun x : V × V => forceVec K x.1 x.2)
      (f := fun t => (W t, deriv W t)) (contDiff_forceVec hK) (hW.prodMk hW')
  refine hasDerivAt_of_fixed_ends_weak hP hQ fun ζ hζ hζ0 hζ1 => ?_
  have h2 := hcrit ζ hζ hζ0 hζ1
  simp only [energy_variation_eq hsymm] at h2
  rw [intervalIntegral.integral_const_mul] at h2
  exact (mul_eq_zero.1 h2).resolve_left two_ne_zero

private theorem IsGeodesicSegment.ode_on_Icc
    {n : ℕ} {M : ClosedManifold n} {g : SymTensor n M}
    (A : Ambient M) {γ : ℝ → M} (hγ : IsGeodesicSegment g γ) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s => momentumMap (A.metric g) (A.e.1 (γ s)) (deriv (fun r => A.e.1 (γ r)) s))
        (forceVec (A.metric g) (A.e.1 (γ t)) (deriv (fun r => A.e.1 (γ r)) t)) t := by
  have hW : ContDiff ℝ ∞ fun t => A.e.1 (γ t) := A.contDiff_embedding_comp hγ.smooth
  refine ode_on_Icc_of_weak (contDiff_metric_const A g) (A.bil_metric_symm g) hW fun ζ hζ hζ0 hζ1 => ?_
  let β : ContDiffBump (0 : ℝ) := ⟨2, 3, by positivity, by linarith⟩
  let ζ' : ℝ → Eu A.N := fun t => β t • ζ t
  have hζ' : ContDiff ℝ ∞ ζ' := β.contDiff.smul hζ
  have hcζ' : HasCompactSupport ζ' := β.hasCompactSupport.smul_right
  obtain ⟨C, hC⟩ := (hcζ'.isCompact.image hζ'.continuous).isBounded.exists_norm_le
  have hC' : ∀ t : ℝ, ‖ζ' t‖ ≤ max C 0 := fun t => by
    by_cases ht : t ∈ tsupport ζ'
    · exact (hC _ ⟨t, ht, rfl⟩).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport ht, norm_zero]
      exact le_max_right _ _
  obtain ⟨δ, hδ, hmem⟩ := A.exists_radius
  obtain ⟨θ, hθ, hθ0, hθ1, hθC⟩ := exists_bounded_time hδ (le_max_right C 0) (Eu A.N)
  have hmem' : ∀ s t, A.e.1 (γ t) + θ s • ζ' t ∈ A.O₁ := fun s t =>
    hmem _ _ (hθC s _ (hC' t))
  have hE : ContDiff ℝ ∞ fun x : ℝ × ℝ => A.e.1 (γ x.2) + θ x.1 • ζ' x.2 :=
    (hW.comp contDiff_snd).add ((hθ.comp contDiff_fst).smul (hζ'.comp contDiff_snd))
  obtain ⟨D, hD₁, hD₂⟩ := A.exists_energy_variation g hE (fun x => hmem' x.1 x.2)
    fun t => by simp only [hθ0, zero_smul, add_zero, A.q_embedding]
  have hζ'_eq : ∀ t, |t| ≤ 2 → ζ' t = ζ t := fun t ht => by
    have hball : t ∈ Metric.closedBall (0 : ℝ) β.rIn := by
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
      exact ht
    simp only [ζ', β.one_of_mem_closedBall hball, one_smul]
  have hζ'0 : ζ' 0 = 0 := by rw [hζ'_eq 0 (by norm_num), hζ0]
  have hζ'1 : ζ' 1 = 0 := by rw [hζ'_eq 1 (by norm_num), hζ1]
  have h1 := hγ.critical (fun x => A.ρ (A.e.1 (γ x.2) + θ x.1 • ζ' x.2))
    (A.contMDiff_ρ_comp hE fun x => hmem' x.1 x.2)
    (fun t => by simp only [hθ0, zero_smul, add_zero, A.retract])
    fun s => ⟨by simp only [hζ'0, smul_zero, add_zero, A.retract],
              by simp only [hζ'1, smul_zero, add_zero, A.retract]⟩
  rw [hD₁.unique h1] at hD₂
  have hvar := (hasDerivAt_energy_add_smul (contDiff_metric_const A g) hW hζ' hθ hθ0 hθ1).unique hD₂
  have hderiv_eq : ∀ t ∈ Icc (0 : ℝ) 1, deriv ζ' t = deriv ζ t := by
    intro t ht
    refine Filter.EventuallyEq.deriv_eq ?_
    rw [Filter.eventuallyEq_iff_exists_mem]
    refine ⟨Ioo (-1 : ℝ) 2, Ioo_mem_nhds (by linarith [ht.1]) (by linarith [ht.2]), fun r hr => ?_⟩
    exact hζ'_eq r (abs_le.mpr ⟨by linarith [hr.1], by linarith [hr.2]⟩)
  refine (intervalIntegral.integral_congr fun t ht => ?_).trans hvar
  rw [uIcc_of_le zero_le_one] at ht
  have hzt : ζ' t = ζ t := hζ'_eq t (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  rw [hzt, hderiv_eq t ht]

/-- Helper: ambient velocity of a smooth curve `γ` equals `d(A.e)(γ'(t))`. -/
private theorem mfderiv_ambient_curve {n : ℕ} {M : ClosedManifold n}
    (A : Ambient M) {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ) (𝓡 n) ∞ γ) (t : ℝ) :
    mfderiv (𝓡 n) (𝓡 A.N) A.e.1 (γ t) (mfderiv 𝓘(ℝ) (𝓡 n) γ t (1 : ℝ)) =
      deriv (fun s => A.e.1 (γ s)) t := by
  have hW : ContDiff ℝ ∞ fun s => A.e.1 (γ s) := A.contDiff_embedding_comp hγ
  have hc := mfderiv_comp_apply t (A.e.2.1.mdifferentiableAt (by simp))
    (hγ.mdifferentiableAt (by simp)) (1 : ℝ)
  rw [← hc]
  have hfd : fderiv ℝ (fun s => A.e.1 (γ s)) t (1 : ℝ) = deriv (fun s => A.e.1 (γ s)) t := by
    simp [((hW.differentiable (by simp) t).hasDerivAt.hasFDerivAt.fderiv)]
  change (mfderiv 𝓘(ℝ) (𝓡 A.N) (fun s => A.e.1 (γ s)) t) (1 : ℝ) = _
  rw [mfderiv_eq_fderiv]
  exact hfd

/-- Tangent lines coincide iff ambient embedded points coincide and velocities are proportional. -/
private theorem curvePlane_eq_of_smul {n : ℕ} {M : ClosedManifold n}
    (A : Ambient M) {γ₁ γ₂ : ℝ → M}
    (hγ₁ : ContMDiff 𝓘(ℝ) (𝓡 n) ∞ γ₁) (hγ₂ : ContMDiff 𝓘(ℝ) (𝓡 n) ∞ γ₂)
    {s₁ s₂ : ℝ} (hpt : γ₁ s₁ = γ₂ s₂) {μ : ℝ} (hμ : μ ≠ 0)
    (hvel : deriv (fun t => A.e.1 (γ₂ t)) s₂ = μ • deriv (fun t => A.e.1 (γ₁ t)) s₁) :
    curvePlane γ₁ s₁ = curvePlane γ₂ s₂ := by
  have hmk : ∀ {x y : M} (hxy : x = y)
      {L₁ : ℝ →L[ℝ] TangentSpace (𝓡 n) x} {L₂ : ℝ →L[ℝ] TangentSpace (𝓡 n) y},
      mfderiv (𝓡 n) (𝓡 A.N) A.e.1 x (L₁ (1 : ℝ)) = deriv (fun t => A.e.1 (γ₁ t)) s₁ →
      mfderiv (𝓡 n) (𝓡 A.N) A.e.1 y (L₂ (1 : ℝ)) = deriv (fun t => A.e.1 (γ₂ t)) s₂ →
      (⟨x, L₁.range⟩ : Plane n M) = ⟨y, L₂.range⟩ := by
    rintro x _ rfl L₁ L₂ h1 h2
    have hL : L₂ (1 : ℝ) = μ • L₁ (1 : ℝ) := by
      apply A.e.2.2.2 x
      rw [map_smul, h1, h2, hvel]
      rfl
    congr 1
    ext v
    simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe]
    constructor
    · rintro ⟨r, rfl⟩
      refine ⟨r / μ, ?_⟩
      have ha : L₂ (r / μ) = (r / μ) • L₂ (1 : ℝ) := by
        simpa [smul_eq_mul, mul_one] using L₂.map_smul (r / μ) (1 : ℝ)
      have hb : L₁ r = r • L₁ (1 : ℝ) := by
        simpa [smul_eq_mul, mul_one] using L₁.map_smul r (1 : ℝ)
      rw [ha, hb, hL, smul_smul, div_mul_cancel₀ r hμ]
    · rintro ⟨r, rfl⟩
      refine ⟨r * μ, ?_⟩
      have ha : L₂ r = r • L₂ (1 : ℝ) := by
        simpa [smul_eq_mul, mul_one] using L₂.map_smul r (1 : ℝ)
      have hb : L₁ (r * μ) = (r * μ) • L₁ (1 : ℝ) := by
        simpa [smul_eq_mul, mul_one] using L₁.map_smul (r * μ) (1 : ℝ)
      rw [hb, ha, hL, smul_smul]
  exact hmk hpt (mfderiv_ambient_curve A hγ₁ s₁) (mfderiv_ambient_curve A hγ₂ s₂)

/-- **Geodesic segment uniqueness on overlapping intervals.** If two geodesic segments have the
same point and tangent line at `(s₁, s₂) ∈ [0, 1]²`, then there is `μ ≠ 0` such that on the
entire overlap where `s₁ + μ u ∈ [0, 1]` and `s₂ + u ∈ [0, 1]`, they coincide with matching
tangent lines. -/
private theorem IsGeodesicSegment.eq_on_overlap
    {n : ℕ} {M : ClosedManifold n} {g : SymTensor n M} (hg : g ∈ Met n M)
    {γ₁ γ₂ : ℝ → M} (hγ₁ : IsGeodesicSegment g γ₁) (hγ₂ : IsGeodesicSegment g γ₂)
    {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ Icc (0 : ℝ) 1) (hs₂ : s₂ ∈ Icc (0 : ℝ) 1)
    (hplane : curvePlane γ₁ s₁ = curvePlane γ₂ s₂) :
    ∃ μ : ℝ, μ ≠ 0 ∧
      deriv (fun t => (canonicalAmbient M).e.1 (γ₂ t)) s₂ =
        μ • deriv (fun t => (canonicalAmbient M).e.1 (γ₁ t)) s₁ ∧
      ∀ u : ℝ,
      s₁ + μ * u ∈ Icc (0 : ℝ) 1 → s₂ + u ∈ Icc (0 : ℝ) 1 →
        γ₂ (s₂ + u) = γ₁ (s₁ + μ * u) ∧
        curvePlane γ₁ (s₁ + μ * u) = curvePlane γ₂ (s₂ + u) := by
  let A := canonicalAmbient M
  obtain ⟨c, hc, hpos⟩ := A.exists_metric_pos hg
  obtain ⟨l₁, hl₁, hsp₁⟩ := hγ₁.speed
  obtain ⟨l₂, hl₂, hsp₂⟩ := hγ₂.speed
  obtain ⟨hpt, μ, hμ_vel⟩ := exists_smul_of_curvePlane_eq A.e hγ₁.smooth hγ₂.smooth hplane
  have hμ_sq : (μ * l₁) ^ 2 = l₂ ^ 2 := by
    have h1 := A.bil_metric_embedding g hγ₁.smooth s₁
    have h2 := A.bil_metric_embedding g hγ₂.smooth s₂
    rw [hsp₁] at h1
    rw [hsp₂, hμ_vel, ← hpt] at h2
    simp only [map_smul, smul_apply, smul_eq_mul] at h2
    rw [h1] at h2
    linear_combination h2
  have hμ_ne : μ ≠ 0 := by
    intro h0
    rw [h0, zero_mul, zero_pow (by norm_num)] at hμ_sq
    exact (sq_pos_of_pos hl₂).ne hμ_sq
  refine ⟨μ, hμ_ne, hμ_vel, fun u hu₁ hu₂ => ?_⟩
  let a : ℝ := min 0 u
  let b : ℝ := max 0 u
  have ha0 : a ≤ 0 := min_le_left 0 u
  have hb0 : 0 ≤ b := le_max_left 0 u
  have hu_mem : u ∈ Icc a b := ⟨min_le_right 0 u, le_max_right 0 u⟩
  have hmem₁ : ∀ r ∈ Icc a b, s₁ + μ * r ∈ Icc (0 : ℝ) 1 := by
    intro r hr
    have hconv : Icc a b = uIcc 0 u := by simp [a, b, uIcc]
    have hseg : (s₁ + μ * r) ∈ uIcc (s₁ + μ * 0) (s₁ + μ * u) := by
      rw [hconv] at hr
      rcases le_or_gt 0 u with h0u | hu0
      · rw [uIcc_of_le h0u] at hr
        rcases le_or_gt 0 μ with h0μ | hμ0
        · rw [uIcc_of_le (by nlinarith)]
          exact ⟨by nlinarith [hr.1], by nlinarith [hr.2]⟩
        · rw [uIcc_of_ge (by nlinarith)]
          exact ⟨by nlinarith [hr.2], by nlinarith [hr.1]⟩
      · rw [uIcc_of_ge hu0.le] at hr
        rcases le_or_gt 0 μ with h0μ | hμ0
        · rw [uIcc_of_ge (by nlinarith)]
          exact ⟨by nlinarith [hr.1], by nlinarith [hr.2]⟩
        · rw [uIcc_of_le (by nlinarith)]
          exact ⟨by nlinarith [hr.2], by nlinarith [hr.1]⟩
    have h0' : s₁ + μ * 0 ∈ Icc (0 : ℝ) 1 := by simpa using hs₁
    exact uIcc_subset_Icc h0' hu₁ hseg
  have hmem₂ : ∀ r ∈ Icc a b, s₂ + r ∈ Icc (0 : ℝ) 1 := by
    intro r hr
    have hconv : Icc a b = uIcc 0 u := by simp [a, b, uIcc]
    rw [hconv] at hr
    have hseg : s₂ + r ∈ uIcc (s₂ + 0) (s₂ + u) := by
      rcases le_or_gt 0 u with h0u | hu0
      · rw [uIcc_of_le h0u] at hr
        rw [uIcc_of_le (by linarith)]
        exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
      · rw [uIcc_of_ge hu0.le] at hr
        rw [uIcc_of_ge (by linarith)]
        exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have h0' : s₂ + 0 ∈ Icc (0 : ℝ) 1 := by simpa using hs₂
    exact uIcc_subset_Icc h0' hu₂ hseg
  let K := A.metric g
  have hK : ContDiff ℝ ∞ K := contDiff_metric_const A g
  let W₁ : ℝ → Eu A.N := fun t => A.e.1 (γ₁ t)
  let W₂ : ℝ → Eu A.N := fun t => A.e.1 (γ₂ t)
  have hW₁ : ContDiff ℝ ∞ W₁ := A.contDiff_embedding_comp hγ₁.smooth
  have hW₂ : ContDiff ℝ ∞ W₂ := A.contDiff_embedding_comp hγ₂.smooth
  let Y₁ : ℝ → Eu A.N := fun r => W₁ (s₁ + μ * r)
  let Y₂ : ℝ → Eu A.N := fun r => W₂ (s₂ + r)
  have hY₁ : ContDiff ℝ ∞ Y₁ := hW₁.comp (by fun_prop)
  have hY₂ : ContDiff ℝ ∞ Y₂ := hW₂.comp (by fun_prop)
  have hY₁_d : ∀ r, deriv Y₁ r = μ • deriv W₁ (s₁ + μ * r) := fun r => by
    have hlin : HasDerivAt (fun x : ℝ => s₁ + μ * x) μ r := by
      simpa using ((hasDerivAt_id r).const_mul μ).const_add s₁
    exact (((hW₁.differentiable (by simp) _).hasDerivAt).scomp r hlin).deriv
  have hY₂_d : ∀ r, deriv Y₂ r = deriv W₂ (s₂ + r) := fun r => by
    have hlin : HasDerivAt (fun x : ℝ => s₂ + x) 1 r := by
      simpa using (hasDerivAt_id r).const_add s₂
    have hd := (((hW₂.differentiable (by simp) _).hasDerivAt).scomp r hlin).deriv
    change deriv Y₂ r = (1 : ℝ) • deriv W₂ (s₂ + r) at hd
    simpa only [one_smul] using hd
  let X₁ : ℝ → Eu A.N × Eu A.N := fun r => (Y₁ r, momentumMap K (Y₁ r) (deriv Y₁ r))
  let X₂ : ℝ → Eu A.N × Eu A.N := fun r => (Y₂ r, momentumMap K (Y₂ r) (deriv Y₂ r))
  have hX₁_cont : ContinuousOn X₁ (Icc a b) :=
    (hY₁.continuous.prodMk (((contDiff_apply_pair (contDiff_momentumMap hK)).comp
      (hY₁.prodMk (contDiff_infty_iff_deriv.1 hY₁).2)).continuous)).continuousOn
  have hX₂_cont : ContinuousOn X₂ (Icc a b) :=
    (hY₂.continuous.prodMk (((contDiff_apply_pair (contDiff_momentumMap hK)).comp
      (hY₂.prodMk (contDiff_infty_iff_deriv.1 hY₂).2)).continuous)).continuousOn
  have hX₁_ode : ∀ r ∈ Icc a b, HasDerivAt X₁ (hamiltonField K (X₁ r)) r := by
    intro r hr
    have hlin : HasDerivAt (fun x : ℝ => s₁ + μ * x) μ r := by
      simpa using ((hasDerivAt_id r).const_mul μ).const_add s₁
    have h1 : HasDerivAt Y₁ (deriv Y₁ r) r := (hY₁.differentiable (by simp) r).hasDerivAt
    have h2 := ((hγ₁.ode_on_Icc A (s₁ + μ * r) (hmem₁ r hr)).scomp r hlin).const_smul μ
    have h2' : HasDerivAt (fun x => momentumMap K (Y₁ x) (deriv Y₁ x))
        (forceVec K (Y₁ r) (deriv Y₁ r)) r := by
      have hfn : (fun x => μ • momentumMap K (W₁ (s₁ + μ * x)) (deriv W₁ (s₁ + μ * x))) =
          (fun x => momentumMap K (Y₁ x) (deriv Y₁ x)) := by
        funext x; simp only [Y₁, hY₁_d, map_smul]
      have hval : μ • (μ • forceVec K (W₁ (s₁ + μ * r)) (deriv W₁ (s₁ + μ * r))) =
          forceVec K (Y₁ r) (deriv Y₁ r) := by
        simp only [Y₁, hY₁_d, forceVec_smul]
      rw [← hfn, ← hval]
      exact h2
    have hv1 : velocityMap K (Y₁ r) (momentumMap K (Y₁ r) (deriv Y₁ r)) = deriv Y₁ r :=
      (velocityMap_momentumMap hc hpos (Y₁ r) (deriv Y₁ r)).1
    have hham : hamiltonField K (X₁ r) = (deriv Y₁ r, forceVec K (Y₁ r) (deriv Y₁ r)) := by
      dsimp only [X₁, hamiltonField]
      rw [hv1]
    rw [hham]
    exact h1.prodMk h2'
  have hX₂_ode : ∀ r ∈ Icc a b, HasDerivAt X₂ (hamiltonField K (X₂ r)) r := by
    intro r hr
    have hlin : HasDerivAt (fun x : ℝ => s₂ + x) 1 r := by
      simpa using (hasDerivAt_id r).const_add s₂
    have h1 : HasDerivAt Y₂ (deriv Y₂ r) r := (hY₂.differentiable (by simp) r).hasDerivAt
    have h2 := (hγ₂.ode_on_Icc A (s₂ + r) (hmem₂ r hr)).scomp r hlin
    have h2' : HasDerivAt (fun x => momentumMap K (Y₂ x) (deriv Y₂ x))
        (forceVec K (Y₂ r) (deriv Y₂ r)) r := by
      have hfn : (fun x => momentumMap K (W₂ (s₂ + x)) (deriv W₂ (s₂ + x))) =
          (fun x => momentumMap K (Y₂ x) (deriv Y₂ x)) := by
        funext x; simp only [Y₂, hY₂_d]
      have hval : (1 : ℝ) • forceVec K (W₂ (s₂ + r)) (deriv W₂ (s₂ + r)) =
          forceVec K (Y₂ r) (deriv Y₂ r) := by
        simp only [Y₂, hY₂_d, one_smul]
      rw [← hfn, ← hval]
      exact h2
    have hv2 : velocityMap K (Y₂ r) (momentumMap K (Y₂ r) (deriv Y₂ r)) = deriv Y₂ r :=
      (velocityMap_momentumMap hc hpos (Y₂ r) (deriv Y₂ r)).1
    have hham : hamiltonField K (X₂ r) = (deriv Y₂ r, forceVec K (Y₂ r) (deriv Y₂ r)) := by
      dsimp only [X₂, hamiltonField]
      rw [hv2]
    rw [hham]
    exact h1.prodMk h2'
  have hX0 : X₁ 0 = X₂ 0 := by
    apply Prod.ext
    · simp only [X₁, X₂, Y₁, Y₂, mul_zero, add_zero]; exact hpt
    · change momentumMap K (Y₁ 0) (deriv Y₁ 0) = momentumMap K (Y₂ 0) (deriv Y₂ 0)
      have h1 : Y₁ 0 = Y₂ 0 := by simp only [Y₁, Y₂, mul_zero, add_zero]; exact hpt
      have h2 : deriv Y₁ 0 = deriv Y₂ 0 := by
        rw [hY₁_d, hY₂_d, mul_zero, add_zero, add_zero]
        exact hμ_vel.symm
      rw [h1, h2]
  have hXu := eq_of_smooth_ode_on_Icc (contDiff_hamiltonField hK hc hpos) ha0 hb0
    hX₁_cont hX₂_cont hX₁_ode hX₂_ode hX0 u hu_mem
  have hpt_u : γ₂ (s₂ + u) = γ₁ (s₁ + μ * u) :=
    A.e.2.2.1 (congrArg Prod.fst hXu).symm
  have hmom_u : momentumMap K (Y₁ u) (deriv Y₁ u) = momentumMap K (Y₂ u) (deriv Y₂ u) :=
    congrArg Prod.snd hXu
  have hvel_u : deriv W₂ (s₂ + u) = μ • deriv W₁ (s₁ + μ * u) := by
    have h1 := (velocityMap_momentumMap hc hpos (Y₁ u) (deriv Y₁ u)).1
    have h2 := (velocityMap_momentumMap hc hpos (Y₂ u) (deriv Y₂ u)).1
    have hYeq : Y₁ u = Y₂ u := congrArg Prod.fst hXu
    rw [hmom_u, hYeq] at h1
    have hdeq : deriv Y₁ u = deriv Y₂ u := h1.symm.trans h2
    rw [hY₁_d, hY₂_d] at hdeq
    exact hdeq.symm
  exact ⟨hpt_u, curvePlane_eq_of_smul A hγ₁.smooth hγ₂.smooth hpt_u.symm hμ_ne hvel_u⟩

/-! ### Step 4: Local injectivity, finite transversal intersections, and finite arc decomposition -/

private theorem exists_local_inj_geodesic {n : ℕ} {M : ClosedManifold n} {g : SymTensor n M}
    {γ : ℝ → M} (hγ : IsGeodesicSegment g γ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s t : ℝ, s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 →
      |s - t| ≤ δ → γ s = γ t → s = t := by
  let A := canonicalAmbient M
  let W : ℝ → Eu A.N := fun t => A.e.1 (γ t)
  have hW : ContDiff ℝ ∞ W := A.contDiff_embedding_comp hγ.smooth
  have hW'_ne : ∀ t : ℝ, deriv W t ≠ 0 := by
    intro t h0
    have hmf := mfderiv_ambient_curve A hγ.smooth t
    rw [h0] at hmf
    exact hγ.velocity_ne_zero t (A.e.2.2.2 (γ t) (by rw [map_zero]; exact hmf))
  by_contra hno
  push Not at hno
  have hseq : ∀ k : ℕ, ∃ s t : ℝ, s ∈ Icc (0 : ℝ) 1 ∧ t ∈ Icc (0 : ℝ) 1 ∧
      |s - t| ≤ 1 / ((k : ℝ) + 1) ∧ γ s = γ t ∧ s ≠ t := fun k => hno _ (by positivity)
  choose s t hs ht hdist heq hne using hseq
  obtain ⟨s₀, hs₀, φ, hφ_mono, hφ_lim⟩ := isCompact_Icc.tendsto_subseq hs
  have ht_lim : Tendsto (fun k => t (φ k)) atTop (𝓝 s₀) := by
    have hdiff0 : Tendsto (fun k => t (φ k) - s (φ k)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun k => 1 / (((φ k : ℕ) : ℝ) + 1)) (fun k => ?_) ?_
      · rw [Real.norm_eq_abs, abs_sub_comm]; exact hdist (φ k)
      · exact tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
    simpa using hdiff0.add hφ_lim
  have hstrict : HasStrictDerivAt W (deriv W s₀) s₀ :=
    (hW.contDiffAt (x := s₀)).hasStrictDerivAt (by simp)
  have ho := hstrict.isLittleO
  have hpair : Tendsto (fun k => (t (φ k), s (φ k))) atTop (𝓝 (s₀, s₀)) :=
    ht_lim.prodMk_nhds hφ_lim
  have hderiv0 : deriv W s₀ = 0 := by
    rw [← norm_eq_zero]
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (norm_nonneg _)
    rw [zero_add]
    rw [Asymptotics.isLittleO_iff] at ho
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hpair.eventually (ho hε))
    have h1 := hN N le_rfl
    have hW_eq : W (t (φ N)) = W (s (φ N)) := congrArg A.e.1 (heq (φ N)).symm
    simp only [ContinuousLinearMap.toSpanSingleton_apply, hW_eq, sub_self, zero_sub, norm_neg,
      norm_smul, Real.norm_eq_abs] at h1
    have hne_N : 0 < |t (φ N) - s (φ N)| := abs_pos.mpr (sub_ne_zero.mpr (hne (φ N)).symm)
    rw [mul_comm] at h1
    exact le_of_mul_le_mul_right h1 hne_N
  exact hW'_ne s₀ hderiv0

private theorem finite_transversal_intersections
    {n : ℕ} {M : ClosedManifold n} {g : SymTensor n M} (hg : g ∈ Met n M)
    {γ₁ γ₂ : ℝ → M} (hγ₁ : IsGeodesicSegment g γ₁) (hγ₂ : IsGeodesicSegment g γ₂) :
    ({p : ℝ × ℝ | p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ Icc (0 : ℝ) 1 ∧
      γ₁ p.1 = γ₂ p.2 ∧ curvePlane γ₁ p.1 ≠ curvePlane γ₂ p.2}).Finite := by
  let A := canonicalAmbient M
  let W₁ : ℝ → Eu A.N := fun t => A.e.1 (γ₁ t)
  let W₂ : ℝ → Eu A.N := fun t => A.e.1 (γ₂ t)
  have hW₁ : ContDiff ℝ ∞ W₁ := A.contDiff_embedding_comp hγ₁.smooth
  have hW₂ : ContDiff ℝ ∞ W₂ := A.contDiff_embedding_comp hγ₂.smooth
  have hW₁'_ne : ∀ t : ℝ, deriv W₁ t ≠ 0 := by
    intro t h0
    have hmf := mfderiv_ambient_curve A hγ₁.smooth t
    rw [h0] at hmf
    exact hγ₁.velocity_ne_zero t (A.e.2.2.2 (γ₁ t) (by rw [map_zero]; exact hmf))
  have hW₂'_ne : ∀ t : ℝ, deriv W₂ t ≠ 0 := by
    intro t h0
    have hmf := mfderiv_ambient_curve A hγ₂.smooth t
    rw [h0] at hmf
    exact hγ₂.velocity_ne_zero t (A.e.2.2.2 (γ₂ t) (by rw [map_zero]; exact hmf))
  obtain ⟨δ₁, hδ₁, hinj₁⟩ := exists_local_inj_geodesic hγ₁
  let T : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ Icc (0 : ℝ) 1 ∧
    γ₁ p.1 = γ₂ p.2 ∧ curvePlane γ₁ p.1 ≠ curvePlane γ₂ p.2}
  by_contra hinf
  have hTinf : T.Infinite := hinf
  let embT : ℕ ↪ T := hTinf.natEmbedding
  let p : ℕ → ℝ × ℝ := fun k => (embT k).1
  have hp_mem : ∀ k, p k ∈ T := fun k => (embT k).2
  have hp_inj : Function.Injective p := fun k₁ k₂ h => embT.injective (Subtype.ext h)
  have hp_box : ∀ k, p k ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := fun k => ⟨(hp_mem k).1, (hp_mem k).2.1⟩
  obtain ⟨⟨s₀, t₀⟩, ⟨hs₀, ht₀⟩, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_Icc.prod isCompact_Icc).tendsto_subseq hp_box
  let s : ℕ → ℝ := fun k => (p (φ k)).1
  let t : ℕ → ℝ := fun k => (p (φ k)).2
  have hs_lim : Tendsto s atTop (𝓝 s₀) := (continuous_fst.tendsto _).comp hφ_lim
  have ht_lim : Tendsto t atTop (𝓝 t₀) := (continuous_snd.tendsto _).comp hφ_lim
  have hpt₀ : γ₁ s₀ = γ₂ t₀ :=
    tendsto_nhds_unique (hγ₁.smooth.continuous.tendsto s₀ |>.comp hs_lim)
      ((hγ₂.smooth.continuous.tendsto t₀ |>.comp ht_lim).congr fun k => (hp_mem (φ k)).2.2.1.symm)
  -- Since `p ∘ φ` is injective, for all large `k`, `(s k, t k) ≠ (s₀, t₀)`
  have hne_ev : ∀ᶠ k in atTop, (s k, t k) ≠ (s₀, t₀) := by
    by_cases hex : ∃ k₀, (s k₀, t k₀) = (s₀, t₀)
    · rcases hex with ⟨k₀, hk₀⟩
      refine Filter.eventually_atTop.mpr ⟨k₀ + 1, fun k hk heq => ?_⟩
      have h1 : p (φ k) = p (φ k₀) := heq.trans hk₀.symm
      have h2 := hφ_mono.injective (hp_inj h1)
      omega
    · push Not at hex
      exact Eventually.of_forall hex
  let rk : ℕ → ℝ := fun k => max |s k - s₀| |t k - t₀|
  have hrk_pos : ∀ᶠ k in atTop, 0 < rk k := by
    filter_upwards [hne_ev] with k hk
    by_contra hnp
    have h0 : rk k ≤ 0 := not_lt.mp hnp
    have h1 : |s k - s₀| ≤ 0 := le_trans (le_max_left _ _) h0
    have h2 : |t k - t₀| ≤ 0 := le_trans (le_max_right _ _) h0
    have hs' : s k = s₀ := sub_eq_zero.mp (abs_nonpos_iff.mp h1)
    have ht' : t k = t₀ := sub_eq_zero.mp (abs_nonpos_iff.mp h2)
    exact hk (Prod.ext hs' ht')
  let ab : ℕ → ℝ × ℝ := fun k => ((s k - s₀) / rk k, (t k - t₀) / rk k)
  have hab_box : ∀ k, ab k ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := by
    intro k
    by_cases hpos : 0 < rk k
    · constructor
      · exact abs_le.mp (by
          rw [abs_div, abs_of_pos hpos]
          exact (div_le_one hpos).mpr (le_max_left _ _))
      · exact abs_le.mp (by
          rw [abs_div, abs_of_pos hpos]
          exact (div_le_one hpos).mpr (le_max_right _ _))
    · have hr0 : rk k = 0 := le_antisymm (not_lt.mp hpos) (le_max_of_le_left (abs_nonneg _))
      simp [ab, hr0]
  obtain ⟨⟨α, β⟩, _, ψ, hψ_mono, hψ_lim⟩ :=
    (isCompact_Icc.prod isCompact_Icc).tendsto_subseq hab_box
  have hα_lim : Tendsto (fun k => (s (ψ k) - s₀) / rk (ψ k)) atTop (𝓝 α) :=
    (continuous_fst.tendsto _).comp hψ_lim
  have hβ_lim : Tendsto (fun k => (t (ψ k) - t₀) / rk (ψ k)) atTop (𝓝 β) :=
    (continuous_snd.tendsto _).comp hψ_lim
  have hmax1 : max |α| |β| = 1 := by
    have hlim : Tendsto (fun k => max |(s (ψ k) - s₀) / rk (ψ k)| |(t (ψ k) - t₀) / rk (ψ k)|)
        atTop (𝓝 (max |α| |β|)) :=
      (hα_lim.abs).max (hβ_lim.abs)
    have hev1 : ∀ᶠ k in atTop, max |(s (ψ k) - s₀) / rk (ψ k)| |(t (ψ k) - t₀) / rk (ψ k)| = 1 := by
      filter_upwards [hψ_mono.tendsto_atTop.eventually hrk_pos] with k hk
      rw [abs_div, abs_div, abs_of_pos hk]
      rcases le_total |s (ψ k) - s₀| |t (ψ k) - t₀| with hle | hle
      · have hmax : rk (ψ k) = |t (ψ k) - t₀| := max_eq_right hle
        rw [max_eq_right (div_le_div_of_nonneg_right hle hk.le), ← hmax, div_self hk.ne']
      · have hmax : rk (ψ k) = |s (ψ k) - s₀| := max_eq_left hle
        rw [max_eq_left (div_le_div_of_nonneg_right hle hk.le), ← hmax, div_self hk.ne']
    exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hev1.mono fun _ h => h.symm))
  -- From `W₁ (s k) - W₁ s₀ = W₂ (t k) - W₂ t₀`, divide by `rk k` to get `α • deriv W₁ s₀ = β • deriv W₂ t₀`
  have hrel : α • deriv W₁ s₀ = β • deriv W₂ t₀ := by
    have h1_d : HasDerivAt W₁ (deriv W₁ s₀) s₀ := (hW₁.differentiable (by simp) s₀).hasDerivAt
    have h2_d : HasDerivAt W₂ (deriv W₂ t₀) t₀ := (hW₂.differentiable (by simp) t₀).hasDerivAt
    have hlim1 : Tendsto (fun k => (rk (ψ k))⁻¹ • (W₁ (s (ψ k)) - W₁ s₀)) atTop
        (𝓝 (α • deriv W₁ s₀)) := by
      have hdiff0 : Tendsto (fun k => (rk (ψ k))⁻¹ •
          (W₁ (s (ψ k)) - W₁ s₀ - (s (ψ k) - s₀) • deriv W₁ s₀)) atTop (𝓝 0) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        have ho := h1_d.isLittleO
        rw [Asymptotics.isLittleO_iff] at ho
        have hs_sub : Tendsto (fun k => s (ψ k)) atTop (𝓝 s₀) := hs_lim.comp hψ_mono.tendsto_atTop
        obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
          ((hs_sub.eventually (ho (half_pos hε))).and (hψ_mono.tendsto_atTop.eventually hrk_pos))
        refine ⟨N, fun k hk => ?_⟩
        rcases hN k hk with ⟨hlo, hpos⟩
        rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos]
        have hle : ‖W₁ (s (ψ k)) - W₁ s₀ - (s (ψ k) - s₀) • deriv W₁ s₀‖ ≤
            (ε / 2) * rk (ψ k) := by
          refine hlo.trans (mul_le_mul_of_nonneg_left ?_ (half_pos hε).le)
          rw [Real.norm_eq_abs]
          exact le_max_left |s (ψ k) - s₀| |t (ψ k) - t₀|
        calc (rk (ψ k))⁻¹ * ‖W₁ (s (ψ k)) - W₁ s₀ - (s (ψ k) - s₀) • deriv W₁ s₀‖
            ≤ (rk (ψ k))⁻¹ * ((ε / 2) * rk (ψ k)) :=
              mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hpos.le)
          _ = ε / 2 := by field_simp [hpos.ne']
          _ < ε := half_lt_self hε
      have hmain : Tendsto (fun k => ((s (ψ k) - s₀) / rk (ψ k)) • deriv W₁ s₀) atTop
          (𝓝 (α • deriv W₁ s₀)) := hα_lim.smul_const _
      have hsum := hdiff0.add hmain
      rw [zero_add] at hsum
      refine hsum.congr fun k => ?_
      rw [smul_sub, smul_smul, inv_mul_eq_div, sub_add_cancel]
    have hlim2 : Tendsto (fun k => (rk (ψ k))⁻¹ • (W₂ (t (ψ k)) - W₂ t₀)) atTop
        (𝓝 (β • deriv W₂ t₀)) := by
      have hdiff0 : Tendsto (fun k => (rk (ψ k))⁻¹ •
          (W₂ (t (ψ k)) - W₂ t₀ - (t (ψ k) - t₀) • deriv W₂ t₀)) atTop (𝓝 0) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        have ho := h2_d.isLittleO
        rw [Asymptotics.isLittleO_iff] at ho
        have ht_sub : Tendsto (fun k => t (ψ k)) atTop (𝓝 t₀) := ht_lim.comp hψ_mono.tendsto_atTop
        obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
          ((ht_sub.eventually (ho (half_pos hε))).and (hψ_mono.tendsto_atTop.eventually hrk_pos))
        refine ⟨N, fun k hk => ?_⟩
        rcases hN k hk with ⟨hlo, hpos⟩
        rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos]
        have hle : ‖W₂ (t (ψ k)) - W₂ t₀ - (t (ψ k) - t₀) • deriv W₂ t₀‖ ≤
            (ε / 2) * rk (ψ k) := by
          refine hlo.trans (mul_le_mul_of_nonneg_left ?_ (half_pos hε).le)
          rw [Real.norm_eq_abs]
          exact le_max_right |s (ψ k) - s₀| |t (ψ k) - t₀|
        calc (rk (ψ k))⁻¹ * ‖W₂ (t (ψ k)) - W₂ t₀ - (t (ψ k) - t₀) • deriv W₂ t₀‖
            ≤ (rk (ψ k))⁻¹ * ((ε / 2) * rk (ψ k)) :=
              mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hpos.le)
          _ = ε / 2 := by field_simp [hpos.ne']
          _ < ε := half_lt_self hε
      have hmain : Tendsto (fun k => ((t (ψ k) - t₀) / rk (ψ k)) • deriv W₂ t₀) atTop
          (𝓝 (β • deriv W₂ t₀)) := hβ_lim.smul_const _
      have hsum := hdiff0.add hmain
      rw [zero_add] at hsum
      refine hsum.congr fun k => ?_
      rw [smul_sub, smul_smul, inv_mul_eq_div, sub_add_cancel]
    have heq_fn : (fun k => (rk (ψ k))⁻¹ • (W₁ (s (ψ k)) - W₁ s₀)) =
        (fun k => (rk (ψ k))⁻¹ • (W₂ (t (ψ k)) - W₂ t₀)) := by
      funext k
      have h1 : W₁ (s (ψ k)) = W₂ (t (ψ k)) := congrArg A.e.1 (hp_mem (φ (ψ k))).2.2.1
      have h2 : W₁ s₀ = W₂ t₀ := congrArg A.e.1 hpt₀
      rw [h1, h2]
    rw [heq_fn] at hlim1
    exact tendsto_nhds_unique hlim1 hlim2
  have hα_ne : α ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hrel
    have hβ0 : β = 0 := (smul_eq_zero.mp hrel.symm).resolve_right (hW₂'_ne t₀)
    simp [h0, hβ0] at hmax1
  have hβ_ne : β ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hrel
    have hα0 : α = 0 := (smul_eq_zero.mp hrel).resolve_right (hW₁'_ne s₀)
    simp [h0, hα0] at hmax1
  have hvel₀ : deriv W₂ t₀ = (α / β) • deriv W₁ s₀ := by
    rw [div_eq_inv_mul, mul_smul, hrel, inv_smul_smul₀ hβ_ne]
  have hplane₀ : curvePlane γ₁ s₀ = curvePlane γ₂ t₀ :=
    curvePlane_eq_of_smul A hγ₁.smooth hγ₂.smooth hpt₀ (div_ne_zero hα_ne hβ_ne) hvel₀
  obtain ⟨μ, hμ_ne, hμ_vel, hoverlap⟩ := hγ₁.eq_on_overlap hg hγ₂ hs₀ ht₀ hplane₀
  have hμ_eq : μ = α / β := by
    have hsm : μ • deriv W₁ s₀ = (α / β) • deriv W₁ s₀ := hμ_vel.symm.trans hvel₀
    exact smul_left_injective ℝ (hW₁'_ne s₀) hsm
  -- Now `μ * β = α`! So `(s₀ + μ * (t (ψ k) - t₀)) ∈ Icc 0 1` for all large `k`:
  have hμ_prod : μ * β = α := by rw [hμ_eq, div_mul_cancel₀ α hβ_ne]
  have hmem_ev : ∀ᶠ k in atTop, s₀ + μ * (t (ψ k) - t₀) ∈ Icc (0 : ℝ) 1 ∧
      |s (ψ k) - (s₀ + μ * (t (ψ k) - t₀))| ≤ δ₁ := by
    have hdiff_lim : Tendsto (fun k => |s (ψ k) - (s₀ + μ * (t (ψ k) - t₀))|) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k => s (ψ k) - (s₀ + μ * (t (ψ k) - t₀))) atTop (𝓝 0) := by
        have ht_sub : Tendsto (fun k => t (ψ k) - t₀) atTop (𝓝 (t₀ - t₀)) :=
          (ht_lim.comp hψ_mono.tendsto_atTop).sub tendsto_const_nhds
        have hmu : Tendsto (fun k => s₀ + μ * (t (ψ k) - t₀)) atTop (𝓝 (s₀ + μ * (t₀ - t₀))) :=
          tendsto_const_nhds.add (ht_sub.const_mul μ)
        have h2 : Tendsto (fun k => s (ψ k) - (s₀ + μ * (t (ψ k) - t₀))) atTop
            (𝓝 (s₀ - (s₀ + μ * (t₀ - t₀)))) :=
          (hs_lim.comp hψ_mono.tendsto_atTop).sub hmu
        simpa using h2
      simpa using h1.abs
    have hle_δ : ∀ᶠ k in atTop, |s (ψ k) - (s₀ + μ * (t (ψ k) - t₀))| ≤ δ₁ :=
      (hdiff_lim.eventually (Iio_mem_nhds hδ₁)).mono fun _ h => h.le
    have hratio : Tendsto (fun k => (μ * (t (ψ k) - t₀)) / rk (ψ k)) atTop (𝓝 α) := by
      simpa [mul_div_assoc, hμ_prod] using hβ_lim.const_mul μ
    have hge0 : ∀ᶠ k in atTop, 0 ≤ s₀ + μ * (t (ψ k) - t₀) := by
      by_cases h0 : 0 < s₀
      · have hlim : Tendsto (fun k => s₀ + μ * (t (ψ k) - t₀)) atTop (𝓝 s₀) := by
          have hlim0 : Tendsto (fun k => s₀ + μ * (t (ψ k) - t₀)) atTop (𝓝 (s₀ + μ * (t₀ - t₀))) :=
            tendsto_const_nhds.add (tendsto_const_nhds.mul
              ((ht_lim.comp hψ_mono.tendsto_atTop).sub tendsto_const_nhds))
          simpa using hlim0
        exact (hlim.eventually (Ioi_mem_nhds h0)).mono fun _ h => h.le
      · have hs0_eq : s₀ = 0 := le_antisymm (not_lt.mp h0) hs₀.1
        have hα_pos : 0 < α := by
          have hnn : 0 ≤ α := ge_of_tendsto hα_lim (by
            filter_upwards [hψ_mono.tendsto_atTop.eventually hrk_pos] with k hk
            exact div_nonneg (by linarith [(hp_mem (φ (ψ k))).1.1, hs0_eq]) hk.le)
          exact lt_of_le_of_ne hnn hα_ne.symm
        filter_upwards [hratio.eventually (Ioi_mem_nhds hα_pos),
          hψ_mono.tendsto_atTop.eventually hrk_pos] with k hk1 hk2
        rw [hs0_eq, zero_add]
        exact ((div_pos_iff_of_pos_right hk2).mp hk1).le
    have hle1 : ∀ᶠ k in atTop, s₀ + μ * (t (ψ k) - t₀) ≤ 1 := by
      by_cases h1 : s₀ < 1
      · have hlim : Tendsto (fun k => s₀ + μ * (t (ψ k) - t₀)) atTop (𝓝 s₀) := by
          have hlim0 : Tendsto (fun k => s₀ + μ * (t (ψ k) - t₀)) atTop (𝓝 (s₀ + μ * (t₀ - t₀))) :=
            tendsto_const_nhds.add (tendsto_const_nhds.mul
              ((ht_lim.comp hψ_mono.tendsto_atTop).sub tendsto_const_nhds))
          simpa using hlim0
        exact (hlim.eventually (Iio_mem_nhds h1)).mono fun _ h => h.le
      · have hs1_eq : s₀ = 1 := le_antisymm hs₀.2 (not_lt.mp h1)
        have hα_neg : α < 0 := by
          have hnp : α ≤ 0 := le_of_tendsto hα_lim (by
            filter_upwards [hψ_mono.tendsto_atTop.eventually hrk_pos] with k hk
            exact div_nonpos_of_nonpos_of_nonneg (by linarith [(hp_mem (φ (ψ k))).1.2, hs1_eq]) hk.le)
          exact lt_of_le_of_ne hnp hα_ne
        filter_upwards [hratio.eventually (Iio_mem_nhds hα_neg),
          hψ_mono.tendsto_atTop.eventually hrk_pos] with k hk1 hk2
        rw [hs1_eq]
        have hneg : μ * (t (ψ k) - t₀) < 0 :=
          ((div_neg_iff.mp hk1).resolve_left fun h => by linarith [h.2]).1
        linarith
    filter_upwards [hge0, hle1, hle_δ] with k h1 h2 h3
    exact ⟨⟨h1, h2⟩, h3⟩
  obtain ⟨k, hk_mem, hk_dist⟩ := hmem_ev.exists
  have ht_k : t₀ + (t (ψ k) - t₀) ∈ Icc (0 : ℝ) 1 := by simpa using (hp_mem (φ (ψ k))).2.1
  obtain ⟨hγ_eq, hpl_eq⟩ := hoverlap (t (ψ k) - t₀) hk_mem ht_k
  simp only [add_sub_cancel] at hγ_eq hpl_eq
  have hs_eq : s (ψ k) = s₀ + μ * (t (ψ k) - t₀) :=
    hinj₁ (s (ψ k)) (s₀ + μ * (t (ψ k) - t₀)) (hp_mem (φ (ψ k))).1 hk_mem hk_dist
      ((hp_mem (φ (ψ k))).2.2.1.trans hγ_eq)
  rw [← hs_eq] at hpl_eq
  exact (hp_mem (φ (ψ k))).2.2.2 hpl_eq

/-- Smooth diffeomorphism `Eu 1 → ℝ` onto an open interval `Ioo a b` (`a < b`). -/
private noncomputable def eu1ToIoo (a b : ℝ) (v : Eu 1) : ℝ :=
  (a + b) / 2 + ((b - a) / 2) * (v 0 / √(1 + (v 0) ^ 2))

private theorem eu1ToIoo_mem {a b : ℝ} (hab : a < b) (v : Eu 1) :
    eu1ToIoo a b v ∈ Ioo a b := by
  have hpos : 0 < 1 + (v 0) ^ 2 := by positivity
  have hsqrt : 0 < √(1 + (v 0) ^ 2) := Real.sqrt_pos.mpr hpos
  have habs : |v 0| < √(1 + (v 0) ^ 2) := by
    calc |v 0| = √((v 0) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ < √(1 + (v 0) ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  have hfrac : |v 0 / √(1 + (v 0) ^ 2)| < 1 := by
    rw [abs_div, abs_of_pos hsqrt, div_lt_one hsqrt]
    exact habs
  rcases abs_lt.mp hfrac with ⟨h1, h2⟩
  have hba : 0 < (b - a) / 2 := half_pos (sub_pos.mpr hab)
  unfold eu1ToIoo
  constructor <;> nlinarith

private theorem range_eu1ToIoo {a b : ℝ} (hab : a < b) :
    range (eu1ToIoo a b) = Ioo a b := by
  ext y
  constructor
  · rintro ⟨v, rfl⟩
    exact eu1ToIoo_mem hab v
  · intro hy
    let u : ℝ := (2 * y - (a + b)) / (b - a)
    have hba : 0 < b - a := sub_pos.mpr hab
    have hu_lt : |u| < 1 := by
      rw [abs_lt]
      constructor
      · rw [lt_div_iff₀ hba]; linarith [hy.1]
      · rw [div_lt_iff₀ hba]; linarith [hy.2]
    have h1u : 0 < 1 - u ^ 2 := by
      have : u ^ 2 < 1 := by nlinarith [abs_lt.mp hu_lt]
      linarith
    let t : ℝ := u / √(1 - u ^ 2)
    let v : Eu 1 := EuclideanSpace.single 0 t
    refine ⟨v, ?_⟩
    have hv0 : v 0 = t := by simp [v]
    have hsq : 1 + t ^ 2 = 1 / (1 - u ^ 2) := by
      simp only [t, div_pow, Real.sq_sqrt h1u.le]
      field_simp [h1u.ne']
      ring
    have hsqrt : √(1 + t ^ 2) = 1 / √(1 - u ^ 2) := by
      rw [hsq, Real.sqrt_div zero_le_one, Real.sqrt_one]
    have hdiv : t / √(1 + t ^ 2) = u := by
      rw [hsqrt]
      simp only [t]
      have hs : √(1 - u ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1u).ne'
      field_simp [hs]
    unfold eu1ToIoo
    rw [hv0, hdiv]
    simp only [u]
    field_simp [hba.ne']
    ring

private theorem contDiff_eu1ToIoo (a b : ℝ) : ContDiff ℝ ∞ (eu1ToIoo a b) := by
  unfold eu1ToIoo
  have hproj : ContDiff ℝ ∞ (fun v : Eu 1 => v 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
  have hsqrt : ContDiff ℝ ∞ (fun v : Eu 1 => √(1 + (v 0) ^ 2)) :=
    (contDiff_const.add (hproj.pow 2)).sqrt fun v => by positivity
  exact contDiff_const.add (contDiff_const.mul (hproj.div hsqrt fun v =>
    (Real.sqrt_pos.mpr (by positivity)).ne'))

private theorem deriv_eu1ToIoo_ne_zero {a b : ℝ} (hab : a < b) (v : Eu 1) :
    fderiv ℝ (eu1ToIoo a b) v (EuclideanSpace.single 0 (1 : ℝ)) ≠ 0 := by
  let g0 : ℝ → ℝ := fun t => (a + b) / 2 + ((b - a) / 2) * (t / √(1 + t ^ 2))
  have h1 : HasDerivAt (fun t : ℝ => t / √(1 + t ^ 2)) (1 / (1 + (v 0) ^ 2) / √(1 + (v 0) ^ 2)) (v 0) := by
    have hp : 0 < 1 + (v 0) ^ 2 := by positivity
    have hs : 0 < √(1 + (v 0) ^ 2) := Real.sqrt_pos.mpr hp
    have hd1 : HasDerivAt (fun t : ℝ => (1 : ℝ) + t ^ 2) (2 * v 0) (v 0) := by
      have hsq := (hasDerivAt_id (v 0)).pow 2
      simpa using hsq.const_add (1 : ℝ)
    have hd2 : HasDerivAt (fun t : ℝ => √(1 + t ^ 2)) ((2 * v 0) / (2 * √(1 + (v 0) ^ 2))) (v 0) :=
      hd1.sqrt hp.ne'
    have hq := (hasDerivAt_id (v 0)).div hd2 hs.ne'
    have hval_eq : (1 * √(1 + (v 0) ^ 2) - id (v 0) * ((2 * v 0) / (2 * √(1 + (v 0) ^ 2)))) /
        √(1 + (v 0) ^ 2) ^ 2 = 1 / (1 + (v 0) ^ 2) / √(1 + (v 0) ^ 2) := by
      have hsq : √(1 + (v 0) ^ 2) ^ 2 = 1 + (v 0) ^ 2 := Real.sq_sqrt hp.le
      simp only [id]
      field_simp [hs.ne', hp.ne']
      nlinarith [hsq]
    rw [← hval_eq]
    exact hq
  have h2 : HasDerivAt g0 (((b - a) / 2) * (1 / (1 + (v 0) ^ 2) / √(1 + (v 0) ^ 2))) (v 0) :=
    (h1.const_mul ((b - a) / 2)).const_add ((a + b) / 2)
  let L0 : ℝ →L[ℝ] ℝ := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
    (((b - a) / 2) * (1 / (1 + (v 0) ^ 2) / √(1 + (v 0) ^ 2)))
  have h2f : HasFDerivAt g0 L0 (v 0) := h2.hasFDerivAt
  have h3 : HasFDerivAt (g0 ∘ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)))
      (L0.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))) v :=
    h2f.comp v (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt
  have hcomp_eq : eu1ToIoo a b = g0 ∘ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) := rfl
  rw [hcomp_eq, h3.fderiv]
  have hproj0 : (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) = 1 := by
    simp [EuclideanSpace.proj, EuclideanSpace.single]
  simp only [L0, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
    one_apply_eq_self, hproj0, smul_eq_mul, one_mul]
  have hba : 0 < (b - a) / 2 := half_pos (sub_pos.mpr hab)
  have hp : 0 < 1 + (v 0) ^ 2 := by positivity
  have hs : 0 < √(1 + (v 0) ^ 2) := Real.sqrt_pos.mpr hp
  positivity

private theorem isOpenEmbedding_eu1ToIoo {a b : ℝ} (hab : a < b) :
    Topology.IsOpenEmbedding (eu1ToIoo a b) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  let toEu1 : ℝ → Eu 1 := fun t => (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ => t)
  have htoEu1_0 : ∀ t : ℝ, toEu1 t 0 = t := fun _ => rfl
  let invF : Ioo a b → Eu 1 := fun y =>
    let u := (2 * y.1 - (a + b)) / (b - a)
    toEu1 (u / √(1 - u ^ 2))
  have hleft : ∀ v : Eu 1, invF ⟨eu1ToIoo a b v, eu1ToIoo_mem hab v⟩ = v := by
    intro v
    ext i
    fin_cases i
    change ((2 * eu1ToIoo a b v - (a + b)) / (b - a)) /
        √(1 - ((2 * eu1ToIoo a b v - (a + b)) / (b - a)) ^ 2) = v 0
    have hu : (2 * eu1ToIoo a b v - (a + b)) / (b - a) = v 0 / √(1 + (v 0) ^ 2) := by
      unfold eu1ToIoo; field_simp [hba.ne']; ring
    rw [hu]
    have hp : 0 < 1 + (v 0) ^ 2 := by positivity
    have hs : 0 < √(1 + (v 0) ^ 2) := Real.sqrt_pos.mpr hp
    have hdiff : 1 - (v 0 / √(1 + (v 0) ^ 2)) ^ 2 = 1 / (1 + (v 0) ^ 2) := by
      rw [div_pow, Real.sq_sqrt hp.le]
      field_simp [hp.ne']; ring
    rw [hdiff, Real.sqrt_div zero_le_one, Real.sqrt_one]
    field_simp [hs.ne']
  have hright : ∀ y : Ioo a b, (⟨eu1ToIoo a b (invF y), eu1ToIoo_mem hab (invF y)⟩ : Ioo a b) = y := by
    intro y
    apply Subtype.ext
    change eu1ToIoo a b (invF y) = y.1
    let u : ℝ := (2 * y.1 - (a + b)) / (b - a)
    have hu_lt : |u| < 1 := by
      rw [abs_lt]
      constructor
      · rw [lt_div_iff₀ hba]; linarith [y.2.1]
      · rw [div_lt_iff₀ hba]; linarith [y.2.2]
    have h1u : 0 < 1 - u ^ 2 := by nlinarith [abs_lt.mp hu_lt]
    have hinv0 : (invF y) 0 = u / √(1 - u ^ 2) := rfl
    have hsq : 1 + (u / √(1 - u ^ 2)) ^ 2 = 1 / (1 - u ^ 2) := by
      rw [div_pow, Real.sq_sqrt h1u.le]
      field_simp [h1u.ne']; ring
    have hsqrt : √(1 + (u / √(1 - u ^ 2)) ^ 2) = 1 / √(1 - u ^ 2) := by
      rw [hsq, Real.sqrt_div zero_le_one, Real.sqrt_one]
    unfold eu1ToIoo
    rw [hinv0, hsqrt]
    have hs : √(1 - u ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1u).ne'
    have hdiv : u / √(1 - u ^ 2) / (1 / √(1 - u ^ 2)) = u := by field_simp [hs]
    rw [hdiv]
    simp only [u]
    field_simp [hba.ne']; ring
  have hinv_cont : Continuous invF := by
    have hu : Continuous fun y : Ioo a b => (2 * y.1 - (a + b)) / (b - a) :=
      ((continuous_const.mul continuous_subtype_val).sub continuous_const).div_const _
    have h1u : ∀ y : Ioo a b, √(1 - ((2 * y.1 - (a + b)) / (b - a)) ^ 2) ≠ 0 := fun y => by
      have hu_lt : |(2 * y.1 - (a + b)) / (b - a)| < 1 := by
        rw [abs_lt]
        exact ⟨by rw [lt_div_iff₀ hba]; linarith [y.2.1], by rw [div_lt_iff₀ hba]; linarith [y.2.2]⟩
      have hpos : 0 < 1 - ((2 * y.1 - (a + b)) / (b - a)) ^ 2 := by nlinarith [abs_lt.mp hu_lt]
      exact (Real.sqrt_pos.mpr hpos).ne'
    have hf : Continuous fun y : Ioo a b =>
        ((2 * y.1 - (a + b)) / (b - a)) / √(1 - ((2 * y.1 - (a + b)) / (b - a)) ^ 2) :=
      hu.div (Real.continuous_sqrt.comp (continuous_const.sub (hu.pow 2))) h1u
    have htoEu1_cont : Continuous toEu1 :=
      (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp (continuous_pi fun _ => continuous_id)
    exact htoEu1_cont.comp hf
  let e : Eu 1 ≃ₜ Ioo a b :=
    { toFun := fun v => ⟨eu1ToIoo a b v, eu1ToIoo_mem hab v⟩
      invFun := invF
      left_inv := hleft
      right_inv := hright
      continuous_toFun := (contDiff_eu1ToIoo a b).continuous.subtype_mk _
      continuous_invFun := hinv_cont }
  change Topology.IsOpenEmbedding (Subtype.val ∘ e)
  exact isOpen_Ioo.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding

/-- For `m = 1`, `2 ≤ n`, every `V ∈ admissibleVarifolds 1 b g` has finitely many
mod-2 integral `1`-cycles supported in `varifoldSupport V`. -/
theorem finite_cycles_curve
    (hN : StationaryNetworks) (hMC : Mod2CycleConstancy) {n : ℕ} {M : ClosedManifold n}
    (hn2 : 2 ≤ n) (hM : ConnectedSpace M)
    {g : SymTensor n M} (hg : g ∈ Met n M) {b : ℕ}
    {V : Measure (Plane n M)} (hV : V ∈ admissibleVarifolds 1 b g) :
    ({T : Mod2Cycle 1 M | T.1.support ⊆ varifoldSupport V}).Finite := by
  classical
  rw [admissibleVarifolds_one_eq_IV hn2 g] at hV
  rcases hV with ⟨_, hVint, hVstat⟩
  obtain ⟨r, q, γ, hγ_spec, hV_eq⟩ := hN n M g hg V hVint hVstat
  have hγ : ∀ e : Fin r, IsGeodesicSegment g (γ e) := fun e => (hγ_spec e).2
  let S0 : Set M := ⋃ e : Fin r, (γ e) '' Icc (0 : ℝ) 1
  have hS0_closed : IsClosed S0 :=
    isClosed_iUnion_of_finite fun e => (isCompact_Icc.image (hγ e).smooth.continuous).isClosed
  have hsupp_sub : varifoldSupport V ⊆ S0 := by
    rw [hV_eq]
    exact varifoldSupport_sum_curveVarifold_subset g q γ hγ
  suffices hfinS0 : ({T : Mod2Cycle 1 M | T.1.support ⊆ S0}).Finite from
    hfinS0.subset fun T hT => hT.trans hsupp_sub
  -- Handle `r = 0` (`S0 = ∅`)
  by_cases hr0 : r = 0
  · subst hr0
    have hS0_emp : S0 = ∅ := by simp [S0]
    refine finite_cycles_of_decomposition hMC hn2 (le_refl 1) (by omega) hM hg
      S0 ∅ hS0_closed MeasurableSet.empty (fun T => by simp [cycleWeight])
      (K := 0) Fin.elim0 Fin.elim0 (fun k => k.elim0) (fun k => k.elim0)
      (fun k => k.elim0) (fun k => k.elim0) (fun k => k.elim0)
      (by simp [hS0_emp]) (fun k => k.elim0)
  have hr_pos : 0 < r := Nat.pos_of_ne_zero hr0
  -- Uniform local injectivity radius `δ > 0` across all `e : Fin r`
  have hδ_each : ∀ e : Fin r, ∃ δ : ℝ, 0 < δ ∧ ∀ s t : ℝ,
      s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 → |s - t| ≤ δ → γ e s = γ e t → s = t :=
    fun e => exists_local_inj_geodesic (hγ e)
  choose δe hδe_pos hδe_inj using hδ_each
  let δ : ℝ := Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hr_pos⟩⟩) δe
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff _).mpr fun e _ => hδe_pos e
  have hδ_inj : ∀ (e : Fin r) (s t : ℝ),
      s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 → |s - t| ≤ δ → γ e s = γ e t → s = t := by
    intro e s t hs ht hd heq
    exact hδe_inj e s t hs ht (hd.trans (Finset.inf'_le δe (Finset.mem_univ e))) heq
  -- Choose grid size `M_grid ≥ 1` with `1 / M_grid < δ / 2`
  obtain ⟨M_grid, hM_grid⟩ := exists_nat_gt (2 / δ)
  have hMg_pos : (0 : ℝ) < (M_grid : ℝ) := lt_trans (by positivity) hM_grid
  have hMg_nat : 0 < M_grid := Nat.cast_pos.mp hMg_pos
  have hgrid_lt : 1 / (M_grid : ℝ) < δ / 2 := by
    rw [div_lt_div_iff₀ hMg_pos zero_lt_two]
    have h1 := (div_lt_iff₀ hδ_pos).mp hM_grid
    linarith
  -- Transversal intersection set `T_ab` for each pair `(a, b)`
  let Tab : Fin r → Fin r → Set (ℝ × ℝ) := fun a b =>
    {p : ℝ × ℝ | p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ Icc (0 : ℝ) 1 ∧
      γ a p.1 = γ b p.2 ∧ curvePlane (γ a) p.1 ≠ curvePlane (γ b) p.2}
  have hTab_fin : ∀ a b : Fin r, (Tab a b).Finite :=
    fun a b => finite_transversal_intersections hg (hγ a) (hγ b)
  -- Finite singular set `F : Set M`: endpoints + transversal intersections + grid points
  let F : Set M :=
    (⋃ e : Fin r, ({γ e 0, γ e 1} : Set M)) ∪
    (⋃ a : Fin r, ⋃ b : Fin r, (fun p : ℝ × ℝ => γ a p.1) '' Tab a b) ∪
    (⋃ e : Fin r, ⋃ j : Fin (M_grid + 1), ({γ e ((j : ℝ) / (M_grid : ℝ))} : Set M))
  have hF_fin : F.Finite := by
    refine ((Set.finite_iUnion fun e => (Set.finite_singleton _).union (Set.finite_singleton _)).union
      (Set.finite_iUnion fun a => Set.finite_iUnion fun b => (hTab_fin a b).image _)).union
      (Set.finite_iUnion fun e => Set.finite_iUnion fun j => Set.finite_singleton _)
  have hF_closed : IsClosed F := hF_fin.isClosed
  -- For each `e`, `E e := {t ∈ [0, 1] | γ e t ∈ F}` is finite
  have hE_fin : ∀ e : Fin r, ({t ∈ Icc (0 : ℝ) 1 | γ e t ∈ F}).Finite := by
    intro e
    -- Every `y ∈ F` has finitely many preimages in `[0, 1]` by covering `[0, 1]` with `M_grid` subintervals of length `< δ`
    have hpre_fin : ∀ y : M, ({t ∈ Icc (0 : ℝ) 1 | γ e t = y}).Finite := by
      intro y
      have hsub : {t ∈ Icc (0 : ℝ) 1 | γ e t = y} ⊆
          ⋃ j : Fin M_grid, {t ∈ Icc ((j : ℝ) / M_grid) (((j : ℝ) + 1) / M_grid) | γ e t = y} := by
        intro t ⟨ht, hy⟩
        -- Choose `j = min (M_grid - 1) ⌊t * M_grid⌋₊`
        let jn : ℕ := min (M_grid - 1) ⌊t * (M_grid : ℝ)⌋₊
        have hjn : jn < M_grid := lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hMg_nat zero_lt_one)
        refine mem_iUnion.mpr ⟨⟨jn, hjn⟩, ⟨?_, ?_⟩, hy⟩
        · rw [div_le_iff₀ hMg_pos]
          have hle : (jn : ℝ) ≤ ⌊t * (M_grid : ℝ)⌋₊ := by exact_mod_cast min_le_right _ _
          exact hle.trans (Nat.floor_le (mul_nonneg ht.1 hMg_pos.le))
        · rw [le_div_iff₀ hMg_pos]
          change t * (M_grid : ℝ) ≤ (jn : ℝ) + 1
          by_cases hlt : ⌊t * (M_grid : ℝ)⌋₊ ≤ M_grid - 1
          · have hj_eq : jn = ⌊t * (M_grid : ℝ)⌋₊ := min_eq_right hlt
            rw [hj_eq]
            exact (Nat.lt_floor_add_one (t * (M_grid : ℝ))).le
          · have hj_eq : jn = M_grid - 1 := min_eq_left (by omega)
            rw [hj_eq]
            have hcast : ((M_grid - 1 : ℕ) : ℝ) + 1 = (M_grid : ℝ) := by
              rw [Nat.cast_sub hMg_nat, Nat.cast_one]; ring
            rw [hcast]
            nlinarith [ht.2, hMg_pos]
      refine (Set.finite_iUnion fun j : Fin M_grid => ?_).subset hsub
      refine Set.Subsingleton.finite fun t₁ ⟨ht₁, hy₁⟩ t₂ ⟨ht₂, hy₂⟩ => ?_
      have hI1 : t₁ ∈ Icc (0 : ℝ) 1 := by
        constructor
        · exact le_trans (div_nonneg (Nat.cast_nonneg _) hMg_pos.le) ht₁.1
        · refine ht₁.2.trans ((div_le_one hMg_pos).mpr ?_)
          exact_mod_cast Nat.succ_le_of_lt j.2
      have hI2 : t₂ ∈ Icc (0 : ℝ) 1 := by
        constructor
        · exact le_trans (div_nonneg (Nat.cast_nonneg _) hMg_pos.le) ht₂.1
        · refine ht₂.2.trans ((div_le_one hMg_pos).mpr ?_)
          exact_mod_cast Nat.succ_le_of_lt j.2
      have hdist : |t₁ - t₂| ≤ δ := by
        have hlen : ((j : ℝ) + 1) / M_grid - (j : ℝ) / M_grid = 1 / (M_grid : ℝ) := by
          field_simp [hMg_pos.ne']; ring
        have habs : |t₁ - t₂| ≤ 1 / (M_grid : ℝ) := abs_le.mpr ⟨by linarith [ht₁.1, ht₂.2, hlen],
          by linarith [ht₁.2, ht₂.1, hlen]⟩
        linarith [hgrid_lt, hδ_pos]
      exact hδ_inj e t₁ t₂ hI1 hI2 hdist (hy₁.trans hy₂.symm)
    have hbi : {t ∈ Icc (0 : ℝ) 1 | γ e t ∈ F} = ⋃ y ∈ F, {t ∈ Icc (0 : ℝ) 1 | γ e t = y} := by
      ext t; simp
    rw [hbi]
    exact hF_fin.biUnion fun y _ => hpre_fin y
  -- Build the finite list of open arcs `(e, a, b)` from consecutive elements of `(E e).sort (· ≤ ·)`
  let Efin : Fin r → Finset ℝ := fun e => (hE_fin e).toFinset
  let L : Fin r → List ℝ := fun e => (Efin e).sort (· ≤ ·)
  have hE_mem : ∀ e t, t ∈ Efin e ↔ t ∈ Icc (0 : ℝ) 1 ∧ γ e t ∈ F := fun e t =>
    (hE_fin e).mem_toFinset
  have h0_mem : ∀ e, (0 : ℝ) ∈ Efin e := fun e =>
    (hE_mem e 0).mpr ⟨⟨le_rfl, zero_le_one⟩,
      Or.inl (Or.inl (mem_iUnion.mpr ⟨e, mem_insert _ _⟩))⟩
  have h1_mem : ∀ e, (1 : ℝ) ∈ Efin e := fun e =>
    (hE_mem e 1).mpr ⟨⟨zero_le_one, le_rfl⟩,
      Or.inl (Or.inl (mem_iUnion.mpr ⟨e, mem_insert_of_mem _ (mem_singleton _)⟩))⟩
  have hgrid_mem : ∀ (e : Fin r) (j : Fin (M_grid + 1)), ((j : ℝ) / (M_grid : ℝ)) ∈ Efin e := by
    intro e j
    refine (hE_mem e _).mpr ⟨⟨div_nonneg (Nat.cast_nonneg _) hMg_pos.le,
      (div_le_one hMg_pos).mpr (by exact_mod_cast Nat.le_of_lt_succ j.2)⟩, ?_⟩
    exact Or.inr (mem_iUnion.mpr ⟨e, mem_iUnion.mpr ⟨j, rfl⟩⟩)
  -- Describe consecutive intervals of `L e` as a finite index type `ArcIdx`
  let ArcIdx := Σ e : Fin r, Fin ((L e).length - 1)
  have hL_len : ∀ e : Fin r, 2 ≤ (L e).length := by
    intro e
    have hcard : (L e).length = (Efin e).card := Finset.length_sort _
    rw [hcard]
    have hsub : ({(0 : ℝ), 1} : Finset ℝ) ⊆ Efin e := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact h0_mem e
      · exact h1_mem e
    calc 2 = ({(0 : ℝ), 1} : Finset ℝ).card := by simp
      _ ≤ (Efin e).card := Finset.card_le_card hsub
  have hL_sorted : ∀ e : Fin r, (L e).Pairwise (· < ·) := by
    intro e
    have hle := (Efin e).pairwise_sort (· ≤ ·)
    have hnd := (Efin e).sort_nodup (· ≤ ·)
    rw [List.pairwise_iff_getElem] at hle ⊢
    intro i j hi hj hij
    exact lt_of_le_of_ne (hle i j hi hj hij) (fun h =>
      Nat.ne_of_lt hij (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd)
        (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) h)))
  have hL_mem_iff : ∀ e x, x ∈ L e ↔ x ∈ Efin e := fun e x => Finset.mem_sort _
  let arcA : ArcIdx → ℝ := fun idx => (L idx.1)[idx.2.1]'(by have := hL_len idx.1; omega)
  let arcB : ArcIdx → ℝ := fun idx => (L idx.1)[idx.2.1 + 1]'(by have := hL_len idx.1; omega)
  have harc_lt : ∀ idx : ArcIdx, arcA idx < arcB idx := fun idx =>
    List.pairwise_iff_getElem.mp (hL_sorted idx.1) idx.2.1 (idx.2.1 + 1) _ _ (Nat.lt_succ_self _)
  have harcA_mem : ∀ idx : ArcIdx, arcA idx ∈ Efin idx.1 := fun idx =>
    (hL_mem_iff idx.1 _).mp (List.getElem_mem _)
  have harcB_mem : ∀ idx : ArcIdx, arcB idx ∈ Efin idx.1 := fun idx =>
    (hL_mem_iff idx.1 _).mp (List.getElem_mem _)
  have harc_no_E : ∀ (idx : ArcIdx) (t : ℝ), t ∈ Ioo (arcA idx) (arcB idx) → t ∉ Efin idx.1 := by
    intro idx t ht hmem
    have htL : t ∈ L idx.1 := (hL_mem_iff idx.1 t).mpr hmem
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem htL
    have hpw := List.pairwise_iff_getElem.mp (hL_sorted idx.1)
    have hlt1 : idx.2.1 < k := by
      by_contra hle
      rcases eq_or_lt_of_le (not_lt.mp hle) with rfl | hgt
      · exact lt_irrefl _ ht.1
      · exact lt_asymm ht.1 (hpw k idx.2.1 hk _ hgt)
    have hlt2 : k < idx.2.1 + 1 := by
      by_contra hle
      rcases eq_or_lt_of_le (not_lt.mp hle) with rfl | hgt
      · exact lt_irrefl _ ht.2
      · exact lt_asymm ht.2 (hpw (idx.2.1 + 1) k _ hk hgt)
    omega
  have harc_len : ∀ idx : ArcIdx, arcB idx - arcA idx ≤ 1 / (M_grid : ℝ) := by
    intro idx
    by_contra hgt
    have hgt' : 1 / (M_grid : ℝ) < arcB idx - arcA idx := not_le.mp hgt
    have ha0 : 0 ≤ arcA idx := ((hE_mem idx.1 _).mp (harcA_mem idx)).1.1
    have hb1 : arcB idx ≤ 1 := ((hE_mem idx.1 _).mp (harcB_mem idx)).1.2
    let j : ℕ := ⌊arcA idx * (M_grid : ℝ)⌋₊ + 1
    have hj_le : j ≤ M_grid := by
      have h1 : (j : ℝ) ≤ (M_grid : ℝ) := by
        have hfl : (⌊arcA idx * (M_grid : ℝ)⌋₊ : ℝ) ≤ arcA idx * (M_grid : ℝ) :=
          Nat.floor_le (mul_nonneg ha0 hMg_pos.le)
        have h2 : arcA idx * (M_grid : ℝ) + 1 < arcB idx * (M_grid : ℝ) := by
          have := (div_lt_iff₀ hMg_pos).mp hgt'
          linarith
        have h3 : arcB idx * (M_grid : ℝ) ≤ (M_grid : ℝ) := by nlinarith
        simp only [j, Nat.cast_add, Nat.cast_one]
        linarith
      exact_mod_cast h1
    have hj_in : ((j : ℝ) / (M_grid : ℝ)) ∈ Ioo (arcA idx) (arcB idx) := by
      constructor
      · rw [lt_div_iff₀ hMg_pos]
        simp only [j, Nat.cast_add, Nat.cast_one]
        exact Nat.lt_floor_add_one _
      · rw [div_lt_iff₀ hMg_pos]
        have hfl : (⌊arcA idx * (M_grid : ℝ)⌋₊ : ℝ) ≤ arcA idx * (M_grid : ℝ) :=
          Nat.floor_le (mul_nonneg ha0 hMg_pos.le)
        have h2 : arcA idx * (M_grid : ℝ) + 1 < arcB idx * (M_grid : ℝ) := by
          have := (div_lt_iff₀ hMg_pos).mp hgt'
          linarith
        simp only [j, Nat.cast_add, Nat.cast_one]
        linarith
    exact harc_no_E idx _ hj_in (hgrid_mem idx.1 ⟨j, Nat.lt_succ_of_le hj_le⟩)
  -- Cover `Icc 0 1 \ Efin e` by the open arcs of `e`
  have harc_cov : ∀ (e : Fin r) (t : ℝ), t ∈ Icc (0 : ℝ) 1 → γ e t ∉ F →
      ∃ idx : ArcIdx, idx.1 = e ∧ t ∈ Ioo (arcA idx) (arcB idx) := by
    intro e t ht htF
    have ht_notE : t ∉ Efin e := fun h => htF ((hE_mem e t).mp h).2
    have h0L : (0 : ℝ) ∈ L e := (hL_mem_iff e 0).mpr (h0_mem e)
    have h1L : (1 : ℝ) ∈ L e := (hL_mem_iff e 1).mpr (h1_mem e)
    have hL0 : (L e)[0]'(by have := hL_len e; omega) = 0 := by
      have h0E : (L e)[0]'(by have := hL_len e; omega) ∈ Efin e :=
        (hL_mem_iff e _).mp (List.getElem_mem _)
      have hge : (0 : ℝ) ≤ (L e)[0]'(by have := hL_len e; omega) := ((hE_mem e _).mp h0E).1.1
      obtain ⟨k, hk, hk0⟩ := List.getElem_of_mem h0L
      by_cases hk_eq : k = 0
      · subst hk_eq; exact hk0
      · have hlt := List.pairwise_iff_getElem.mp (hL_sorted e) 0 k (by omega) hk (Nat.pos_of_ne_zero hk_eq)
        linarith
    have hLlast : (L e)[(L e).length - 1]'(by have := hL_len e; omega) = 1 := by
      have h1E : (L e)[(L e).length - 1]'(by have := hL_len e; omega) ∈ Efin e :=
        (hL_mem_iff e _).mp (List.getElem_mem _)
      have hle : (L e)[(L e).length - 1]'(by have := hL_len e; omega) ≤ (1 : ℝ) := ((hE_mem e _).mp h1E).1.2
      obtain ⟨k, hk, hk1⟩ := List.getElem_of_mem h1L
      by_cases hk_eq : k = (L e).length - 1
      · subst hk_eq; exact hk1
      · have hlt := List.pairwise_iff_getElem.mp (hL_sorted e) k ((L e).length - 1) hk (by omega) (by omega)
        linarith
    have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (fun h => ht_notE (h ▸ h0_mem e))
    have ht_lt1 : t < 1 := lt_of_le_of_ne ht.2 (fun h => ht_notE (h.symm ▸ h1_mem e))
    let S_lt : Finset (Fin (L e).length) := Finset.univ.filter fun i => (L e)[i.1] < t
    have hS_ne : S_lt.Nonempty := ⟨⟨0, by have := hL_len e; omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [hL0] using ht_pos⟩⟩
    let imax : Fin (L e).length := S_lt.max' hS_ne
    have himax_lt : (L e)[imax.1] < t := (Finset.mem_filter.mp (Finset.max'_mem S_lt hS_ne)).2
    have himax_ne_last : imax.1 < (L e).length - 1 := by
      by_contra hge
      have heq : imax.1 = (L e).length - 1 := by omega
      have : (L e)[imax.1] = 1 := by simp only [heq]; exact hLlast
      linarith
    refine ⟨⟨e, ⟨imax.1, himax_ne_last⟩⟩, rfl, himax_lt, ?_⟩
    -- `(L e)[imax.1 + 1] > t` because `imax` is maximal in `S_lt` and `t ∉ L e`
    by_contra hle
    have hle' : (L e)[imax.1 + 1]'(by omega) ≤ t := not_lt.mp hle
    rcases eq_or_lt_of_le hle' with heq | hlt
    · exact ht_notE ((hL_mem_iff e t).mp (heq ▸ List.getElem_mem _))
    · have hmem : (⟨imax.1 + 1, by omega⟩ : Fin (L e).length) ∈ S_lt :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
      have hmax_le := Finset.le_max' S_lt _ hmem
      change imax.1 + 1 ≤ imax.1 at hmax_le
      omega
  -- Open arc sets `arcSet idx = γ idx.1 '' Ioo (arcA idx) (arcB idx)`
  let arcSet : ArcIdx → Set M := fun idx => γ idx.1 '' Ioo (arcA idx) (arcB idx)
  let arcCl : ArcIdx → Set M := fun idx => γ idx.1 '' Icc (arcA idx) (arcB idx)
  have harc_disj_F : ∀ idx : ArcIdx, Disjoint (arcSet idx) F := by
    intro idx
    rw [Set.disjoint_left]
    rintro _ ⟨t, ht, rfl⟩ htF
    have htIcc : t ∈ Icc (0 : ℝ) 1 :=
      ⟨((hE_mem idx.1 _).mp (harcA_mem idx)).1.1.trans ht.1.le,
       ht.2.le.trans ((hE_mem idx.1 _).mp (harcB_mem idx)).1.2⟩
    exact harc_no_E idx t ht ((hE_mem idx.1 t).mpr ⟨htIcc, htF⟩)
  have harcCl_sub : ∀ idx : ArcIdx, arcCl idx ⊆ arcSet idx ∪ F := by
    rintro idx _ ⟨t, ht, rfl⟩
    rcases eq_or_lt_of_le ht.1 with rfl | h1
    · exact Or.inr ((hE_mem idx.1 _).mp (harcA_mem idx)).2
    · rcases eq_or_lt_of_le ht.2 with rfl | h2
      · exact Or.inr ((hE_mem idx.1 _).mp (harcB_mem idx)).2
      · exact Or.inl ⟨t, ⟨h1, h2⟩, rfl⟩
  -- **Arc Dichotomy:** two open arcs either coincide or are disjoint!
  have harc_dich : ∀ idx₁ idx₂ : ArcIdx, (arcSet idx₁ ∩ arcSet idx₂).Nonempty →
      arcSet idx₁ = arcSet idx₂ := by
    have hsub_of_inter : ∀ idx₁ idx₂ : ArcIdx, (arcSet idx₁ ∩ arcSet idx₂).Nonempty →
        arcSet idx₂ ⊆ arcSet idx₁ := by
      rintro idx₁ idx₂ ⟨x, ⟨s₁, hs₁, hx₁⟩, ⟨s₂, hs₂, hx₂⟩⟩
      have hs₁_Icc : s₁ ∈ Icc (0 : ℝ) 1 :=
        ⟨((hE_mem idx₁.1 _).mp (harcA_mem idx₁)).1.1.trans hs₁.1.le,
         hs₁.2.le.trans ((hE_mem idx₁.1 _).mp (harcB_mem idx₁)).1.2⟩
      have hs₂_Icc : s₂ ∈ Icc (0 : ℝ) 1 :=
        ⟨((hE_mem idx₂.1 _).mp (harcA_mem idx₂)).1.1.trans hs₂.1.le,
         hs₂.2.le.trans ((hE_mem idx₂.1 _).mp (harcB_mem idx₂)).1.2⟩
      have hx_notF : x ∉ F := Set.disjoint_left.mp (harc_disj_F idx₁) ⟨s₁, hs₁, hx₁⟩
      have hplane : curvePlane (γ idx₁.1) s₁ = curvePlane (γ idx₂.1) s₂ := by
        by_contra hne
        have hmemT : (s₁, s₂) ∈ Tab idx₁.1 idx₂.1 := ⟨hs₁_Icc, hs₂_Icc, hx₁.trans hx₂.symm, hne⟩
        apply hx_notF
        rw [← hx₁]
        exact Or.inl (Or.inr (mem_iUnion.mpr ⟨idx₁.1, mem_iUnion.mpr ⟨idx₂.1, ⟨(s₁, s₂), hmemT, rfl⟩⟩⟩))
      obtain ⟨μ, hμ_ne, _, hoverlap⟩ := (hγ idx₁.1).eq_on_overlap hg (hγ idx₂.1) hs₁_Icc hs₂_Icc hplane
      -- For every `t ∈ Ioo (arcA idx₂) (arcB idx₂)`, `s₁ + μ * (t - s₂) ∈ Ioo (arcA idx₁) (arcB idx₁)`!
      rintro y ⟨t, ht, rfl⟩
      have hmap_in : ∀ r ∈ Ioo (arcA idx₂) (arcB idx₂),
          s₁ + μ * (r - s₂) ∈ Ioo (arcA idx₁) (arcB idx₁) := by
        -- Connected image of `Ioo (arcA idx₂) (arcB idx₂)` under `r ↦ s₁ + μ * (r - s₂)` avoids `{arcA idx₁, arcB idx₁}`!
        have hno_end : ∀ r ∈ Ioo (arcA idx₂) (arcB idx₂),
            s₁ + μ * (r - s₂) ≠ arcA idx₁ ∧ s₁ + μ * (r - s₂) ≠ arcB idx₁ := by
          intro r hr
          have hr_Icc : r ∈ Icc (0 : ℝ) 1 :=
            ⟨((hE_mem idx₂.1 _).mp (harcA_mem idx₂)).1.1.trans hr.1.le,
             hr.2.le.trans ((hE_mem idx₂.1 _).mp (harcB_mem idx₂)).1.2⟩
          have hr_notF : γ idx₂.1 r ∉ F := Set.disjoint_left.mp (harc_disj_F idx₂) ⟨r, hr, rfl⟩
          constructor
          · intro heq
            have h1 : s₁ + μ * (r - s₂) ∈ Icc (0 : ℝ) 1 := by
              rw [heq]; exact ((hE_mem idx₁.1 _).mp (harcA_mem idx₁)).1
            have h2 := (hoverlap (r - s₂) h1 (by simpa using hr_Icc)).1
            simp only [add_sub_cancel, heq] at h2
            exact hr_notF (h2 ▸ ((hE_mem idx₁.1 _).mp (harcA_mem idx₁)).2)
          · intro heq
            have h1 : s₁ + μ * (r - s₂) ∈ Icc (0 : ℝ) 1 := by
              rw [heq]; exact ((hE_mem idx₁.1 _).mp (harcB_mem idx₁)).1
            have h2 := (hoverlap (r - s₂) h1 (by simpa using hr_Icc)).1
            simp only [add_sub_cancel, heq] at h2
            exact hr_notF (h2 ▸ ((hE_mem idx₁.1 _).mp (harcB_mem idx₁)).2)
        intro r hr
        by_contra hnot
        -- By intermediate value theorem on the linear map `u ↦ s₁ + μ * (u - s₂)` between `s₂` and `r`,
        -- it must cross `arcA idx₁` or `arcB idx₁` at some point in `Ioo (arcA idx₂) (arcB idx₂)`!
        have hlin_cont : Continuous fun u : ℝ => s₁ + μ * (u - s₂) := by fun_prop
        have hseg_sub : uIcc s₂ r ⊆ Ioo (arcA idx₂) (arcB idx₂) := by
          intro u hu
          rw [mem_uIcc] at hu
          rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨lt_of_lt_of_le hs₂.1 h1, lt_of_le_of_lt h2 hr.2⟩
          · exact ⟨lt_of_lt_of_le hr.1 h1, lt_of_le_of_lt h2 hs₂.2⟩
        rw [mem_Ioo, not_and_or, not_lt, not_lt] at hnot
        rcases hnot with hleA | hgeB
        · have hmem_iv : arcA idx₁ ∈ Icc (s₁ + μ * (r - s₂)) (s₁ + μ * (s₂ - s₂)) := by
            simp only [sub_self, mul_zero, add_zero]
            exact ⟨hleA, hs₁.1.le⟩
          obtain ⟨u, hu, hu_eq⟩ := intermediate_value_uIcc (a := r) (b := s₂)
            hlin_cont.continuousOn (Icc_subset_uIcc hmem_iv)
          rw [uIcc_comm] at hu
          exact (hno_end u (hseg_sub hu)).1 hu_eq
        · have hmem_iv : arcB idx₁ ∈ Icc (s₁ + μ * (s₂ - s₂)) (s₁ + μ * (r - s₂)) := by
            simp only [sub_self, mul_zero, add_zero]
            exact ⟨hs₁.2.le, hgeB⟩
          obtain ⟨u, hu, hu_eq⟩ := intermediate_value_uIcc (a := s₂) (b := r)
            hlin_cont.continuousOn (Icc_subset_uIcc hmem_iv)
          exact (hno_end u (hseg_sub hu)).2 hu_eq
      have ht_in : s₁ + μ * (t - s₂) ∈ Ioo (arcA idx₁) (arcB idx₁) := hmap_in t ht
      have ht1_Icc : s₁ + μ * (t - s₂) ∈ Icc (0 : ℝ) 1 :=
        ⟨((hE_mem idx₁.1 _).mp (harcA_mem idx₁)).1.1.trans ht_in.1.le,
         ht_in.2.le.trans ((hE_mem idx₁.1 _).mp (harcB_mem idx₁)).1.2⟩
      have ht2_Icc : t ∈ Icc (0 : ℝ) 1 :=
        ⟨((hE_mem idx₂.1 _).mp (harcA_mem idx₂)).1.1.trans ht.1.le,
         ht.2.le.trans ((hE_mem idx₂.1 _).mp (harcB_mem idx₂)).1.2⟩
      have heq := (hoverlap (t - s₂) ht1_Icc (by simpa using ht2_Icc)).1
      simp only [add_sub_cancel] at heq
      exact ⟨s₁ + μ * (t - s₂), ht_in, heq.symm⟩
    intro idx₁ idx₂ hne
    exact subset_antisymm (hsub_of_inter idx₂ idx₁ (by rwa [Set.inter_comm]))
      (hsub_of_inter idx₁ idx₂ hne)
  -- Deduplicate the finite set of open arcs `{arcSet idx | idx : ArcIdx}`
  let arcFinset : Finset (Set M) := Finset.univ.image arcSet
  let K : ℕ := Fintype.card arcFinset
  let ev : Fin K ≃ arcFinset := (Fintype.equivFin arcFinset).symm
  let N : Fin K → Set M := fun k => (ev k).1
  have hN_rep : ∀ k : Fin K, ∃ idx : ArcIdx, N k = arcSet idx := fun k => by
    rcases Finset.mem_image.mp (ev k).2 with ⟨idx, _, hEq⟩
    exact ⟨idx, hEq.symm⟩
  choose rep hrep using hN_rep
  have hN_disj : ∀ j k : Fin K, j ≠ k → Disjoint (N j) (N k) := by
    intro j k hjk
    rw [Set.disjoint_iff_inter_eq_empty]
    by_contra hne
    have heq := harc_dich (rep j) (rep k)
      (by rw [← hrep j, ← hrep k]; exact Set.nonempty_iff_ne_empty.mpr hne)
    rw [← hrep j, ← hrep k] at heq
    exact hjk (ev.injective (Subtype.ext heq))
  -- Define `W k := (F ∪ ⋃ j ≠ k, arcCl (rep j))ᶜ`
  let W : Fin K → Set M := fun k =>
    (F ∪ ⋃ (j : Fin K) (_ : j ≠ k), arcCl (rep j))ᶜ
  have hW_open : ∀ k : Fin K, IsOpen (W k) := fun k => by
    have hcl : IsClosed (F ∪ ⋃ (j : Fin K) (_ : j ≠ k), arcCl (rep j)) :=
      hF_closed.union (isClosed_iUnion_of_finite fun j => isClosed_iUnion_of_finite fun _ =>
        (isCompact_Icc.image (hγ (rep j).1).smooth.continuous).isClosed)
    exact hcl.isOpen_compl
  have hNW : ∀ k : Fin K, N k ⊆ W k := by
    intro k x hx hbad
    rcases hbad with hxF | hxU
    · exact Set.disjoint_left.mp (harc_disj_F (rep k)) (hrep k ▸ hx) hxF
    · rcases mem_iUnion₂.mp hxU with ⟨j, hjk, hxj⟩
      rcases harcCl_sub (rep j) hxj with hxj_arc | hxj_F
      · exact Set.disjoint_left.mp (hN_disj j k hjk) (hrep j ▸ hxj_arc) hx
      · exact Set.disjoint_left.mp (harc_disj_F (rep k)) (hrep k ▸ hx) hxj_F
  have hS0_eq : S0 ⊆ F ∪ ⋃ k : Fin K, N k := by
    intro x hx
    by_cases hxF : x ∈ F
    · exact Or.inl hxF
    · rcases mem_iUnion.mp hx with ⟨e, t, ht, rfl⟩
      obtain ⟨idx, hidx_e, ht_in⟩ := harc_cov e t ht hxF
      have hx_arc : γ e t ∈ arcSet idx := by rw [← hidx_e]; exact ⟨t, ht_in, rfl⟩
      have hmem : arcSet idx ∈ arcFinset := Finset.mem_image_of_mem _ (Finset.mem_univ idx)
      let c : arcFinset := ⟨arcSet idx, hmem⟩
      refine Or.inr (mem_iUnion.mpr ⟨ev.symm c, ?_⟩)
      change γ e t ∈ (ev (ev.symm c)).1
      rw [Equiv.apply_symm_apply]
      exact hx_arc
  have hS0_inter : ∀ k : Fin K, S0 ∩ W k = N k := by
    intro k
    ext x
    constructor
    · rintro ⟨hxS, hxW⟩
      rcases hS0_eq hxS with hxF | hxU
      · exact absurd (Or.inl hxF) hxW
      · rcases mem_iUnion.mp hxU with ⟨j, hxj⟩
        by_cases hjk : j = k
        · rwa [← hjk]
        · exfalso
          apply hxW
          refine Or.inr (mem_iUnion₂.mpr ⟨j, hjk, ?_⟩)
          rw [hrep j] at hxj
          exact (image_mono Ioo_subset_Icc_self) hxj
    · intro hxN
      refine ⟨?_, hNW k hxN⟩
      rw [hrep k] at hxN
      rcases hxN with ⟨t, ht, rfl⟩
      exact mem_iUnion.mpr ⟨(rep k).1, t,
        ⟨((hE_mem (rep k).1 _).mp (harcA_mem (rep k))).1.1.trans ht.1.le,
         ht.2.le.trans ((hE_mem (rep k).1 _).mp (harcB_mem (rep k))).1.2⟩, rfl⟩
  -- Apply `finite_cycles_of_decomposition`!
  refine finite_cycles_of_decomposition hMC hn2 (le_refl 1) (by omega) hM hg
    S0 F hS0_closed hF_closed.measurableSet
    (fun T => cycleWeight_finite_eq_zero g hg T hF_fin)
    W N hW_open hNW
    (fun k => by
      rw [hrep k]
      exact (isConnected_Ioo (harc_lt (rep k))).image _ (hγ (rep k).1).smooth.continuous.continuousOn)
    (fun k => ⟨S0, hS0_closed, (hS0_inter k).symm⟩)
    (fun k x hxN => ?_)
    (hS0_eq.trans (union_subset_union_right F (iUnion_mono hNW)))
    (fun k => (hS0_inter k).le)
  -- Single global smooth embedded chart `(W k, φ)` for `N k = γ (rep k).1 '' Ioo a b`!
  let idx := rep k
  let a := arcA idx
  let b := arcB idx
  have hab : a < b := harc_lt idx
  let φ : Eu 1 → M := fun v => γ idx.1 (eu1ToIoo a b v)
  have hφ_diff : ContMDiff (𝓡 1) (𝓡 n) ∞ φ :=
    (hγ idx.1).smooth.comp (contDiff_eu1ToIoo a b).contMDiff
  have hγ_injOn : InjOn (γ idx.1) (Icc a b) := by
    intro t₁ ht₁ t₂ ht₂ heq
    have hI1 : t₁ ∈ Icc (0 : ℝ) 1 :=
      ⟨((hE_mem idx.1 _).mp (harcA_mem idx)).1.1.trans ht₁.1,
       ht₁.2.trans ((hE_mem idx.1 _).mp (harcB_mem idx)).1.2⟩
    have hI2 : t₂ ∈ Icc (0 : ℝ) 1 :=
      ⟨((hE_mem idx.1 _).mp (harcA_mem idx)).1.1.trans ht₂.1,
       ht₂.2.trans ((hE_mem idx.1 _).mp (harcB_mem idx)).1.2⟩
    have hdist : |t₁ - t₂| ≤ δ := by
      have hlen := harc_len idx
      have habs : |t₁ - t₂| ≤ b - a := abs_le.mpr ⟨by linarith [ht₁.1, ht₂.2], by linarith [ht₁.2, ht₂.1]⟩
      linarith [hgrid_lt, hδ_pos]
    exact hδ_inj idx.1 t₁ t₂ hI1 hI2 hdist heq
  have hφ_emb : Topology.IsEmbedding φ := by
    -- `γ idx.1` restricted to compact `Icc a b` is a closed embedding, hence embedding on `Ioo a b`!
    let γ_cl : Icc a b → M := fun t => γ idx.1 t.1
    have hγ_cl_emb : Topology.IsEmbedding γ_cl :=
      (((hγ idx.1).smooth.continuous.comp continuous_subtype_val).isClosedEmbedding
        (fun t₁ t₂ h => Subtype.ext (hγ_injOn t₁.2 t₂.2 h))).isEmbedding
    let incl : Eu 1 → Icc a b := fun v => ⟨eu1ToIoo a b v, Ioo_subset_Icc_self (eu1ToIoo_mem hab v)⟩
    have hincl_emb : Topology.IsEmbedding incl :=
      Topology.IsEmbedding.of_comp ((contDiff_eu1ToIoo a b).continuous.subtype_mk _)
        continuous_subtype_val (isOpenEmbedding_eu1ToIoo hab).isEmbedding
    exact hγ_cl_emb.comp hincl_emb
  have hφ_imm : ∀ v : Eu 1, Function.Injective (mfderiv (𝓡 1) (𝓡 n) φ v) := by
    intro v
    have hcomp : mfderiv (𝓡 1) (𝓡 n) φ v =
        (mfderiv 𝓘(ℝ) (𝓡 n) (γ idx.1) (eu1ToIoo a b v)).comp
          (mfderiv (𝓡 1) 𝓘(ℝ) (eu1ToIoo a b) v) :=
      mfderiv_comp v ((hγ idx.1).smooth.mdifferentiableAt (by simp))
        ((contDiff_eu1ToIoo a b).contMDiff.mdifferentiableAt (by simp))
    rw [hcomp]
    have h1 : Function.Injective (mfderiv 𝓘(ℝ) (𝓡 n) (γ idx.1) (eu1ToIoo a b v)) := by
      intro (r₁ : ℝ) (r₂ : ℝ) hr
      have hne := (hγ idx.1).velocity_ne_zero (eu1ToIoo a b v)
      have hsm : ∀ r : ℝ, mfderiv 𝓘(ℝ) (𝓡 n) (γ idx.1) (eu1ToIoo a b v) r =
          r • mfderiv 𝓘(ℝ) (𝓡 n) (γ idx.1) (eu1ToIoo a b v) (1 : ℝ) := fun r => by
        have hr1 : (r : TangentSpace 𝓘(ℝ) (eu1ToIoo a b v)) =
            r • (1 : TangentSpace 𝓘(ℝ) (eu1ToIoo a b v)) := by
          change r = r * 1; exact (mul_one r).symm
        exact (congrArg _ hr1).trans
          ((mfderiv 𝓘(ℝ) (𝓡 n) (γ idx.1) (eu1ToIoo a b v)).map_smul r (1 : ℝ))
      rw [hsm r₁, hsm r₂] at hr
      exact smul_left_injective ℝ hne hr
    have h2 : Function.Injective (mfderiv (𝓡 1) 𝓘(ℝ) (eu1ToIoo a b) v) := by
      have hne := deriv_eu1ToIoo_ne_zero hab v
      rw [mfderiv_eq_fderiv]
      change Function.Injective (fderiv ℝ (eu1ToIoo a b) v)
      intro w₁ w₂ hw
      have hw1 : w₁ = w₁ 0 • EuclideanSpace.single 0 (1 : ℝ) := by
        ext i; fin_cases i; simp [EuclideanSpace.single]
      have hw2 : w₂ = w₂ 0 • EuclideanSpace.single 0 (1 : ℝ) := by
        ext i; fin_cases i; simp [EuclideanSpace.single]
      rw [hw1, hw2, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hw
      have hc : w₁ 0 = w₂ 0 := mul_right_cancel₀ hne hw
      rw [hw1, hw2, hc]
    exact h1.comp h2
  have hrange_φ : N k ∩ W k = range φ := by
    rw [Set.inter_eq_self_of_subset_left (hNW k), hrep k]
    change γ idx.1 '' Ioo a b = range (γ idx.1 ∘ eu1ToIoo a b)
    rw [Set.range_comp, range_eu1ToIoo hab]
  exact ⟨W k, φ, hW_open k, subset_rfl, hNW k hxN, hφ_diff, hφ_emb, hφ_imm, hrange_φ⟩

end DistinctAreas
