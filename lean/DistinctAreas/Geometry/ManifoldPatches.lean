/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Geometry.NearestPoint

/-!
# Closed manifolds in `ℝ^N` with finitely many patches

We describe a closed manifold `S` by an embedding `e` in `ℝ^N`, a smooth retraction of a
neighbourhood onto `S`, and `k` patches `c j`, diffeomorphisms of the ball of radius `2` onto open
subsets of `S`, such that two points whose images in `ℝ^N` have a distance below `1 / (q + 1)` are
in the image of the unit ball under one patch. Every closed manifold has such a description. Its
data are the maps `e ∘ c j` with their derivatives on the closed unit ball.
-/

@[expose] public section

open scoped Manifold ContDiff Topology NNReal
open Set Filter Metric

namespace DistinctAreas

variable {m : ℕ}

/-- A linear map near the identity is invertible. -/
theorem exists_equiv_of_near_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {A : E →L[ℝ] E} (hA : ‖A - 1‖ < 1) :
    ∃ L : E ≃L[ℝ] E, (L : E →L[ℝ] E) = A := by
  have h1 : IsUnit (1 - (1 - A)) := isUnit_one_sub_of_norm_lt_one (by rwa [norm_sub_rev])
  rw [sub_sub_cancel] at h1
  obtain ⟨u, hu⟩ := h1
  exact ⟨ContinuousLinearEquiv.unitsEquiv ℝ E u, hu⟩

/-- A smooth map of the unit ball whose derivative is near the identity is a diffeomorphism onto an
open set. -/
theorem exists_partialDiffeomorph_of_near_one {G : Eu m → Eu m}
    (hG : ∀ y ∈ ball (0 : Eu m) 1, ContDiffAt ℝ ∞ G y)
    (hd : ∀ y ∈ ball (0 : Eu m) 1, ‖fderiv ℝ G y - 1‖ < 1 / 4) :
    ∃ Φ : PartialDiffeomorph (𝓡 m) (𝓡 m) (Eu m) (Eu m) ∞,
      Φ.source = ball 0 1 ∧ Φ.toFun = G := by
  have h0 : (∞ : ℕ∞ω) ≠ 0 := by simp
  have h1 : ApproximatesLinearOn G
      ((ContinuousLinearEquiv.refl ℝ (Eu m) : Eu m ≃L[ℝ] Eu m) : Eu m →L[ℝ] Eu m)
      (ball 0 1) (1 / 4 : ℝ≥0) := by
    intro x hx y hy
    have h2 := (convex_ball (0 : Eu m) 1).norm_image_sub_le_of_norm_fderiv_le'
      (fun z hz => (hG z hz).differentiableAt h0) (fun z hz => (hd z hz).le) hy hx
    simpa using h2
  have h2 : Subsingleton (Eu m) ∨ (1 / 4 : ℝ≥0) <
      ‖((ContinuousLinearEquiv.refl ℝ (Eu m)).symm : Eu m →L[ℝ] Eu m)‖₊⁻¹ := by
    rcases subsingleton_or_nontrivial (Eu m) with h | h
    · exact .inl h
    · right
      have h3 : ‖((ContinuousLinearEquiv.refl ℝ (Eu m)).symm : Eu m →L[ℝ] Eu m)‖₊ = 1 :=
        ContinuousLinearMap.nnnorm_id
      rw [h3, inv_one, ← NNReal.coe_lt_coe]
      norm_num
  let Ψ := h1.toOpenPartialHomeomorph G (ball 0 1) h2 isOpen_ball
  refine ⟨{ toPartialEquiv := Ψ.toPartialEquiv
            open_source := Ψ.open_source
            open_target := Ψ.open_target
            contMDiffOn_toFun := fun y hy => (hG y hy).contMDiffAt.contMDiffWithinAt
            contMDiffOn_invFun := fun z hz => ?_ }, rfl, rfl⟩
  have h3 : Ψ.symm z ∈ ball (0 : Eu m) 1 := Ψ.map_target hz
  obtain ⟨L, hL⟩ := exists_equiv_of_near_one ((hd _ h3).trans (by norm_num))
  have h6 : HasFDerivAt Ψ (L : Eu m →L[ℝ] Eu m) (Ψ.symm z) := by
    rw [hL]
    exact ((hG _ h3).differentiableAt h0).hasFDerivAt
  exact (Ψ.contDiffAt_symm hz h6 (hG _ h3)).contMDiffAt.contMDiffWithinAt

/-- Every point of a closed manifold is the centre of a patch on the ball of radius `2`. -/
theorem exists_unit_patch (S : ClosedManifold m) (x : S) :
    ∃ c : PartialDiffeomorph (𝓡 m) (𝓡 m) (Eu m) S ∞, c.source = ball 0 2 ∧ c.toFun 0 = x := by
  set φ := chartAt (Eu m) x with hφ
  have hx : x ∈ φ.source := mem_chart_source _ x
  obtain ⟨r, hr, hrφ⟩ := Metric.isOpen_iff.1 φ.open_target (φ x) (mem_chart_target _ x)
  have hmap : ∀ y ∈ ball (0 : Eu m) 2, φ x + (r / 2) • y ∈ ball (φ x) r := by
    intro y hy
    rw [mem_ball_zero_iff] at hy
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity)]
    nlinarith
  have hinv : ∀ z ∈ φ.source ∩ φ ⁻¹' ball (φ x) r, (2 / r) • (φ z - φ x) ∈ ball (0 : Eu m) 2 := by
    rintro z ⟨-, hz⟩
    rw [mem_preimage, mem_ball_iff_norm] at hz
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div,
      div_lt_iff₀ hr]
    linarith
  have hr2 : r / 2 * (2 / r) = 1 := by field_simp
  have hs1 : ContDiff ℝ ∞ fun y : Eu m => φ x + (r / 2) • y := by fun_prop
  have hs2 : ContDiff ℝ ∞ fun y : Eu m => (2 / r) • (y - φ x) := by fun_prop
  refine ⟨{ toFun := fun y => φ.symm (φ x + (r / 2) • y)
            invFun := fun z => (2 / r) • (φ z - φ x)
            source := ball 0 2
            target := φ.source ∩ φ ⁻¹' ball (φ x) r
            map_source' := fun y hy => ⟨φ.map_target (hrφ (hmap y hy)), ?_⟩
            map_target' := hinv
            left_inv' := fun y hy => ?_
            right_inv' := fun z hz => ?_
            open_source := isOpen_ball
            open_target := φ.isOpen_inter_preimage isOpen_ball
            contMDiffOn_toFun := (contMDiffOn_chart_symm (I := 𝓡 m) (n := ∞) (x := x)).comp
              hs1.contMDiff.contMDiffOn fun y hy => hrφ (hmap y hy)
            contMDiffOn_invFun := hs2.contMDiff.comp_contMDiffOn
              ((contMDiffOn_chart (I := 𝓡 m) (n := ∞) (x := x)).mono inter_subset_left) },
      rfl, ?_⟩
  · rw [mem_preimage, φ.right_inv (hrφ (hmap y hy))]
    exact hmap y hy
  · rw [φ.right_inv (hrφ (hmap y hy)), add_sub_cancel_left, smul_smul, mul_comm, hr2, one_smul]
  · rw [smul_smul, hr2, one_smul, add_sub_cancel, φ.left_inv hz.1]
  · change φ.symm (φ x + (r / 2) • (0 : Eu m)) = x
    rw [smul_zero, add_zero, φ.left_inv hx]

/-- A Lebesgue number for an open cover of a compact space `X` and an injective continuous map `e`:
two points whose images under `e` are near are in one of finitely many sets of the cover. -/
theorem exists_finset_near_mem {X Y : Type*} [TopologicalSpace X] [CompactSpace X] [MetricSpace Y]
    {V : X → Set X} (hV : ∀ x, IsOpen (V x)) (hxV : ∀ x, x ∈ V x) {e : X → Y} (hec : Continuous e)
    (hei : Function.Injective e) :
    ∃ (t : Finset X) (q : ℕ), ∀ x x', dist (e x) (e x') < 1 / (q + 1 : ℝ) →
      ∃ p ∈ t, x ∈ V p ∧ x' ∈ V p := by
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover V fun x _ => (hV x).mem_nhds (hxV x)
  have hZ : IsCompact (⋃ x ∈ t, V x ×ˢ V x)ᶜ :=
    (isOpen_biUnion fun x _ => (hV x).prod (hV x)).isClosed_compl.isCompact
  have hpos : ∀ z ∈ (⋃ x ∈ t, V x ×ˢ V x)ᶜ, 0 < dist (e z.1) (e z.2) := by
    intro z hz
    refine dist_pos.2 fun h => hz ?_
    have h1 : z.1 = z.2 := hei h
    obtain ⟨x, hxt, hx⟩ := mem_iUnion₂.1 (ht (mem_univ z.1))
    exact mem_iUnion₂.2 ⟨x, hxt, hx, h1 ▸ hx⟩
  obtain ⟨a, ha, haZ⟩ := hZ.exists_forall_le' (f := fun z : X × X => dist (e z.1) (e z.2))
    ((hec.comp continuous_fst).dist (hec.comp continuous_snd)).continuousOn hpos
  obtain ⟨q, hq⟩ := exists_nat_one_div_lt ha
  refine ⟨t, q, fun x x' hxx' => ?_⟩
  have h1 : (x, x') ∈ ⋃ x ∈ t, V x ×ˢ V x := by
    by_contra h
    exact absurd (haZ _ h) (not_le.2 (hxx'.trans hq))
  obtain ⟨p, hpt, hp, hp'⟩ := mem_iUnion₂.1 h1
  exact ⟨p, hpt, hp, hp'⟩

/-- For an embedding `e` of a closed manifold finitely many patches are enough, such that two points
whose images under `e` are near are in the image of the unit ball under one patch. -/
theorem exists_finite_patches {N : ℕ} (S : ClosedManifold m) {e : S → Eu N} (hec : Continuous e)
    (hei : Function.Injective e) :
    ∃ (k q : ℕ) (c : Fin k → PartialDiffeomorph (𝓡 m) (𝓡 m) (Eu m) S ∞),
      (∀ j, (c j).source = ball 0 2) ∧ ∀ x x' : S, dist (e x) (e x') < 1 / (q + 1 : ℝ) →
        ∃ j, ∃ y ∈ ball (0 : Eu m) 1, ∃ y' ∈ ball (0 : Eu m) 1,
          (c j).toFun y = x ∧ (c j).toFun y' = x' := by
  choose c hcs hcx using exists_unit_patch S
  have hV : ∀ x, IsOpen ((c x).toFun '' ball 0 1) := fun x =>
    (c x).toOpenPartialHomeomorph.isOpen_image_of_subset_source isOpen_ball
      ((ball_subset_ball one_le_two).trans (hcs x).ge)
  obtain ⟨t, q, ht⟩ := exists_finset_near_mem (V := fun x => (c x).toFun '' ball 0 1) hV
    (fun x => ⟨0, mem_ball_self one_pos, hcx x⟩) hec hei
  refine ⟨t.card, q, fun j => c (t.equivFin.symm j), fun j => hcs _, fun x x' hxx' => ?_⟩
  obtain ⟨p, hpt, ⟨y, hy, hyx⟩, ⟨y', hy', hyx'⟩⟩ := ht x x' hxx'
  obtain ⟨j, hj⟩ : ∃ j, (t.equivFin.symm j : S) = p :=
    ⟨t.equivFin ⟨p, hpt⟩, by rw [Equiv.symm_apply_apply]⟩
  subst hj
  exact ⟨j, y, hy, y', hy', hyx, hyx'⟩

/-- A closed manifold of dimension `m` with an embedding in `ℝ^N`, a smooth retraction of a
neighbourhood, and `k` patches. Points of `ℝ^N` on the manifold with a distance below `1 / (q + 1)`
are in the image of the unit ball under one of the patches. -/
structure PatchedManifold (m N k q : ℕ) where
  /-- The manifold. -/
  S : ClosedManifold m
  /-- The embedding. -/
  e : EuclideanEmbedding m S N
  /-- The neighbourhood. -/
  O : Set (Eu N)
  /-- The retraction. -/
  ρ : Eu N → S
  /-- The patches. -/
  c : Fin k → PartialDiffeomorph (𝓡 m) (𝓡 m) (Eu m) S ∞
  isOpen : IsOpen O
  range_subset : range e.1 ⊆ O
  smooth : ContMDiffOn (𝓡 N) (𝓡 m) ∞ ρ O
  retract : ∀ p, ρ (e.1 p) = p
  source : ∀ j, (c j).source = ball 0 2
  cover : ∀ x x' : S, dist (e.1 x) (e.1 x') < 1 / (q + 1 : ℝ) →
    ∃ j, ∃ y ∈ ball (0 : Eu m) 1, ∃ y' ∈ ball (0 : Eu m) 1,
      (c j).toFun y = x ∧ (c j).toFun y' = x'

/-- Every closed manifold has a description with finitely many patches. -/
theorem exists_patchedManifold (S : ClosedManifold m) :
    ∃ (N k q : ℕ) (P : PatchedManifold m N k q), P.S = S := by
  obtain ⟨N, e, O, ρ, hO, heO, hρ, hρe⟩ := exists_embedding_retraction S
  obtain ⟨k, q, c, hc, hcov⟩ := exists_finite_patches S e.2.1.continuous e.2.2.1
  exact ⟨N, k, q, ⟨S, e, O, ρ, c, hO, heO, hρ, hρe, hc, hcov⟩, rfl⟩

namespace PatchedManifold

variable {N k q : ℕ} (P : PatchedManifold m N k q) (j : Fin k)

/-- A patch as a map into `ℝ^N`. -/
def coordMap (y : Eu m) : Eu N := P.e.1 ((P.c j).toFun y)

/-- The patches are smooth maps into `ℝ^N`. -/
theorem contDiffOn_coordMap : ContDiffOn ℝ ∞ (P.coordMap j) (ball 0 2) := by
  have h1 := (P.c j).contMDiffOn_toFun
  rw [P.source j] at h1
  exact contMDiffOn_iff_contDiffOn.1 (P.e.2.1.comp_contMDiffOn h1)

theorem contDiffAt_coordMap {y : Eu m} (hy : y ∈ closedBall (0 : Eu m) 1) :
    ContDiffAt ℝ ∞ (P.coordMap j) y :=
  (P.contDiffOn_coordMap j).contDiffAt
    (isOpen_ball.mem_nhds (closedBall_subset_ball one_lt_two hy))

/-- The data of a patch: the map into `ℝ^N` and its derivative on the closed unit ball. -/
noncomputable def jet : C(closedBall (0 : Eu m) 1, Eu N × (Eu m →L[ℝ] Eu N)) where
  toFun y := (P.coordMap j y, fderiv ℝ (P.coordMap j) y)
  continuous_toFun := by
    have h1 := P.contDiffOn_coordMap j
    have h2 : ContinuousOn (fun y => (P.coordMap j y, fderiv ℝ (P.coordMap j) y))
        (closedBall 0 1) :=
      (h1.continuousOn.prodMk (h1.continuousOn_fderiv_of_isOpen isOpen_ball (by simp))).mono
        (closedBall_subset_ball one_lt_two)
    exact continuousOn_iff_continuous_domRestrict.1 h2

/-- The points of `ℝ^N` that the retraction maps into a patch. -/
def domain : Set (Eu N) := P.O ∩ P.ρ ⁻¹' (P.c j).target

/-- The coordinates of the retraction of a point in a patch. -/
def coordInv (z : Eu N) : Eu m := (P.c j).invFun (P.ρ z)

/-- The points that the retraction maps into a patch form an open set. -/
theorem isOpen_domain : IsOpen (P.domain j) :=
  P.smooth.continuousOn.isOpen_inter_preimage P.isOpen (P.c j).open_target

/-- The coordinates of the retraction are smooth. -/
theorem contDiffOn_coordInv : ContDiffOn ℝ ∞ (P.coordInv j) (P.domain j) :=
  contMDiffOn_iff_contDiffOn.1 ((P.c j).contMDiffOn_invFun.comp
    (P.smooth.mono inter_subset_left) fun _ hz => hz.2)

theorem coordMap_mem_domain {y : Eu m} (hy : y ∈ ball (0 : Eu m) 2) :
    P.coordMap j y ∈ P.domain j := by
  refine ⟨P.range_subset (mem_range_self _), ?_⟩
  rw [mem_preimage, coordMap, P.retract]
  exact (P.c j).map_source (by rwa [P.source j])

/-- The coordinates of a point of a patch. -/
theorem coordInv_coordMap {y : Eu m} (hy : y ∈ ball (0 : Eu m) 2) :
    P.coordInv j (P.coordMap j y) = y := by
  rw [coordInv, coordMap, P.retract]
  exact (P.c j).left_inv (by rwa [P.source j])

/-- The open set of all data that are near enough to the data of `P`. -/
def region : Set (Eu N × (Eu m →L[ℝ] Eu N)) :=
  {v | v.1 ∈ P.domain j ∧ ‖fderiv ℝ (P.coordInv j) v.1 ∘L v.2 - 1‖ < 1 / 4 ∧
    ‖v.1 - P.e.1 (P.ρ v.1)‖ < 1 / (2 * (q + 1 : ℝ))}

/-- The data that are near enough to the data of `P` form an open set. -/
theorem isOpen_region : IsOpen (P.region j) := by
  have hA : IsOpen (Prod.fst ⁻¹' P.domain j : Set (Eu N × (Eu m →L[ℝ] Eu N))) :=
    (P.isOpen_domain j).preimage continuous_fst
  have h1 : ContinuousOn (fun v : Eu N × (Eu m →L[ℝ] Eu N) =>
      ‖fderiv ℝ (P.coordInv j) v.1 ∘L v.2 - 1‖) (Prod.fst ⁻¹' P.domain j) := by
    have h2 : ContinuousOn (fun v : Eu N × (Eu m →L[ℝ] Eu N) => fderiv ℝ (P.coordInv j) v.1)
        (Prod.fst ⁻¹' P.domain j) :=
      ((P.contDiffOn_coordInv j).continuousOn_fderiv_of_isOpen (P.isOpen_domain j)
        (by simp)).comp continuousOn_fst fun _ hv => hv
    exact ((h2.clm_comp continuousOn_snd).sub continuousOn_const).norm
  have h3 : ContinuousOn (fun v : Eu N × (Eu m →L[ℝ] Eu N) => ‖v.1 - P.e.1 (P.ρ v.1)‖)
      (Prod.fst ⁻¹' P.domain j) :=
    (continuousOn_fst.sub (P.e.2.1.continuous.comp_continuousOn
      (P.smooth.continuousOn.comp continuousOn_fst fun _ hv => hv.1))).norm
  have h4 := (h1.isOpen_inter_preimage hA (isOpen_Iio (a := (1 / 4 : ℝ)))).inter
    (h3.isOpen_inter_preimage hA (isOpen_Iio (a := 1 / (2 * (q + 1 : ℝ)))))
  convert h4 using 1
  ext v
  exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.1, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2.2⟩⟩

/-- The data of `P` are in the open set that belongs to `P`. -/
theorem jet_mem_region (y : closedBall (0 : Eu m) 1) : P.jet j y ∈ P.region j := by
  have hy : (y : Eu m) ∈ ball (0 : Eu m) 2 := closedBall_subset_ball one_lt_two y.2
  have hdom := P.coordMap_mem_domain j hy
  refine ⟨hdom, ?_, ?_⟩
  · have h1 : HasFDerivAt (P.coordInv j) (fderiv ℝ (P.coordInv j) (P.coordMap j y))
        (P.coordMap j y) :=
      (((P.contDiffOn_coordInv j).contDiffAt ((P.isOpen_domain j).mem_nhds
        hdom)).differentiableAt (by simp)).hasFDerivAt
    have h2 := ((P.contDiffAt_coordMap j y.2).differentiableAt (by simp)).hasFDerivAt
    have h3 : P.coordInv j ∘ P.coordMap j =ᶠ[𝓝 (y : Eu m)] id := by
      filter_upwards [isOpen_ball.mem_nhds hy] with z hz using P.coordInv_coordMap j hz
    have h4 : fderiv ℝ (P.coordInv j) (P.coordMap j y) ∘L fderiv ℝ (P.coordMap j) y = 1 :=
      (h1.comp (y : Eu m) h2).unique ((hasFDerivAt_id (y : Eu m)).congr_of_eventuallyEq h3)
    change ‖fderiv ℝ (P.coordInv j) (P.coordMap j y) ∘L fderiv ℝ (P.coordMap j) y - 1‖ < 1 / 4
    rw [h4, sub_self, norm_zero]
    norm_num
  · change ‖P.e.1 ((P.c j).toFun y) - P.e.1 (P.ρ (P.e.1 ((P.c j).toFun y)))‖ < _
    rw [P.retract, sub_self, norm_zero]
    positivity

end PatchedManifold

end DistinctAreas
