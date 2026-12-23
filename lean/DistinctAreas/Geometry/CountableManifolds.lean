/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Defs.All
public import DistinctAreas.Geometry.ManifoldPatches

/-!
# There are countably many closed smooth manifolds up to diffeomorphism

Two closed manifolds in the same `ℝ^N` with the same number of patches are diffeomorphic if the
patches are near in `C¹`: the retraction onto the first manifold, restricted to the second one, is a
bijective local diffeomorphism. The patches are points of a space with a countable base, so
countably many manifolds are enough.
-/

@[expose] public section

open scoped Manifold ContDiff Topology
open Set Filter Metric

namespace DistinctAreas

/-- **There are countably many closed smooth manifolds** of each dimension up to diffeomorphism. -/
def CountablyManyClosedManifolds : Prop :=
  ∀ m : ℕ, ∃ T : ℕ → ClosedManifold m, ∀ S : ClosedManifold m, ∃ j,
    Nonempty (S ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ T j)

variable {m N k q : ℕ}

/-- If the data of `P` are near the data of `P₀`, the two manifolds are diffeomorphic. -/
theorem PatchedManifold.nonempty_diffeomorph (P₀ P : PatchedManifold m N k q)
    (h : ∀ j y, P.jet j y ∈ P₀.region j) : Nonempty (P.S ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ P₀.S) := by
  have hq : (0 : ℝ) < 1 / (q + 1 : ℝ) := by positivity
  let F : P.S → P₀.S := fun x => P₀.ρ (P.e.1 x)
  let G : Fin k → Eu m → Eu m := fun j => P₀.coordInv j ∘ P.coordMap j
  have hreg : ∀ j, ∀ y ∈ ball (0 : Eu m) 1,
      (P.coordMap j y, fderiv ℝ (P.coordMap j) y) ∈ P₀.region j :=
    fun j y hy => h j ⟨y, ball_subset_closedBall hy⟩
  have hinv : ∀ j, ∀ y ∈ ball (0 : Eu m) 1,
      ContDiffAt ℝ ∞ (P₀.coordInv j) (P.coordMap j y) := fun j y hy =>
    (P₀.contDiffOn_coordInv j).contDiffAt ((P₀.isOpen_domain j).mem_nhds (hreg j y hy).1)
  have hmap : ∀ j, ∀ y ∈ ball (0 : Eu m) 1, ContDiffAt ℝ ∞ (P.coordMap j) y :=
    fun j y hy => P.contDiffAt_coordMap j (ball_subset_closedBall hy)
  have hG : ∀ j, ∀ y ∈ ball (0 : Eu m) 1, ContDiffAt ℝ ∞ (G j) y :=
    fun j y hy => (hinv j y hy).comp y (hmap j y hy)
  have hd : ∀ j, ∀ y ∈ ball (0 : Eu m) 1, ‖fderiv ℝ (G j) y - 1‖ < 1 / 4 := by
    intro j y hy
    have h1 : fderiv ℝ (G j) y =
        fderiv ℝ (P₀.coordInv j) (P.coordMap j y) ∘L fderiv ℝ (P.coordMap j) y :=
      fderiv_comp y ((hinv j y hy).differentiableAt (by simp))
        ((hmap j y hy).differentiableAt (by simp))
    rw [h1]
    exact (hreg j y hy).2.1
  choose Γ hΓs hΓ using fun j => exists_partialDiffeomorph_of_near_one (hG j) (hd j)
  -- in the patches `F` is the map `G j`
  have hsrc : ∀ j, ∀ y ∈ ball (0 : Eu m) 1, G j y ∈ (P₀.c j).source :=
    fun j y hy => (P₀.c j).map_target (hreg j y hy).1.2
  have hF : ∀ j, ∀ y ∈ ball (0 : Eu m) 1, (P₀.c j).toFun (G j y) = F ((P.c j).toFun y) :=
    fun j y hy => (P₀.c j).right_inv (hreg j y hy).1.2
  have hdist : ∀ x, ‖P.e.1 x - P₀.e.1 (F x)‖ < 1 / (2 * (q + 1 : ℝ)) := by
    intro x
    obtain ⟨j, y, hy, -, -, rfl, -⟩ := P.cover x x (by rwa [dist_self])
    exact (hreg j y hy).2.2
  -- `F` is a local diffeomorphism
  have hloc : IsLocalDiffeomorph (𝓡 m) (𝓡 m) ∞ F := by
    intro x
    obtain ⟨j, y, hy, -, -, rfl, -⟩ := P.cover x x (by rwa [dist_self])
    have hy2 : y ∈ (P.c j).source := by
      rw [P.source j]
      exact ball_subset_ball one_le_two hy
    let Ψ := ((P.c j).symm.trans (Γ j)).trans (P₀.c j)
    have hΨ : Ψ.toPartialEquiv = ((P.c j).toPartialEquiv.symm.trans (Γ j).toPartialEquiv).trans
        (P₀.c j).toPartialEquiv := by
      simp [Ψ]
    have hsub : ∀ z ∈ Ψ.source, z ∈ (P.c j).target ∧ (P.c j).invFun z ∈ ball (0 : Eu m) 1 := by
      intro z hz
      rw [hΨ] at hz
      exact ⟨hz.1.1, hΓs j ▸ hz.1.2⟩
    have hfun : ∀ z ∈ Ψ.source, F z = Ψ.toFun z := by
      intro z hz
      obtain ⟨h1, h2⟩ := hsub z hz
      have h3 := hF j _ h2
      rw [show (P.c j).toFun ((P.c j).invFun z) = z from (P.c j).right_inv h1, ← hΓ j] at h3
      rw [hΨ]
      exact h3.symm
    have hmem : (P.c j).toFun y ∈ Ψ.source := by
      have h1 : (P.c j).invFun ((P.c j).toFun y) = y := (P.c j).left_inv hy2
      rw [hΨ]
      refine ⟨⟨(P.c j).map_source hy2, ?_⟩, ?_⟩
      · change (P.c j).invFun ((P.c j).toFun y) ∈ (Γ j).source
        rw [h1, hΓs j]
        exact hy
      · change (Γ j).toFun ((P.c j).invFun ((P.c j).toFun y)) ∈ (P₀.c j).source
        rw [h1, hΓ j]
        exact hsrc j y hy
    let Φ : PartialDiffeomorph (𝓡 m) (𝓡 m) P.S P₀.S ∞ :=
      { toFun := F
        invFun := Ψ.invFun
        source := Ψ.source
        target := Ψ.target
        map_source' := fun z hz => by rw [hfun z hz]; exact Ψ.map_source hz
        map_target' := fun z hz => Ψ.map_target hz
        left_inv' := fun z hz => by rw [hfun z hz]; exact Ψ.left_inv hz
        right_inv' := fun z hz => (hfun _ (Ψ.map_target hz)).trans (Ψ.right_inv hz)
        open_source := Ψ.open_source
        open_target := Ψ.open_target
        contMDiffOn_toFun := Ψ.contMDiffOn_toFun.congr hfun
        contMDiffOn_invFun := Ψ.contMDiffOn_invFun }
    exact Φ.isLocalDiffeomorphAt (𝓡 m) (𝓡 m) ∞ hmem
  -- `F` is injective
  have hinj : Function.Injective F := by
    intro x x' hxx'
    have h1 : dist (P.e.1 x) (P.e.1 x') < 1 / (q + 1 : ℝ) := by
      have h2 := hdist x
      have h3 := hdist x'
      rw [← dist_eq_norm] at h2 h3
      rw [← hxx', dist_comm] at h3
      have h4 : 1 / (q + 1 : ℝ) = 1 / (2 * (q + 1 : ℝ)) + 1 / (2 * (q + 1 : ℝ)) := by
        field_simp
        norm_num
      rw [h4]
      exact (dist_triangle _ _ _).trans_lt (add_lt_add h2 h3)
    obtain ⟨j, y, hy, y', hy', rfl, rfl⟩ := P.cover x x' h1
    rw [← hF j y hy, ← hF j y' hy'] at hxx'
    have h2 : G j y = G j y' :=
      (P₀.c j).injOn (hsrc j y hy) (hsrc j y' hy') hxx'
    rw [← hΓ j] at h2
    rw [(Γ j).injOn (hΓs j ▸ hy) (hΓs j ▸ hy') h2]
  -- `F` is surjective, since its image is open and closed
  have hsurj : Function.Surjective F := by
    have hclopen : IsClopen (range F) :=
      ⟨(isCompact_range hloc.contMDiff.continuous).isClosed, hloc.isOpen_range⟩
    intro z
    obtain ⟨j, y, hy, -, -, rfl, -⟩ := P₀.cover z z (by rwa [dist_self])
    have h0 : (0 : Eu m) ∈ ball (0 : Eu m) 1 := mem_ball_self one_pos
    have h1 : IsPreconnected ((P₀.c j).toFun '' ball 0 2) := by
      refine (convex_ball (0 : Eu m) 2).isPreconnected.image _ ?_
      rw [← P₀.source j]
      exact (P₀.c j).contMDiffOn_toFun.continuousOn
    exact h1.subset_isClopen hclopen
      ⟨_, ⟨G j 0, P₀.source j ▸ hsrc j 0 h0, hF j 0 h0⟩, mem_range_self _⟩
      ⟨y, ball_subset_ball one_le_two hy, rfl⟩
  exact ⟨hloc.diffeomorphOfBijective ⟨hinj, hsurj⟩⟩

/-- Let `d` map objects to points of a space with a countable base. If every object `a` is related
to all objects whose points are near `d a`, then countably many objects represent all others. -/
theorem exists_countable_representatives {α X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] (d : α → X) (R : α → α → Prop)
    (h : ∀ a, ∃ W ∈ 𝓝 (d a), ∀ b, d b ∈ W → R b a) :
    ∃ C : Set α, C.Countable ∧ ∀ b, ∃ a ∈ C, R b a := by
  let _ : TopologicalSpace α := TopologicalSpace.induced d inferInstance
  have _ : SecondCountableTopology α := TopologicalSpace.secondCountableTopology_induced α X d
  choose W hW hWR using h
  obtain ⟨C, hC, hCu⟩ := TopologicalSpace.countable_cover_nhds (f := fun a => d ⁻¹' W a)
    fun a => (continuous_induced_dom (f := d)).continuousAt.preimage_mem_nhds (hW a)
  refine ⟨C, hC, fun b => ?_⟩
  obtain ⟨a, ha, hb⟩ := mem_iUnion₂.1 (hCu.ge (mem_univ b))
  exact ⟨a, ha, hWR a b hb⟩

/-- The unit sphere in `ℝ^(m + 1)` as a closed manifold. -/
noncomputable def sphereManifold (m : ℕ) : ClosedManifold m :=
  haveI : IsManifold (𝓡 m) ∞ (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :=
    IsManifold.of_le (n := ω) le_top
  haveI : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :=
    ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  { carrier := sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 }

/-- **There are countably many closed smooth manifolds** of each dimension up to diffeomorphism. -/
theorem countablyManyClosedManifolds : CountablyManyClosedManifolds := by
  intro m
  have h1 : ∀ p : ℕ × ℕ × ℕ, ∃ C : Set (PatchedManifold m p.1 p.2.1 p.2.2), C.Countable ∧
      ∀ P : PatchedManifold m p.1 p.2.1 p.2.2, ∃ P₀ ∈ C,
        Nonempty (P.S ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ P₀.S) := by
    intro p
    refine exists_countable_representatives
      (fun P : PatchedManifold m p.1 p.2.1 p.2.2 => P.jet)
      (fun P P₀ => Nonempty (P.S ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ P₀.S)) fun P₀ =>
        ⟨{d | ∀ j, MapsTo (d j) univ (P₀.region j)}, ?_,
          fun P hP => P₀.nonempty_diffeomorph P fun j y => hP j (mem_univ y)⟩
    refine eventually_all.2 fun j => ?_
    exact (continuous_apply j).continuousAt.eventually (ContinuousMap.eventually_mapsTo
      isCompact_univ (P₀.isOpen_region j) fun y _ => P₀.jet_mem_region j y)
  choose C hC hCS using h1
  have h2 : ∀ S : ClosedManifold m, ∃ S₀ ∈ ⋃ p, PatchedManifold.S '' C p,
      Nonempty (S ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ S₀) := by
    intro S
    obtain ⟨N, k, q, P, rfl⟩ := exists_patchedManifold S
    obtain ⟨P₀, hP₀, hP⟩ := hCS (N, k, q) P
    exact ⟨P₀.S, mem_iUnion.2 ⟨(N, k, q), P₀, hP₀, rfl⟩, hP⟩
  obtain ⟨S₀, hS₀, -⟩ := h2 (sphereManifold m)
  obtain ⟨T, hT⟩ := (countable_iUnion fun p => (hC p).image _).exists_eq_range ⟨S₀, hS₀⟩
  refine ⟨T, fun S => ?_⟩
  obtain ⟨S₁, hS₁, h3⟩ := h2 S
  rw [hT] at hS₁
  obtain ⟨j, rfl⟩ := hS₁
  exact ⟨j, h3⟩

end DistinctAreas
