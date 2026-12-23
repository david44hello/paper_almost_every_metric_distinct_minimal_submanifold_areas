/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Minimal.Graph

/-!
# Two minimal pieces through one point

Two immersed solutions of the minimal surface equation are written as graphs over the same plane.
If one of them runs into the other on open sets close to the common point, then their images agree
near this point.
-/

@[expose] public section

open scoped ContDiff Topology
open Set Filter

namespace DistinctAreas

variable {m n : ℕ}

/-- Smooth maps are twice continuously differentiable. -/
theorem two_le_infty : (2 : WithTop ℕ∞) ≤ ∞ :=
  WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)

/-- **The inverse function theorem** for smooth maps of `ℝ^m`, with a smooth inverse and injective
derivatives on the whole domain. -/
theorem exists_smooth_inverse {τ : Eu m → Eu m} {x₀ : Eu m} (hτ : ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ ∞ τ x)
    (hi : Function.Injective (fderiv ℝ τ x₀)) :
    ∃ e : OpenPartialHomeomorph (Eu m) (Eu m), x₀ ∈ e.source ∧ (∀ x ∈ e.source, e x = τ x) ∧
      (∀ x ∈ e.source, ContDiffAt ℝ ∞ τ x) ∧
      ∀ t ∈ e.target, ContDiffAt ℝ ∞ e.symm t ∧ Function.Injective (fderiv ℝ e.symm t) := by
  have h0 := hτ.self_of_nhds
  let L : Eu m ≃L[ℝ] Eu m := (LinearEquiv.ofInjectiveEndo (fderiv ℝ τ x₀).toLinearMap
    hi).toContinuousLinearEquiv
  have hL : (L : Eu m →L[ℝ] Eu m) = fderiv ℝ τ x₀ := by ext v; rfl
  have h1 : HasFDerivAt τ (L : Eu m →L[ℝ] Eu m) x₀ := by
    rw [hL]; exact (h0.differentiableAt (by simp)).hasFDerivAt
  let e₀ := h0.toOpenPartialHomeomorph τ h1 (by simp)
  have hx₀ : x₀ ∈ e₀.source := h0.mem_toOpenPartialHomeomorph_source h1 (by simp)
  have he₀ : ∀ x, e₀ x = τ x := fun x => rfl
  set s : Set (Eu m) := {x | ContDiffAt ℝ ∞ τ x ∧
    fderiv ℝ τ x ∈ range ((↑) : (Eu m ≃L[ℝ] Eu m) → Eu m →L[ℝ] Eu m)} with hs
  have hsn : s ∈ 𝓝 x₀ := by
    refine hτ.and ?_
    have h2 : ContinuousAt (fderiv ℝ τ) x₀ := (h0.fderiv_right (m := ∞) (by simp)).continuousAt
    exact h2.eventually_mem (by rw [← hL]; exact ContinuousLinearEquiv.nhds L)
  let e := e₀.restr s
  have hsrc : e.source = e₀.source ∩ interior s := rfl
  refine ⟨e, ⟨hx₀, mem_interior_iff_mem_nhds.2 hsn⟩, fun x _ => rfl,
    fun x hx => (interior_subset hx.2).1, fun t ht => ?_⟩
  have hx : e.symm t ∈ e.source := e.map_target ht
  obtain ⟨h3, L', hL'⟩ := interior_subset hx.2
  have h4 : HasFDerivAt e (L' : Eu m →L[ℝ] Eu m) (e.symm t) := by
    rw [hL']
    exact (h3.differentiableAt (by simp)).hasFDerivAt
  have h5 : ContDiffAt ℝ ∞ e.symm t := e.contDiffAt_symm ht h4 h3
  refine ⟨h5, ?_⟩
  have h6 : HasFDerivAt (e ∘ e.symm) ((L' : Eu m →L[ℝ] Eu m) ∘L fderiv ℝ e.symm t) t :=
    h4.comp t (h5.differentiableAt (by simp)).hasFDerivAt
  have h7 : e ∘ e.symm =ᶠ[𝓝 t] id := by
    filter_upwards [e.open_target.mem_nhds ht] with u hu using e.right_inv hu
  have h8 := (h7.hasFDerivAt_iff.1 h6).unique (hasFDerivAt_id t)
  intro v w hvw
  have h9 : ∀ v, L' (fderiv ℝ e.symm t v) = v := fun v =>
    congrArg (fun A : Eu m →L[ℝ] Eu m => A v) h8
  rw [← h9 v, ← h9 w, hvw]

/-- **An immersed solution as a graph.** If `T ∘ dF (x₀)` is injective, then `F` is near `x₀` a
graph over `ℝ^m` for the projection `T`: `F = Φ ∘ T ∘ F`, and `Φ` solves the minimal surface
equation. -/
theorem exists_minimal_graph {b : Eu n → Bil n} {O : Set (Eu n)} (T : Eu n →L[ℝ] Eu m)
    {F : Eu m → Eu n} {x₀ : Eu m}
    (hF : ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ ∞ F x ∧ F x ∈ O ∧ IsMinimalAt b F x)
    (hi : Function.Injective (T ∘L fderiv ℝ F x₀)) :
    ∃ e : OpenPartialHomeomorph (Eu m) (Eu m), x₀ ∈ e.source ∧ (∀ x ∈ e.source, e x = T (F x)) ∧
      ∀ t ∈ e.target, ContDiffAt ℝ ∞ (F ∘ e.symm) t ∧ (F ∘ e.symm) t ∈ O ∧
        T ((F ∘ e.symm) t) = t ∧ IsMinimalAt b (F ∘ e.symm) t := by
  set τ : Eu m → Eu m := fun x => T (F x) with hτ
  have h1 : ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ ∞ τ x :=
    hF.mono fun x hx => T.contDiff.contDiffAt.comp x hx.1
  have h2 : fderiv ℝ τ x₀ = T ∘L fderiv ℝ F x₀ :=
    (T.hasFDerivAt.comp x₀ (hF.self_of_nhds.1.differentiableAt (by simp)).hasFDerivAt).fderiv
  obtain ⟨e₀, he0, heq, -, hinv⟩ := exists_smooth_inverse h1 (by rw [h2]; exact hi)
  set s : Set (Eu m) := {x | ContDiffAt ℝ ∞ F x ∧ F x ∈ O ∧ IsMinimalAt b F x} with hs
  let e := e₀.restr s
  have hsub : ∀ t ∈ e.target, t ∈ e₀.target ∧ e₀.symm t ∈ s := fun t ht =>
    ⟨ht.1, interior_subset ht.2⟩
  refine ⟨e, ⟨he0, mem_interior_iff_mem_nhds.2 hF⟩, fun x hx => heq x hx.1, fun t ht => ?_⟩
  obtain ⟨ht0, h3, h4, h5⟩ := hsub t ht
  obtain ⟨h6, h7⟩ := hinv t ht0
  refine ⟨h3.comp t h6, h4, ?_, h5.comp (h3.of_le two_le_infty) (h6.of_le two_le_infty) h7⟩
  have h8 := heq _ (e₀.map_target ht0)
  rw [e₀.right_inv ht0] at h8
  exact h8.symm

/-- **Two minimal pieces through one point.** Let `b` be a smooth field of scalar products on an
open set of `ℝ^n`. Let `F` and `G` be immersions that satisfy the minimal surface equation near `x₀`
and near `y₀`, with `F x₀ = G y₀`. If arbitrarily close to `x₀` there are open sets that `F` maps
into the image of small neighbourhoods of `y₀` under `G`, then near the common point the two images
agree. -/
theorem images_agree_of_minimal {b : Eu n → Bil n} {O : Set (Eu n)} (hO : IsOpen O)
    (hb : ContDiffOn ℝ ∞ b O) (hbs : ∀ z ∈ O, ∀ v w, b z v w = b z w v)
    (hbp : ∀ z ∈ O, ∀ v, v ≠ 0 → 0 < b z v v) {F G : Eu m → Eu n} {x₀ y₀ : Eu m}
    (hF : ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ ∞ F x ∧ F x ∈ O ∧ IsMinimalAt b F x)
    (hG : ∀ᶠ y in 𝓝 y₀, ContDiffAt ℝ ∞ G y ∧ G y ∈ O ∧ IsMinimalAt b G y)
    (hFi : Function.Injective (fderiv ℝ F x₀)) (hGi : Function.Injective (fderiv ℝ G y₀))
    (h0 : F x₀ = G y₀)
    (h : ∀ N ∈ 𝓝 x₀, ∀ N' ∈ 𝓝 y₀, ∃ U ⊆ N, IsOpen U ∧ U.Nonempty ∧ ∀ x ∈ U, F x ∈ G '' N') :
    (∀ N' ∈ 𝓝 y₀, ∀ᶠ x in 𝓝 x₀, F x ∈ G '' N') ∧ ∀ N ∈ 𝓝 x₀, ∀ᶠ y in 𝓝 y₀, G y ∈ F '' N := by
  -- a linear map that inverts the derivative of `G`
  obtain ⟨T₀, hT₀⟩ := (fderiv ℝ G y₀).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 hGi)
  let T : Eu n →L[ℝ] Eu m := LinearMap.toContinuousLinearMap T₀
  have hTG : ∀ v, T (fderiv ℝ G y₀ v) = v := fun v => congrArg (fun A : Eu m →ₗ[ℝ] Eu m => A v) hT₀
  obtain ⟨e, he0, heq, he⟩ := exists_minimal_graph T hG fun v w hvw => by
    rw [← hTG v, ← hTG w]; exact hvw
  set Γ : Eu m → Eu n := G ∘ e.symm with hΓ
  have hΓG : ∀ y ∈ e.source, Γ (T (G y)) = G y := fun y hy => by
    rw [← heq y hy, hΓ, Function.comp_apply, e.left_inv hy]
  -- on small open sets `F` runs in the graph of `Γ`
  have hrun : ∀ x, F x ∈ G '' e.source → F x = Γ (T (F x)) := by
    rintro x ⟨y, hy, hyx⟩
    rw [← hyx, hΓG y hy]
  have ht₀ : T (F x₀) ∈ e.target := by
    rw [h0, ← heq y₀ he0]; exact e.map_source he0
  have hFx := hF.self_of_nhds.1
  have hΓx := (he _ ht₀).1
  have hcomp : ContDiffAt ℝ ∞ (fun x => Γ (T (F x))) x₀ :=
    ContDiffAt.comp (g := Γ) (f := fun x => T (F x)) x₀ hΓx
      (T.contDiff.contDiffAt.comp x₀ hFx)
  have hfr : ∃ᶠ x in 𝓝 x₀, F =ᶠ[𝓝 x] fun x => Γ (T (F x)) := by
    rw [frequently_iff]
    intro N hN
    obtain ⟨U, hUN, hU, ⟨x, hx⟩, hFG⟩ := h N hN _ (e.open_source.mem_nhds he0)
    exact ⟨x, hUN hx, by filter_upwards [hU.mem_nhds hx] with z hz using hrun z (hFG z hz)⟩
  have hD : fderiv ℝ F x₀ = fderiv ℝ (fun x => Γ (T (F x))) x₀ :=
    eq_of_frequently_eq (hFx.fderiv_right (m := ∞) (by simp)).continuousAt
      (hcomp.fderiv_right (m := ∞) (by simp)).continuousAt (hfr.mono fun x hx => hx.fderiv_eq)
  have hD' : ∀ v, fderiv ℝ F x₀ v = fderiv ℝ Γ (T (F x₀)) (T (fderiv ℝ F x₀ v)) := by
    intro v
    have h1 : HasFDerivAt (fun x => Γ (T (F x)))
        (fderiv ℝ Γ (T (F x₀)) ∘L (T ∘L fderiv ℝ F x₀)) x₀ :=
      HasFDerivAt.comp (g := Γ) (f := fun x => T (F x)) x₀
        (hΓx.differentiableAt (by simp)).hasFDerivAt
        (T.hasFDerivAt.comp x₀ (hFx.differentiableAt (by simp)).hasFDerivAt)
    have h2 := congrArg (fun A : Eu m →L[ℝ] Eu n => A v) (hD.trans h1.fderiv)
    exact h2
  have hTF : Function.Injective (T ∘L fderiv ℝ F x₀) := by
    intro v w hvw
    refine hFi ?_
    rw [hD' v, hD' w]
    exact congrArg _ hvw
  obtain ⟨e', he0', heq', he'⟩ := exists_minimal_graph T hF hTF
  set Φ : Eu m → Eu n := F ∘ e'.symm with hΦ
  have hΦF : ∀ x ∈ e'.source, Φ (T (F x)) = F x := fun x hx => by
    rw [← heq' x hx, hΦ, Function.comp_apply, e'.left_inv hx]
  have ht₀' : T (F x₀) ∈ e'.target := by
    rw [← heq' x₀ he0']; exact e'.map_source he0'
  -- the two graphs agree
  have hagree : Φ =ᶠ[𝓝 (T (F x₀))] Γ := by
    refine eventuallyEq_of_minimal_graphs T hO hb hbs hbp
      (by filter_upwards [e'.open_target.mem_nhds ht₀'] with t ht using he' t ht)
      (by filter_upwards [e.open_target.mem_nhds ht₀] with t ht using he t ht) fun N hN => ?_
    have h1 : e'.source ∩ e' ⁻¹' N ∈ 𝓝 x₀ := by
      refine inter_mem (e'.open_source.mem_nhds he0') ((e'.continuousAt he0').preimage_mem_nhds ?_)
      rw [heq' x₀ he0']; exact hN
    obtain ⟨U, hUN, hU, hUne, hFG⟩ := h _ h1 _ (e.open_source.mem_nhds he0)
    refine ⟨e' '' U, ?_, e'.isOpen_image_of_subset_source hU fun x hx => (hUN hx).1,
      hUne.image _, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact (hUN hx).2
    · rintro _ ⟨x, hx, rfl⟩
      rw [heq' x (hUN hx).1, hΦF x (hUN hx).1]
      exact hrun x (hFG x hx)
  constructor
  · intro N' hN'
    have h1 : ContinuousAt (fun x => T (F x)) x₀ := T.continuous.continuousAt.comp hFx.continuousAt
    have h2 : ∀ᶠ t in 𝓝 (T (F x₀)), e.symm t ∈ N' := by
      refine (e.symm.continuousAt ht₀).eventually_mem ?_
      have h3 : e.symm (T (F x₀)) = y₀ := by rw [h0, ← heq y₀ he0, e.left_inv he0]
      rw [h3]; exact hN'
    filter_upwards [h1.eventually hagree, h1.eventually h2, e'.open_source.mem_nhds he0']
      with x h3 h4 h5
    exact ⟨_, h4, h3.symm.trans (hΦF x h5)⟩
  · intro N hN
    have hGy := hG.self_of_nhds.1
    have ht : T (G y₀) = T (F x₀) := by rw [h0]
    have h1 : Tendsto (fun y => T (G y)) (𝓝 y₀) (𝓝 (T (F x₀))) := by
      rw [← ht]; exact T.continuous.continuousAt.comp hGy.continuousAt
    have h2 : ∀ᶠ t in 𝓝 (T (F x₀)), e'.symm t ∈ N := by
      refine (e'.symm.continuousAt ht₀').eventually_mem ?_
      have h3 : e'.symm (T (F x₀)) = x₀ := by rw [← heq' x₀ he0', e'.left_inv he0']
      rw [h3]; exact hN
    filter_upwards [h1.eventually hagree, h1.eventually h2, e.open_source.mem_nhds he0]
      with y h3 h4 h5
    exact ⟨_, h4, h3.trans (hΓG y h5)⟩

end DistinctAreas
