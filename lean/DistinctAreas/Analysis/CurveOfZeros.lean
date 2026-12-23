/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Analysis.Reduction

/-!
# Curves of zeros of a map with a Fredholm derivative

Let `H (s, u)` be a smooth map between Banach spaces, and let the derivative in `u` at a zero
`(0, u₀)` be a Fredholm operator. A family `v s` of zeros that is continuous at `s = 0` is smooth
there if a projection of `v s` onto the finite-dimensional kernel of this derivative is smooth. We
also construct such projections from linear functions that separate the points of the kernel.
-/

@[expose] public section

open scoped ContDiff Topology
open Filter Set ContinuousLinearMap

namespace DistinctAreas

/-- **Families of zeros are smooth.** Let `H (s, u)` be a smooth map between Banach spaces, let
`H (0, u₀) = 0`, and let the derivative `J` of `H (0, ·)` at `u₀` be a Fredholm operator. Let `Q` be
a bounded projection onto the kernel of `J`. A family `v s` of zeros of `H (s, ·)` with `v 0 = u₀`
that is continuous at `s = 0` is smooth at `0` if `Q (v s)` is smooth near `0`. -/
theorem contDiffAt_of_zeros {X U F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {H : X × U → F}
    (hH : ContDiff ℝ ∞ H) {u₀ : U} (h0 : H (0, u₀) = 0) {J : U →L[ℝ] F}
    (hJ : fderiv ℝ H (0, u₀) ∘L .inr ℝ X U = J) (hfred : J.IsFredholm)
    (Q : U →L[ℝ] J.ker) (hQ : ∀ k : J.ker, Q k = k) {v : X → U} (hv0 : v 0 = u₀)
    (hv : ContinuousAt v 0) (hz : ∀ᶠ s in 𝓝 0, H (s, v s) = 0) {O : Set X} (hO : IsOpen O)
    (h0O : (0 : X) ∈ O) (hq : ContDiffOn ℝ ∞ (fun s => Q (v s)) O) : ContDiffAt ℝ ∞ v 0 := by
  have : FiniteDimensional ℝ J.ker := hfred.finite_ker
  obtain ⟨P, hP⟩ : J.range.ClosedComplemented := hfred.closedComplemented_range
  have : CompleteSpace J.range := hfred.isClosed_range.completeSpace_coe
  let Ψ : X × U → J.ker × J.range := fun z => (Q z.2 - Q (v z.1), P (H z))
  have hO' : IsOpen (O ×ˢ (univ : Set U)) := hO.prod isOpen_univ
  have hz₀ : ((0, u₀) : X × U) ∈ O ×ˢ (univ : Set U) := ⟨h0O, mem_univ _⟩
  have hq' : ContDiffOn ℝ ∞ (fun z : X × U => Q (v z.1)) (O ×ˢ (univ : Set U)) :=
    hq.comp contDiff_fst.contDiffOn fun z hz => hz.1
  have hΨ : ContDiffOn ℝ ∞ Ψ (O ×ˢ (univ : Set U)) :=
    ((Q.contDiff.comp contDiff_snd).contDiffOn.sub hq').prodMk (P.contDiff.comp hH).contDiffOn
  have hΨ0 : Ψ (0, u₀) = 0 := by simp [Ψ, h0, hv0]
  have hder : fderiv ℝ Ψ (0, u₀) ∘L .inr ℝ X U = Q.prod (P ∘L J) := by
    have h1 : HasFDerivAt (fun u => Ψ (0, u)) (fderiv ℝ Ψ (0, u₀) ∘L .inr ℝ X U) u₀ :=
      ((hΨ.contDiffAt (hO'.mem_nhds hz₀)).differentiableAt (by simp)).hasFDerivAt.comp u₀
        (hasFDerivAt_prodMk_right 0 u₀)
    have h2 : HasFDerivAt (fun u => H (0, u)) J u₀ := by
      rw [← hJ]
      exact (hH.differentiable (by simp) _).hasFDerivAt.comp u₀ (hasFDerivAt_prodMk_right 0 u₀)
    have h3 : HasFDerivAt (fun u => Ψ (0, u)) (Q.prod (P ∘L J)) u₀ :=
      (Q.hasFDerivAt.sub_const (Q (v 0))).prodMk (P.hasFDerivAt.comp u₀ h2)
    exact h1.unique h3
  have hinv : (fderiv ℝ Ψ (0, u₀) ∘L .inr ℝ X U).IsInvertible := by
    rw [hder]
    have hinj : (Q.prod (P ∘L J)).ker = ⊥ := by
      rw [LinearMap.ker_eq_bot']
      intro w hw
      have hw1 : Q w = 0 := congrArg Prod.fst hw
      have hw2 : P (J w) = 0 := congrArg Prod.snd hw
      have hJw : J w = 0 := by
        have := hP ⟨J w, LinearMap.mem_range_self _ w⟩
        rw [hw2] at this
        exact (congrArg Subtype.val this).symm
      have := hQ ⟨w, hJw⟩
      rw [hw1] at this
      exact (congrArg Subtype.val this).symm
    have hsurj : (Q.prod (P ∘L J)).range = ⊤ := by
      rw [LinearMap.range_eq_top]
      rintro ⟨k, ⟨g, w, rfl⟩⟩
      refine ⟨w - Q w + k, Prod.ext ?_ ?_⟩
      · simp [hQ]
      · have hk : J (k : U) = 0 := k.2
        have hw : J (Q w : U) = 0 := (Q w).2
        have := hP ⟨J w, LinearMap.mem_range_self _ w⟩
        simpa [hk, hw] using this
    exact ⟨ContinuousLinearEquiv.ofBijective _ hinj hsurj, by ext v <;> simp⟩
  obtain ⟨ψ, -, hψs, hψu⟩ := exists_smooth_implicit hO' hz₀ hΨ hΨ0 hinv
  have hlift : Tendsto (fun s => (s, v s)) (𝓝 (0 : X)) (𝓝 (0, u₀)) := by
    have := (continuousAt_id (x := (0 : X))).prodMk hv
    simpa [ContinuousAt, hv0] using this
  refine hψs.self_of_nhds.congr_of_eventuallyEq ?_
  filter_upwards [hlift.eventually hψu, hz] with s hs hs'
  exact (hs (by simp [Ψ, hs'])).symm

/-- Finitely many members of a family of linear functions that separates the points of a
finite-dimensional space already separate its points. -/
theorem exists_finset_separating {V ι : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (f : ι → V →ₗ[ℝ] ℝ) (hf : ∀ v, (∀ i, f i v = 0) → v = 0) :
    ∃ J : Finset ι, ∀ v, (∀ i ∈ J, f i v = 0) → v = 0 := by
  classical
  let N : Finset ι → Submodule ℝ V := fun J => ⨅ i ∈ J, (f i).ker
  have hN : ∀ J v, v ∈ N J ↔ ∀ i ∈ J, f i v = 0 := fun J v => by simp [N, Submodule.mem_iInf]
  obtain ⟨-, ⟨J, rfl⟩, hmin⟩ := wellFounded_lt.has_min
    (range fun J => Module.finrank ℝ (N J)) (range_nonempty _)
  refine ⟨J, fun v hv => hf v fun i => ?_⟩
  by_contra hne
  refine hmin _ ⟨insert i J, rfl⟩ (Submodule.finrank_lt_finrank_of_lt ?_)
  refine lt_of_le_of_ne (fun w hw => (hN J w).2 fun j hj =>
    (hN _ w).1 hw j (Finset.mem_insert_of_mem hj)) fun h => hne ?_
  exact (hN _ v).1 (h ▸ (hN J v).2 hv) i (Finset.mem_insert_self i J)

/-- **A projection onto a finite-dimensional subspace** from a family of continuous linear functions
that separates its points. -/
theorem exists_projection_of_separating {U ι : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (V : Submodule ℝ U) [FiniteDimensional ℝ V] (f : ι → U →L[ℝ] ℝ)
    (hf : ∀ v ∈ V, (∀ i, f i v = 0) → v = 0) :
    ∃ (J : Finset ι) (w : J → V), ∀ v : V, ∑ j : J, f j v • w j = v := by
  classical
  obtain ⟨J, hJ⟩ := exists_finset_separating (fun i => (f i).toLinearMap ∘ₗ V.subtype)
    fun v hv => Subtype.ext (hf v v.2 hv)
  let Λ : V →ₗ[ℝ] J → ℝ := LinearMap.pi fun j => (f j).toLinearMap ∘ₗ V.subtype
  have hΛ : Λ.ker = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    exact fun v hv => hJ v fun i hi => congrFun hv ⟨i, hi⟩
  obtain ⟨T, hT⟩ := Λ.exists_leftInverse_of_injective hΛ
  refine ⟨J, fun j => T (Pi.single j 1), fun v => ?_⟩
  have h1 : T (Λ v) = v := DFunLike.congr_fun hT v
  conv_rhs => rw [← h1, LinearMap.pi_apply_eq_sum_univ T (Λ v)]
  refine Finset.sum_congr rfl fun j _ => ?_
  beta_reduce
  congr 2
  funext i
  simp [Pi.single_apply, eq_comm]

end DistinctAreas
