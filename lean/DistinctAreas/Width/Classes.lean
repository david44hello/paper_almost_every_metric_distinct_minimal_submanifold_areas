/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Width.Blocks
public import DistinctAreas.Width.Sums
public import DistinctAreas.Width.GeodesicLimits
public import DistinctAreas.Main.Embedded

/-!
# The classes that realize the widths

For `3 ≤ n ≤ 7` the class of connected closed embedded minimal hypersurfaces with index at most `p`
realizes the width `ω_p`, by the theorems of Irie, Marques, Neves and of Sharp. For `n = 2` the
class of closed geodesics does, by the theorem of Chodosh and Mantoulidis and the compactness of
closed geodesics of bounded length.
-/

@[expose] public section

open scoped Manifold ContDiff Topology ENNReal
open MeasureTheory Set Filter

namespace DistinctAreas

/-- A sum with multiplicities `q a ≥ 1` over a nonempty finite index set is a sum of a nonempty
finite list. -/
theorem exists_list_of_multiplicities {α : Type*} {N : ℕ} (hN : 1 ≤ N) (q : Fin N → ℕ)
    (hq : ∀ a, 1 ≤ q a) (V : Fin N → α) (mass : α → ℝ≥0∞) :
    ∃ (R : ℕ) (e : Fin R → Fin N), 1 ≤ R ∧ ∑ i, mass (V (e i)) = ∑ a, q a * mass (V a) := by
  let e : (Σ a : Fin N, Fin (q a)) ≃ Fin (∑ a, q a) := finSigmaFinEquiv
  refine ⟨∑ a, q a, fun i => (e.symm i).1, ?_, ?_⟩
  · exact (hq ⟨0, hN⟩).trans (Finset.single_le_sum (f := q) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ _))
  · rw [e.symm.sum_comp (fun y : Σ a : Fin N, Fin (q a) => mass (V y.1)), Fintype.sum_sigma]
    simp

variable {n : ℕ} {M : ClosedManifold n}

/-- The varifolds of the connected closed embedded minimal hypersurfaces with index at most `p`. -/
def hypersurfaceClass (p : ℕ) (g : SymTensor n M) : Set (Measure (Plane n M)) :=
  {V | ∃ (S : ClosedManifold (n - 1)) (f : S → M), IsEmbeddedMinimal g S f ∧
    morseIndex g S f ≤ p ∧ V = immersedVarifold g S f}

/-- The mass of the varifold of an immersion is the area. -/
theorem immersedVarifold_mass {m : ℕ} (g : SymTensor n M) {S : ClosedManifold m} {f : S → M}
    (hf : ContMDiff (𝓡 m) (𝓡 n) ∞ f) (hi : ∀ x, Function.Injective (mfderiv (𝓡 m) (𝓡 n) f x)) :
    immersedVarifold g S f univ = areaMeasure g S f univ := by
  unfold immersedVarifold
  rw [Measure.map_apply (measurable_tangentPlane hf hi) MeasurableSet.univ, preimage_univ]

/-- **For `3 ≤ n ≤ 7`** the class of minimal hypersurfaces with index at most `p` realizes `ω_p`. -/
theorem realizesWidth_hypersurfaces (hR : WidthsRealizedByHypersurfaces)
    (hC : CompactnessBoundedIndex) (h3 : 3 ≤ n) (h7 : n ≤ 7) (hM : ConnectedSpace M) {p : ℕ}
    (hp : 1 ≤ p) : RealizesWidth p (hypersurfaceClass (M := M) p) where
  mem := by
    rintro g - V ⟨S, f, hf, -, rfl⟩
    rw [stationaryClass, ite_eq_right (by omega)]
    exact ⟨S, f, hf.minimal, rfl⟩
  realized := by
    intro g hg
    obtain ⟨N, S, f, q, hN, hf, -, hw, hind⟩ := hR n M h3 h7 hM g hg p hp
    obtain ⟨R, e, hR1, hsum⟩ := exists_list_of_multiplicities hN q (fun a => (hf a).2)
      (fun a => immersedVarifold g (S a) (f a)) fun V => V univ
    refine ⟨R, fun i => immersedVarifold g (S (e i)) (f (e i)), hR1, fun i => ?_, ?_⟩
    · refine ⟨S (e i), f (e i), (hf _).1, le_trans ?_ hind, rfl⟩
      exact Finset.single_le_sum (f := fun a => morseIndex g (S a) (f a)) (fun _ _ => zero_le)
        (Finset.mem_univ (e i))
    · rw [hsum, hw]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [immersedVarifold_mass g (hf a).1.minimal.smooth (hf a).1.minimal.immersion]
  compact := by
    intro s g hsM hg hs V Λ hV
    choose hVB hVΛ using hV
    choose S f hf hI hVf using hVB
    obtain ⟨φ, T, h, q, hφ, hq, hT, hTI, hlim⟩ := hC n M h3 h7 hM s g hsM hg hs S f Λ p fun j => by
      refine ⟨hf j, ?_, hI j⟩
      have h1 := hVΛ j
      rwa [hVf j, measureReal_def, immersedVarifold_mass (s j) (hf j).minimal.smooth
        (hf j).minimal.immersion, ← measureReal_def] at h1
    refine ⟨φ, immersedVarifold g T h, q, hφ, hq, ⟨T, h, hT, hTI, rfl⟩, ?_⟩
    simpa only [hVf] using hlim

/-- The varifolds of the closed geodesics. -/
def geodesicClass (g : SymTensor n M) : Set (Measure (Plane n M)) :=
  {V | ∃ γ : ℝ → M, IsClosedGeodesic g γ ∧ V = curveVarifold g γ}

/-- **For `n = 2`** the class of closed geodesics realizes `ω_p`. -/
theorem realizesWidth_geodesics (hR : WidthsRealizedByGeodesics) {M : ClosedManifold 2}
    (hM : ConnectedSpace M) {p : ℕ} (hp : 1 ≤ p) :
    RealizesWidth p (geodesicClass (n := 2) (M := M)) where
  mem := by
    rintro g hg V ⟨γ, hγ, rfl⟩
    exact (hγ.curveVarifold_mem hg).1
  realized := by
    intro g hg
    obtain ⟨N, σ, q, hN, hσ, -, hw⟩ := hR M hM g hg p hp
    obtain ⟨R, e, hR1, hsum⟩ := exists_list_of_multiplicities hN q (fun a => (hσ a).2)
      (fun a => curveVarifold g (σ a)) fun V => V univ
    refine ⟨R, fun i => curveVarifold g (σ (e i)), hR1,
      fun i => ⟨σ (e i), (hσ _).1.toIsClosedGeodesic, rfl⟩, ?_⟩
    rw [hsum, hw]
    refine Finset.sum_congr rfl fun a _ => ?_
    obtain ⟨h1, h2, -⟩ := (hσ a).1.toIsClosedGeodesic.curveVarifold_mem hg
    rw [← h2, ofReal_measureReal (isIntegralVarifold_of_mem h1).1]
  compact := by
    intro s g hsM hg hs V Λ hV
    choose hVB hVΛ using hV
    choose γ hγ hVγ using hVB
    obtain ⟨φ, σ, hφ, hσ, hlim⟩ := exists_tendsto_closedGeodesic hsM hg hs hγ (Λ := Λ) fun j => by
      have h1 := hVΛ j
      rwa [hVγ j, ((hγ j).curveVarifold_mem (hsM j)).2.1] at h1
    refine ⟨φ, curveVarifold g σ, 1, hφ, le_rfl, ⟨σ, hσ, rfl⟩, ?_⟩
    simpa only [hVγ, one_smul] using hlim

/-- **Existence in Theorem 1.3 (a).** For `2 ≤ n ≤ 7` every width is the mass of an element of
`S_{n-1}(g)`. This uses only the theorems of Irie, Marques, Neves and of Chodosh, Mantoulidis. -/
theorem exists_mem_stationaryClass_width (hR : WidthsRealizedByHypersurfaces)
    (hG : WidthsRealizedByGeodesics) (h2 : 2 ≤ n) (h7 : n ≤ 7) (hM : ConnectedSpace M) {p : ℕ}
    (hp : 1 ≤ p) {g : SymTensor n M} (hg : g ∈ Met n M) :
    ∃ V ∈ stationaryClass g (n - 1), V univ = width g p := by
  have key : ∃ (R : ℕ) (V : Fin R → Measure (Plane n M)), 1 ≤ R ∧
      (∀ i, V i ∈ stationaryClass g (n - 1)) ∧ width g p = ∑ i, V i univ := by
    rcases h2.eq_or_lt with rfl | h3
    · obtain ⟨N, σ, q, hN, hσ, -, hw⟩ := hG M hM g hg p hp
      obtain ⟨R, e, hR1, hsum⟩ := exists_list_of_multiplicities hN q (fun a => (hσ a).2)
        (fun a => curveVarifold g (σ a)) fun V => V univ
      refine ⟨R, fun i => curveVarifold g (σ (e i)), hR1,
        fun i => ((hσ _).1.toIsClosedGeodesic.curveVarifold_mem hg).1, ?_⟩
      rw [hsum, hw]
      refine Finset.sum_congr rfl fun a _ => ?_
      obtain ⟨h1, h2, -⟩ := (hσ a).1.toIsClosedGeodesic.curveVarifold_mem hg
      rw [← h2, ofReal_measureReal (isIntegralVarifold_of_mem h1).1]
    · obtain ⟨N, S, f, q, hN, hf, -, hw, -⟩ := hR n M h3 h7 hM g hg p hp
      obtain ⟨R, e, hR1, hsum⟩ := exists_list_of_multiplicities hN q (fun a => (hf a).2)
        (fun a => immersedVarifold g (S a) (f a)) fun V => V univ
      refine ⟨R, fun i => immersedVarifold g (S (e i)) (f (e i)), hR1, fun i => ?_, ?_⟩
      · rw [stationaryClass, ite_eq_right (by omega)]
        exact ⟨S (e i), f (e i), (hf _).1.minimal, rfl⟩
      · rw [hsum, hw]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [immersedVarifold_mass g (hf a).1.minimal.smooth (hf a).1.minimal.immersion]
  obtain ⟨R, V, hR1, hV, hw⟩ := key
  refine ⟨∑ i, V i, sum_mem_stationaryClass hg (by omega) hR1 hV, ?_⟩
  rw [hw, Measure.finsetSum_apply]

/-- **Every width in codimension one is realized by a class** for `2 ≤ n ≤ 7`. -/
theorem exists_realizesWidth (hR : WidthsRealizedByHypersurfaces) (hG : WidthsRealizedByGeodesics)
    (hC : CompactnessBoundedIndex) (h2 : 2 ≤ n) (h7 : n ≤ 7) (hM : ConnectedSpace M) {p : ℕ}
    (hp : 1 ≤ p) : ∃ B : SymTensor n M → Set (Measure (Plane n M)), RealizesWidth p B := by
  rcases h2.eq_or_lt with rfl | h3
  · exact ⟨_, realizesWidth_geodesics hG hM hp⟩
  · exact ⟨_, realizesWidth_hypersurfaces hR hC h3 h7 hM hp⟩

end DistinctAreas
