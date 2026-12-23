/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Equidistribution.NullSets
public import DistinctAreas.Main.Borel
public import DistinctAreas.Main.ShyForm

/-!
# The set of metrics in Theorem 1.4 is residual and has a shy complement

The defect sets are closed in the set of all metrics, by the property (T), and they are null on
lines. So the argument for Theorem 1.1 applies to the exceptional sets of Theorem 1.1 and to the
defect sets together.
-/

@[expose] public section

open scoped Manifold ContDiff Topology ENNReal
open MeasureTheory Set Filter

namespace DistinctAreas

variable {n : ℕ} {M : ClosedManifold n}

/-- The mean trace is continuous in the metric and the tensor. -/
theorem tendsto_meanTrace {s : ℕ → SymTensor n M} {g : SymTensor n M} (hsM : ∀ j, s j ∈ Met n M)
    (hg : g ∈ Met n M) (hs : Tendsto s atTop (𝓝 g)) (k : SymTensor n M) :
    Tendsto (fun j => meanTrace (s j) k) atTop (𝓝 (meanTrace g k)) := by
  obtain ⟨h1, h2⟩ := tendsto_integral_trace hsM hg hs (tendsto_const_nhds (x := k))
  exact ((tendsto_const_nhds.div h1 (totalVolume_pos hg).ne').mul h2).const_mul _

/-- **The defect sets are closed** in the set of all metrics. -/
theorem defectSet_closed (hn : 2 ≤ n) {B : ℕ → SymTensor n M → Set (Measure (Plane n M))}
    (hB : ∀ p, 1 ≤ p → RealizesWidth p (B p)) (k : SymTensor n M) (I j : ℕ) :
    ∃ C, IsClosed C ∧ defectSet B k I j = C ∩ Met n M := by
  have hfc : FirstCountableTopology (SymTensor n M) := firstCountable_tensors
  refine ⟨closure (defectSet B k I j), isClosed_closure,
    Subset.antisymm (fun g hg => ⟨subset_closure hg, hg.1⟩) ?_⟩
  rintro g ⟨hg, hgM⟩
  obtain ⟨s, hs, hsg⟩ := mem_closure_iff_seq_limit.1 hg
  refine ⟨hgM, fun p hjp hp => ?_⟩
  choose V hV hVd using fun l => (hs l).2 p hjp hp
  obtain ⟨φ, W, hφ, hW, hlim⟩ := (hB p hp).exists_tendsto hn (fun l => (hs l).1) hgM hsg hV
  refine ⟨W, hW, ?_⟩
  have hfin : ∀ (g' : SymTensor n M), g' ∈ Met n M → ∀ X ∈ realizers (B p) p g',
      0 < X univ ∧ X univ ≠ ⊤ := fun g' hg' X hX => by
    rw [hX.2]
    exact (hB p hp).width_pos hn hg'
  have hsφ : Tendsto (fun l => s (φ l)) atTop (𝓝 g) := hsg.comp hφ.tendsto_atTop
  have h1 := hlim.tendsto_massDerivative (fun l => (hfin _ (hs (φ l)).1 _ (hV (φ l))).2)
    (hfin g hgM W hW).2 (fun l => (hs (φ l)).1) hgM hsφ (tendsto_const_nhds (x := k))
  have h2 := hlim.tendsto_mass
  have hpos : W.real univ ≠ 0 :=
    (ENNReal.toReal_pos (hfin g hgM W hW).1.ne' (hfin g hgM W hW).2).ne'
  have h3 := ((h1.const_mul 2).div h2 hpos).sub
    (tendsto_meanTrace (fun l => (hs (φ l)).1) hgM hsφ k)
  exact ge_of_tendsto h3 (Eventually.of_forall fun l => hVd (φ l))

/-- The metrics of Theorem 1.4 for a sequence `κ` of tensors: the property (1) holds, and the metric
lies in no defect set of a tensor `κ i`. -/
def equidistributionSet (B : ℕ → SymTensor n M → Set (Measure (Plane n M)))
    (κ : ℕ → SymTensor n M) : Set (SymTensor n M) :=
  {g | g ∈ Met n M ∧ HasIndependentMasses g ∧ ∀ i I j, g ∉ defectSet B (κ i) I j}

/-- **The set of metrics in Theorem 1.4 is residual, and its complement is shy.** -/
theorem residual_and_shy_equidistributionSet (hn : 2 ≤ n)
    (hmod : ∀ m, 1 ≤ m → m ≤ n - 1 → HasSoundModels M m)
    {B : ℕ → SymTensor n M → Set (Measure (Plane n M))} (hB : ∀ p, 1 ≤ p → RealizesWidth p (B p))
    {a : ℝ} (ha : 0 < a) (hW : ∀ g ∈ Met n M,
      Tendsto (fun p : ℕ => (width g p).toReal * (p : ℝ) ^ (-(1 / n : ℝ))) atTop
        (𝓝 (a * totalVolume g ^ ((n - 1 : ℝ) / n))))
    {κ : ℕ → SymTensor n M} (hκ : DenseRange κ) :
    {g : Met n M | g.1 ∈ equidistributionSet B κ} ∈ residual (Met n M) ∧
      IsShy {g : SymTensor n M | g ∈ Met n M ∧ g ∉ equidistributionSet B κ} := by
  have hfc : FirstCountableTopology (SymTensor n M) := firstCountable_tensors
  have hmod' : ∀ m, 1 ≤ m → m ≤ n - 1 → HasModels M m := fun m h1 h2 => (hmod m h1 h2).hasModels
  obtain ⟨A, hA⟩ := exists_models_all hn hmod'
  let Fam := allMetrics (M := M) κ
  let ι := (Σ N : ℕ, (Fin N → ℕ) × (Fin N → ℚ) × ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ)
  let R : ι → Set (SymTensor n M) := Sum.elim
    (fun x => exceptionalSet Fam A x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
    fun y => defectSet B (κ y.1) y.2.1 y.2.2
  let d : ι → ℕ := Sum.elim (fun x => x.2.2.2.1) fun y => y.1
  obtain ⟨h1, h2⟩ := residual_and_shy (Good := equidistributionSet B κ) (ι := ι) isOpen_Met R κ d
    (hasRandomSeries_symTensor κ)
    (fun g hg hbad => by
      by_cases hind : HasIndependentMasses g
      · have h3 : ∃ i I j, g ∈ defectSet B (κ i) I j := by
          by_contra! hcon
          exact hbad ⟨hg, hind, hcon⟩
        obtain ⟨i, I, j, h⟩ := h3
        exact ⟨Sum.inr (i, I, j), h⟩
      · obtain ⟨N, j, c, i, I, h⟩ :=
          exists_mem_exceptionalSet Fam (separates_allMetrics hκ) hA (p := g) hg hind
        exact ⟨Sum.inl ⟨N, j, c, i, I⟩, h⟩)
    (fun x => by
      rcases x with x | y
      · exact exceptionalSet_closed Fam A _ _ _ _
      · exact defectSet_closed hn hB _ _ _)
    (fun x g => by
      rcases x with x | y
      · exact exceptionalSet_null Fam A _ _ _ _ g
      · exact volume_defectSet_line hn (hmod' (n - 1) (by omega) le_rfl) hB ha hW _ _ _ g)
  refine ⟨h1, h2.isShy ?_⟩
  -- the complement is a Borel set
  let _ : MeasurableSpace (SymTensor n M) := borel _
  have hBS : BorelSpace (SymTensor n M) := ⟨rfl⟩
  have h3 : {g : SymTensor n M | g ∈ Met n M ∧ g ∉ equidistributionSet B κ} =
      {g | g ∈ Met n M ∧ ¬ HasIndependentMasses g} ∪
        ⋃ y : ℕ × ℕ × ℕ, defectSet B (κ y.1) y.2.1 y.2.2 := by
    ext g
    simp only [mem_ofPred_eq, mem_union, mem_iUnion, equidistributionSet, Prod.exists]
    constructor
    · rintro ⟨hg, h⟩
      by_cases hind : HasIndependentMasses g
      · right
        by_contra! hcon
        exact h ⟨hg, hind, hcon⟩
      · exact Or.inl ⟨hg, hind⟩
    · rintro (⟨hg, h⟩ | ⟨i, I, j, h⟩)
      · exact ⟨hg, fun h' => h h'.2.1⟩
      · exact ⟨h.1, fun h' => h'.2.2 i I j h⟩
  rw [h3]
  refine (measurableSet_not_hasIndependentMasses hn hmod).union (MeasurableSet.iUnion fun y => ?_)
  obtain ⟨C, hC, hCD⟩ := defectSet_closed hn hB (κ y.1) y.2.1 y.2.2
  rw [hCD]
  exact hC.measurableSet.inter isOpen_Met.measurableSet

end DistinctAreas
