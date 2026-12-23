/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Paper.ClosedGeodesics
public import DistinctAreas.Geometry.TangentLines
public import DistinctAreas.Network.GeodesicEquation
public import DistinctAreas.Network.NetVarifold
public import DistinctAreas.Main.Corollaries

/-!
# Corollary 1.2, part (c)

For a metric with the property (1) the lengths of all primitive closed geodesics, up to
orientation, are linearly independent over `ℚ`.
-/

@[expose] public section

open scoped Manifold ContDiff Topology
open MeasureTheory Set Filter

namespace DistinctAreas

variable {n : ℕ} {M : ClosedManifold n} {g : SymTensor n M}

/-- The length of a curve with constant speed is the speed. -/
theorem curveLength_eq_of_speed {γ : ℝ → M} {l : ℝ} (hl : 0 < l)
    (h : ∀ t, curveForm g γ t = l ^ 2) : curveLength g γ = l := by
  simp only [curveLength, h, Real.sqrt_sq hl.le, intervalIntegral.integral_const, sub_zero,
    one_smul]

/-- The velocity of a closed geodesic is never zero. -/
theorem IsClosedGeodesic.velocity_ne_zero {γ : ℝ → M} (hγ : IsClosedGeodesic g γ) (t : ℝ) :
    mfderiv 𝓘(ℝ) (𝓡 n) γ t (1 : ℝ) ≠ 0 := by
  obtain ⟨l, hl, h⟩ := hγ.speed
  exact velocity_ne_zero_of_speed hl (h t)

/-- **The varifold of a closed geodesic** is a nonzero stationary integral 1-varifold, and its mass
is the length. -/
theorem IsClosedGeodesic.curveVarifold_mem (hg : g ∈ Met n M) {γ : ℝ → M}
    (hγ : IsClosedGeodesic g γ) : curveVarifold g γ ∈ stationaryClass g 1 ∧
      (curveVarifold g γ).real univ = curveLength g γ ∧ 0 < curveLength g γ := by
  obtain ⟨l, hl, hspeed⟩ := hγ.speed
  have hi : ∀ t ∈ Icc (0 : ℝ) 1, mfderiv 𝓘(ℝ) (𝓡 n) γ t (1 : ℝ) ≠ 0 := fun t _ =>
    hγ.velocity_ne_zero t
  obtain ⟨hfin, hmass⟩ := curveVarifold_univ (g := g) hγ.smooth hi
  have hpos : 0 < curveLength g γ := (curveLength_eq_of_speed hl hspeed).symm ▸ hl
  refine ⟨?_, hmass, hpos⟩
  rw [stationaryClass, ite_eq_left rfl]
  refine ⟨fun h0 => ?_, isIntegralVarifold_curveVarifold g hγ.smooth hi, hfin, fun Φ hΦ hΦ0 => ?_⟩
  · have h1 : (curveVarifold g γ).real univ = curveLength g γ := hmass
    rw [h0, measureReal_zero, Pi.zero_apply] at h1
    exact hpos.ne h1
  · have hΨ : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 n) ∞ fun x : ℝ × ℝ => Φ (x.1, γ x.2) :=
      hΦ.comp (contDiff_fst.contMDiff.prodMk (hγ.smooth.comp contDiff_snd.contMDiff))
    have h1 := hγ.critical _ hΨ (fun t => hΦ0 _) fun s t => by simp only [hγ.periodic]
    have h2 := hasDerivAt_length hΨ hl (fun t _ => by simp only [hΦ0]; exact hspeed t) h1
    rw [zero_div] at h2
    refine h2.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    exact (integral_planeJacobian_curveVarifold hg hγ.smooth hi
      (hΦ.comp (contMDiff_const.prodMk contMDiff_id))).2

/-- **A geodesic is determined by one tangent line.** If two closed geodesics have a common point
and the same tangent line there, then one of them is a reparametrization `t ↦ γ (s ± λ t)` of the
other, where `λ` is the quotient of the lengths. -/
theorem IsClosedGeodesic.eq_of_tangent (hg : g ∈ Met n M) {γ δ : ℝ → M} (hγ : IsClosedGeodesic g γ)
    (hδ : IsClosedGeodesic g δ) {s t : ℝ} (h : curvePlane γ s = curvePlane δ t) :
    (∀ r, δ (t + r) = γ (s + curveLength g δ / curveLength g γ * r)) ∨
      ∀ r, δ (t + r) = γ (s - curveLength g δ / curveLength g γ * r) := by
  obtain ⟨A⟩ := nonempty_ambient M
  obtain ⟨c, hc, hpos⟩ := A.exists_metric_pos hg
  obtain ⟨l, hl, hls⟩ := hγ.speed
  obtain ⟨m, hm, hms⟩ := hδ.speed
  rw [curveLength_eq_of_speed hl hls, curveLength_eq_of_speed hm hms]
  obtain ⟨hpt, μ, hμ⟩ := exists_smul_of_curvePlane_eq A.e hγ.smooth hδ.smooth h
  -- the quotient of the velocities, from the speeds
  have hμl : (μ * l) ^ 2 = m ^ 2 := by
    have h1 := A.bil_metric_embedding g hγ.smooth s
    have h2 := A.bil_metric_embedding g hδ.smooth t
    rw [hls] at h1
    rw [hms, hμ, ← hpt] at h2
    simp only [map_smul, smul_apply, smul_eq_mul] at h2
    rw [h1] at h2
    linear_combination h2
  -- both sides solve the same differential equation
  have hall : ∀ r, δ (t + r) = γ (s + μ * r) := by
    obtain ⟨h1, h1'⟩ := (hγ.isExtremalCurve A).rescale s μ
    obtain ⟨h2, h2'⟩ := (hδ.isExtremalCurve A).rescale t 1
    have h3 := h2.eq_of_initial (contDiff_metric_const A g) hc hpos h1
      (by simp only [mul_zero, add_zero]; exact hpt.symm)
      (by rw [h1', h2']; simp only [mul_zero, add_zero, one_smul]; exact hμ)
    intro r
    have h4 := congrFun h3 r
    simp only [one_mul] at h4
    exact A.e.2.2.1 h4
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hμl with h1 | h1
  · left
    intro r
    rw [hall, eq_div_of_mul_eq hl.ne' h1]
  · right
    intro r
    have h2 : μ = -(m / l) := by
      rw [← neg_div]
      exact eq_div_of_mul_eq hl.ne' h1
    rw [hall, h2, neg_mul, sub_eq_add_neg]

/-- A closed geodesic with the same tangent line as a primitive closed geodesic is not shorter. -/
theorem IsPrimitiveGeodesic.one_le_length_ratio (hg : g ∈ Met n M) {γ δ : ℝ → M}
    (hγ : IsPrimitiveGeodesic g γ) (hδ : IsClosedGeodesic g δ) {s t : ℝ}
    (h : curvePlane γ s = curvePlane δ t) : 1 ≤ curveLength g δ / curveLength g γ := by
  have hq : 0 < curveLength g δ / curveLength g γ :=
    div_pos (hδ.curveVarifold_mem hg).2.2 (hγ.toIsClosedGeodesic.curveVarifold_mem hg).2.2
  have hor := hγ.toIsClosedGeodesic.eq_of_tangent hg hδ h
  generalize curveLength g δ / curveLength g γ = q at hq hor
  by_contra hlt
  -- otherwise `q` is a period of `γ` that is smaller than `1`
  obtain ⟨x, hx⟩ := hγ.primitive q hq (not_le.1 hlt)
  refine hx ?_
  have hq' := hq.ne'
  rcases hor with h1 | h1
  · have h2 := h1 ((x - s) / q)
    have h3 := h1 ((x - s) / q + 1)
    rw [← add_assoc, hδ.periodic, h2, show s + q * ((x - s) / q) = x by field_simp; ring,
      show s + q * ((x - s) / q + 1) = x + q by field_simp; ring] at h3
    exact h3.symm
  · have h2 := h1 ((s - x) / q - 1)
    have h3 := h1 ((s - x) / q - 1 + 1)
    rw [← add_assoc, hδ.periodic, h2, show s - q * ((s - x) / q - 1) = x + q by field_simp; ring,
      show s - q * ((s - x) / q - 1 + 1) = x by field_simp; ring] at h3
    exact h3

/-- **Two primitive closed geodesics with a common tangent line** are the same up to the starting
point and the orientation. -/
theorem IsPrimitiveGeodesic.sameUpToOrientation (hg : g ∈ Met n M) {γ δ : ℝ → M}
    (hγ : IsPrimitiveGeodesic g γ) (hδ : IsPrimitiveGeodesic g δ) {s t : ℝ}
    (h : curvePlane γ s = curvePlane δ t) : SameUpToOrientation γ δ := by
  have h1 := hγ.one_le_length_ratio hg hδ.toIsClosedGeodesic h
  have h2 := hδ.one_le_length_ratio hg hγ.toIsClosedGeodesic h.symm
  have hl := (hγ.toIsClosedGeodesic.curveVarifold_mem hg).2.2
  have hm := (hδ.toIsClosedGeodesic.curveVarifold_mem hg).2.2
  have h3 : curveLength g δ / curveLength g γ = 1 :=
    le_antisymm ((div_le_one hl).2 ((one_le_div hm).1 h2)) h1
  have h4 := hγ.toIsClosedGeodesic.eq_of_tangent hg hδ.toIsClosedGeodesic h
  simp only [h3, one_mul] at h4
  rcases h4 with h4 | h4
  · refine ⟨s - t, Or.inl fun r => ?_⟩
    have h5 := h4 (r - t)
    rwa [show t + (r - t) = r by ring, show s + (r - t) = s - t + r by ring] at h5
  · refine ⟨s + t, Or.inr fun r => ?_⟩
    have h5 := h4 (r - t)
    rwa [show t + (r - t) = r by ring, show s - (r - t) = s + t - r by ring] at h5

/-- **Corollary 1.2 (c) for finitely many geodesics.** -/
theorem coeff_eq_zero_of_lengths (hn : 2 ≤ n) (hgM : g ∈ Met n M) (hg : HasIndependentMasses g)
    {N : ℕ} (γ : Fin N → ℝ → M) (hγ : ∀ a, IsPrimitiveGeodesic g (γ a))
    (hne : ∀ a b, a ≠ b → ¬ SameUpToOrientation (γ a) (γ b)) (c : Fin N → ℚ)
    (h0 : ∑ a, (c a : ℝ) * curveLength g (γ a) = 0) (a : Fin N) : c a = 0 := by
  have hmem := fun b => (hγ b).toIsClosedGeodesic.curveVarifold_mem hgM
  have hmass : ∀ b, (curveVarifold g (γ b)).real univ = curveLength g (γ b) := fun b =>
    (hmem b).2.1
  have hi : ∀ b, ∀ t ∈ Icc (0 : ℝ) 1, mfderiv 𝓘(ℝ) (𝓡 n) (γ b) t (1 : ℝ) ≠ 0 := fun b t _ =>
    (hγ b).toIsClosedGeodesic.velocity_ne_zero t
  -- the relation between the varifolds on the set of the tangent lines of the geodesic `γ a`
  have hB : MeasurableSet (curvePlane (γ a) '' Icc (0 : ℝ) 1) :=
    (isCompact_tangentLines (hγ a).smooth (hi a)).isClosed.measurableSet
  have h1 := hg N (fun b => curveVarifold g (γ b)) c
    (fun b => ⟨1, le_rfl, by omega, (hmem b).1⟩) (by simpa only [hmass] using h0) _ hB
  rw [Finset.sum_eq_single a] at h1
  · rw [(curveVarifold_real_tangentLines (hγ a).smooth (hi a) hB).1
      fun t ht => mem_image_of_mem _ ht] at h1
    exact_mod_cast (mul_eq_zero.1 h1).resolve_right (hmem a).2.2.ne'
  · intro b _ hba
    rw [(curveVarifold_real_tangentLines (hγ b).smooth (hi b) hB).2, mul_zero]
    rintro t - ⟨s, -, hst⟩
    exact hne a b hba.symm ((hγ a).sameUpToOrientation hgM (hγ b) hst)
  · exact fun ha => absurd (Finset.mem_univ a) ha

/-- **Corollary 1.2 (c).** Let `g` have the property (1). The lengths of primitive closed
geodesics, no two of which are the same up to the starting point and the orientation, are linearly
independent over `ℚ`. -/
theorem linearIndependent_lengths (hn : 2 ≤ n) (hgM : g ∈ Met n M) (hg : HasIndependentMasses g)
    {ι : Type*} (γ : ι → ℝ → M) (hγ : ∀ a, IsPrimitiveGeodesic g (γ a))
    (hne : ∀ a b, a ≠ b → ¬ SameUpToOrientation (γ a) (γ b)) :
    LinearIndependent ℚ fun a => curveLength g (γ a) := by
  rw [linearIndependent_iff']
  intro s c h0 a ha
  let e := s.equivFin.symm
  have h1 := coeff_eq_zero_of_lengths hn hgM hg (fun j => γ (e j)) (fun j => hγ _)
    (fun j k hjk => hne _ _ fun h => hjk (e.injective (Subtype.ext h))) (fun j => c (e j)) (by
      rw [← h0, ← Finset.sum_coe_sort s, ← e.sum_comp]
      exact Finset.sum_congr rfl fun j _ => (Rat.smul_def _ _).symm) (s.equivFin ⟨a, ha⟩)
  simpa [e] using h1

end DistinctAreas
