/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Network.Functional

/-!
# Curves from velocities

The edges of a net are curves on the unit interval. Integration of the velocities gives a compact
operator from square integrable velocities to continuous functions.
-/

@[expose] public section

open scoped Topology BoundedContinuousFunction
open MeasureTheory Set
open scoped BigOperators

namespace DistinctAreas

/-- The disjoint union of `r` copies of the unit interval, the domain of the edges of a net. -/
abbrev Edges (r : ℕ) := Fin r × unitInterval

/-- The length measure on the edges. -/
noncomputable def edgeMeasure (r : ℕ) : Measure (Edges r) :=
  (Measure.count : Measure (Fin r)).prod volume

instance (r : ℕ) : IsFiniteMeasure (edgeMeasure r) := by
  unfold edgeMeasure; infer_instance

/-- A square integrable velocity is square integrable on every edge. -/
theorem integrable_fn_slice (r : ℕ) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (v : Velocity (edgeMeasure r) V) (e : Fin r) :
    MemLp (fun σ => v.fn (e, σ)) 2 (volume : Measure unitInterval) := by
  have hv : MemLp v.fn 2
      ((Measure.count : Measure (Fin r)).prod (volume : Measure unitInterval)) :=
    Lp.memLp (id v : Lp V 2 (edgeMeasure r))
  have hslice_meas :
      AEStronglyMeasurable (fun σ : unitInterval => v.fn (e, σ))
        (volume : Measure unitInterval) :=
    (Measure.ae_count_iff.mp hv.aestronglyMeasurable.prodMk_left) e
  have hsq : Integrable (fun z : Edges r => ‖v.fn z‖ ^ 2)
      ((Measure.count : Measure (Fin r)).prod (volume : Measure unitInterval)) :=
    (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv
  have hslice_sq :
      Integrable (fun σ : unitInterval => ‖v.fn (e, σ)‖ ^ 2)
        (volume : Measure unitInterval) :=
    (Measure.ae_count_iff.mp hsq.prod_right_ae) e
  exact (memLp_two_iff_integrable_sq_norm hslice_meas).mpr hslice_sq

/-- A square integrable velocity is integrable on every edge. -/
private theorem fn_slice_integrable (r : ℕ) (V : Type) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (v : Velocity (edgeMeasure r) V) (e : Fin r) :
    Integrable (fun σ : unitInterval => v.fn (e, σ)) volume := by
  exact (integrable_fn_slice r V v e).integrable (by norm_num)

/-- A property of almost all points of the edges holds on every edge for almost all times. -/
private theorem ae_on_edge {r : ℕ} {p : Edges r → Prop}
    (h : ∀ᵐ z ∂edgeMeasure r, p z) (e : Fin r) :
    ∀ᵐ σ : unitInterval, p (e, σ) := by
  have h' : ∀ᵐ e' ∂(Measure.count : Measure (Fin r)),
      ∀ᵐ σ : unitInterval, p (e', σ) := by
    exact Measure.ae_ae_of_ae_prod h
  exact (Measure.ae_count_iff.mp h') e

/-- The square of the norm of a velocity is integrable. -/
private theorem fn_sq_norm_integrable (r : ℕ) (V : Type)
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (v : Velocity (edgeMeasure r) V) :
    Integrable (fun z : Edges r => ‖v.fn z‖ ^ 2) (edgeMeasure r) := by
  have hv : MemLp v.fn 2 (edgeMeasure r) :=
    Lp.memLp (id v : Lp V 2 (edgeMeasure r))
  exact (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv

/-- The square of the norm of a velocity is integrable on every edge. -/
private theorem fn_slice_sq_norm_integrable (r : ℕ) (V : Type)
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (v : Velocity (edgeMeasure r) V) (e : Fin r) :
    Integrable (fun σ : unitInterval => ‖v.fn (e, σ)‖ ^ 2) volume := by
  have hv := integrable_fn_slice r V v e
  exact (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv

/-- The integral of `|v|²` is the square of the norm of `v`. -/
private theorem integral_sq_norm_eq_norm_sq (r : ℕ) (V : Type)
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (v : Velocity (edgeMeasure r) V) :
    (∫ z : Edges r, ‖v.fn z‖ ^ 2 ∂edgeMeasure r) = ‖v‖ ^ 2 := by
  calc
    (∫ z : Edges r, ‖v.fn z‖ ^ 2 ∂edgeMeasure r) =
        ‖(id v : Lp V 2 (edgeMeasure r))‖ ^ 2 := by
      simpa only [Velocity.fn, real_inner_self_eq_norm_sq] using
        (L2.inner_def (𝕜 := ℝ) (id v : Lp V 2 (edgeMeasure r))
          (id v : Lp V 2 (edgeMeasure r))).symm
    _ = ‖v‖ ^ 2 := by rfl

/-- The integral of `|v|²` is the sum of the integrals over the edges. -/
private theorem integral_sq_norm_eq_sum (r : ℕ) (V : Type)
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (v : Velocity (edgeMeasure r) V) :
    (∫ z : Edges r, ‖v.fn z‖ ^ 2 ∂edgeMeasure r) =
      ∑ e : Fin r, ∫ σ : unitInterval, ‖v.fn (e, σ)‖ ^ 2 := by
  calc
    (∫ z : Edges r, ‖v.fn z‖ ^ 2 ∂edgeMeasure r) =
        ∫ e : Fin r, (∫ σ : unitInterval, ‖v.fn (e, σ)‖ ^ 2)
          ∂(Measure.count : Measure (Fin r)) := by
      exact integral_prod _ (fn_sq_norm_integrable r V v)
    _ = _ := integral_count _

/-- The integral of `|v|²` over one edge is at most the integral over all edges. -/
private theorem integral_sq_norm_slice_le (r : ℕ) (V : Type)
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (v : Velocity (edgeMeasure r) V) (e : Fin r) :
    (∫ σ : unitInterval, ‖v.fn (e, σ)‖ ^ 2) ≤
      ∫ z : Edges r, ‖v.fn z‖ ^ 2 ∂edgeMeasure r := by
  classical
  rw [integral_sq_norm_eq_sum r V v]
  simpa only using
    (Finset.single_le_sum
      (s := Finset.univ)
      (f := fun e' : Fin r => ∫ σ : unitInterval, ‖v.fn (e', σ)‖ ^ 2)
      (a := e)
      (fun e' _ => integral_nonneg fun σ => sq_nonneg ‖v.fn (e', σ)‖)
      (Finset.mem_univ e))

/-- The integral of `|v|²` over a measurable part of one edge is at most the integral over all
edges. -/
private theorem integral_sq_norm_slice_restrict_le (r : ℕ) (V : Type)
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (v : Velocity (edgeMeasure r) V) (e : Fin r)
    (s : Set unitInterval) (hs : MeasurableSet s) :
    (∫ σ in s, ‖v.fn (e, σ)‖ ^ 2) ≤
      ∫ z : Edges r, ‖v.fn z‖ ^ 2 ∂edgeMeasure r := by
  have hi := fn_slice_sq_norm_integrable r V v e
  calc
    (∫ σ in s, ‖v.fn (e, σ)‖ ^ 2) =
        ∫ σ : unitInterval, s.indicator (fun σ => ‖v.fn (e, σ)‖ ^ 2) σ :=
      (integral_indicator hs).symm
    _ ≤ ∫ σ : unitInterval, ‖v.fn (e, σ)‖ ^ 2 := by
      apply integral_mono (hi.indicator hs) hi
      intro σ
      by_cases hσ : σ ∈ s
      · simp only [indicator_of_mem hσ, le_refl]
      · simp only [Set.indicator_of_notMem hσ]
        exact sq_nonneg _
    _ ≤ _ := integral_sq_norm_slice_le r V v e

/-- The integral of `|v|²` over a measurable part of one edge is at most `‖v‖²`. -/
private theorem integral_sq_norm_slice_restrict_le_norm_sq (r : ℕ) (V : Type)
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (v : Velocity (edgeMeasure r) V) (e : Fin r)
    (s : Set unitInterval) (hs : MeasurableSet s) :
    (∫ σ in s, ‖v.fn (e, σ)‖ ^ 2) ≤ ‖v‖ ^ 2 := by
  calc
    (∫ σ in s, ‖v.fn (e, σ)‖ ^ 2) ≤
        ∫ z : Edges r, ‖v.fn z‖ ^ 2 ∂edgeMeasure r :=
      integral_sq_norm_slice_restrict_le r V v e s hs
    _ = ‖v‖ ^ 2 := integral_sq_norm_eq_norm_sq r V v

/-- The square root of the integral of `|v|²` over a measurable part of one edge is at most
`‖v‖`. -/
private theorem sqrt_integral_sq_norm_slice_restrict_le (r : ℕ) (V : Type)
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (v : Velocity (edgeMeasure r) V) (e : Fin r)
    (s : Set unitInterval) (hs : MeasurableSet s) :
    Real.sqrt (∫ σ in s, ‖v.fn (e, σ)‖ ^ 2) ≤ ‖v‖ := by
  calc
    Real.sqrt (∫ σ in s, ‖v.fn (e, σ)‖ ^ 2) ≤ Real.sqrt (‖v‖ ^ 2) :=
      Real.sqrt_le_sqrt (integral_sq_norm_slice_restrict_le_norm_sq r V v e s hs)
    _ = ‖v‖ := Real.sqrt_sq (norm_nonneg v)

/-- The inequality of Cauchy and Schwarz for a function and the constant `1`. -/
private theorem integral_sq_le_measure_mul_integral_sq
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : Integrable f μ)
    (hf_sq : Integrable (fun x => f x ^ 2) μ) :
    (∫ x, f x ∂μ) ^ 2 ≤ μ.real univ * (∫ x, f x ^ 2 ∂μ) := by
  let m : ℝ := ∫ x, f x ∂μ
  let q : ℝ := ∫ x, f x ^ 2 ∂μ
  let d : ℝ := μ.real univ
  change m ^ 2 ≤ d * q
  have hd : 0 ≤ d := ENNReal.toReal_nonneg
  have hq : 0 ≤ q := integral_nonneg fun x => sq_nonneg (f x)
  have hpoly (t : ℝ) : 0 ≤ q - (2 * t) * m + t ^ 2 * d := by
    have hc : (∫ _x : α, t ^ 2 ∂μ) = t ^ 2 * d := by
      simp only [integral_const, smul_eq_mul]
      change d * t ^ 2 = t ^ 2 * d
      ring
    have hpoint :
        ∀ x : α, (0 : ℝ) ≤ (f x ^ 2 - (2 * t) * f x) + t ^ 2 := by
      intro x
      nlinarith only [sq_nonneg (f x - t)]
    have hnonneg :
        (0 : ℝ) ≤ ∫ x, (f x ^ 2 - (2 * t) * f x) + t ^ 2 ∂μ :=
      integral_nonneg hpoint
    have hadd :
        (∫ x, (f x ^ 2 - (2 * t) * f x) + t ^ 2 ∂μ) =
          (∫ x, f x ^ 2 - (2 * t) * f x ∂μ) +
            (∫ _x : α, t ^ 2 ∂μ) :=
      integral_add (hf_sq.sub (hf.const_mul (2 * t))) (integrable_const (t ^ 2))
    have hsub :
        (∫ x, f x ^ 2 - (2 * t) * f x ∂μ) =
          (∫ x, f x ^ 2 ∂μ) - (∫ x, (2 * t) * f x ∂μ) :=
      integral_sub hf_sq (hf.const_mul (2 * t))
    rw [hadd, hsub, integral_const_mul, hc] at hnonneg
    change 0 ≤ q - (2 * t) * m + t ^ 2 * d at hnonneg
    exact hnonneg
  by_cases hd0 : d = 0
  · have hm : m = 0 := by
      by_contra hm
      have ht := hpoly ((q + 1) / m)
      have heq : ((q + 1) / m) * m = q + 1 := by
        field_simp [hm]
      rw [hd0, mul_zero, add_zero] at ht
      nlinarith only [ht, heq, hq]
    simp [hm, hd0]
  · have ht := mul_nonneg hd (hpoly (m / d))
    have hid :
        d * (q - (2 * (m / d)) * m + (m / d) ^ 2 * d) =
          d * q - m ^ 2 := by
      field_simp [hd0]
      ring
    rw [hid] at ht
    linarith

/-- The integral of `|v|` from `a` to `b` on one edge is at most `√(b - a) ‖v‖`. -/
private theorem integral_norm_slice_Ioc_le_norm (r : ℕ) (V : Type)
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (v : Velocity (edgeMeasure r) V) (e : Fin r)
    {a b : unitInterval} (hab : a ≤ b) :
    (∫ σ in Ioc a b, ‖v.fn (e, σ)‖) ≤
      Real.sqrt ((b : ℝ) - (a : ℝ)) * ‖v‖ := by
  have hab' : (a : ℝ) ≤ (b : ℝ) := hab
  have hi := (fn_slice_integrable r V v e).norm
  have hsq := fn_slice_sq_norm_integrable r V v e
  have hcs := integral_sq_le_measure_mul_integral_sq
    ((volume : Measure unitInterval).restrict (Ioc a b))
    hi.integrableOn hsq.integrableOn
  have hd :
      ((volume : Measure unitInterval).restrict (Ioc a b)).real univ =
        (b : ℝ) - (a : ℝ) := by
    simp [Measure.real, sub_nonneg.mpr hab']
  rw [hd] at hcs
  have hbound :
      (∫ σ in Ioc a b, ‖v.fn (e, σ)‖) ^ 2 ≤
        ((b : ℝ) - (a : ℝ)) * ‖v‖ ^ 2 :=
    hcs.trans (mul_le_mul_of_nonneg_left
      (integral_sq_norm_slice_restrict_le_norm_sq r V v e (Ioc a b)
        measurableSet_Ioc)
      (sub_nonneg.mpr hab'))
  calc
    (∫ σ in Ioc a b, ‖v.fn (e, σ)‖) ≤
        |∫ σ in Ioc a b, ‖v.fn (e, σ)‖| :=
      le_abs_self _
    _ = Real.sqrt ((∫ σ in Ioc a b, ‖v.fn (e, σ)‖) ^ 2) :=
      (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (((b : ℝ) - (a : ℝ)) * ‖v‖ ^ 2) :=
      Real.sqrt_le_sqrt hbound
    _ = Real.sqrt ((b : ℝ) - (a : ℝ)) * ‖v‖ := by
      rw [Real.sqrt_mul (sub_nonneg.mpr hab'), Real.sqrt_sq (norm_nonneg v)]

/-- The primitive `(e, τ) ↦ ∫_0^τ v (e, σ) dσ` of a velocity. -/
private noncomputable def primitiveFn (r : ℕ) (V : Type) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (v : Velocity (edgeMeasure r) V) (z : Edges r) : V :=
  ∫ σ in Iic z.2, v.fn (z.1, σ)

/-- The difference of two values of the primitive is the integral between the two times. -/
private theorem primitiveFn_sub_of_le (r : ℕ) (V : Type)
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (v : Velocity (edgeMeasure r) V) (e : Fin r)
    {a b : unitInterval} (hab : a ≤ b) :
    primitiveFn r V v (e, b) - primitiveFn r V v (e, a) =
      ∫ σ in Ioc a b, v.fn (e, σ) := by
  have hdisj : Disjoint (Iic a) (Ioc a b) := by
    apply Set.disjoint_left.mpr
    intro σ hσ hσ'
    exact (not_lt_of_ge hσ) hσ'.1
  have hunion : Iic a ∪ Ioc a b = Iic b := by
    ext σ
    simp only [mem_union, mem_Iic, mem_Ioc]
    constructor
    · rintro (hσa | ⟨_, hσb⟩)
      · exact le_trans hσa hab
      · exact hσb
    · intro hσb
      by_cases hσa : σ ≤ a
      · exact Or.inl hσa
      · exact Or.inr ⟨lt_of_not_ge hσa, hσb⟩
  have hi := fn_slice_integrable r V v e
  have hsum :
      (∫ σ in Iic b, v.fn (e, σ)) =
        (∫ σ in Iic a, v.fn (e, σ)) +
          (∫ σ in Ioc a b, v.fn (e, σ)) := by
    rw [← hunion]
    exact setIntegral_union hdisj measurableSet_Ioc hi.integrableOn hi.integrableOn
  change (∫ σ in Iic b, v.fn (e, σ)) -
    (∫ σ in Iic a, v.fn (e, σ)) =
      ∫ σ in Ioc a b, v.fn (e, σ)
  rw [hsum]
  abel

/-- This difference is bounded by the integral of `|v|` between the two times. -/
private theorem norm_primitiveFn_sub_le_integral_norm (r : ℕ) (V : Type)
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (v : Velocity (edgeMeasure r) V) (e : Fin r)
    {a b : unitInterval} (hab : a ≤ b) :
    ‖primitiveFn r V v (e, b) - primitiveFn r V v (e, a)‖ ≤
      ∫ σ in Ioc a b, ‖v.fn (e, σ)‖ := by
  rw [primitiveFn_sub_of_le r V v e hab]
  exact norm_integral_le_integral_norm _

/-- The primitive satisfies a Hölder estimate with the exponent `1/2`, for ordered times. -/
private theorem norm_primitiveFn_sub_le_sqrt (r : ℕ) (V : Type)
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (v : Velocity (edgeMeasure r) V) (e : Fin r)
    {a b : unitInterval} (hab : a ≤ b) :
    ‖primitiveFn r V v (e, b) - primitiveFn r V v (e, a)‖ ≤
      Real.sqrt ((b : ℝ) - (a : ℝ)) * ‖v‖ :=
  (norm_primitiveFn_sub_le_integral_norm r V v e hab).trans
    (integral_norm_slice_Ioc_le_norm r V v e hab)

/-- The primitive satisfies a Hölder estimate with the exponent `1/2`. -/
private theorem norm_primitiveFn_sub_le_dist (r : ℕ) (V : Type)
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (v : Velocity (edgeMeasure r) V) (e : Fin r) (a b : unitInterval) :
    ‖primitiveFn r V v (e, a) - primitiveFn r V v (e, b)‖ ≤
      Real.sqrt (dist a b) * ‖v‖ := by
  rcases le_total a b with hab | hba
  · have hab' : (a : ℝ) ≤ (b : ℝ) := hab
    rw [norm_sub_rev]
    simpa only [Subtype.dist_eq, Real.dist_eq,
      abs_of_nonpos (sub_nonpos.mpr hab'), neg_sub] using
      (norm_primitiveFn_sub_le_sqrt r V v e hab)
  · have hba' : (b : ℝ) ≤ (a : ℝ) := hba
    simpa only [Subtype.dist_eq, Real.dist_eq,
      abs_of_nonneg (sub_nonneg.mpr hba')] using
      (norm_primitiveFn_sub_le_sqrt r V v e hba)

/-- The primitive is continuous. -/
private theorem continuous_primitiveFn (r : ℕ) (V : Type)
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (v : Velocity (edgeMeasure r) V) :
    Continuous (primitiveFn r V v) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he : ∀ᶠ y : Edges r in 𝓝 z, y.1 = z.1 := by
    have hopen' : IsOpen ({z.1} : Set (Fin r)) := isOpen_discrete _
    have hopen : IsOpen (Prod.fst ⁻¹' ({z.1} : Set (Fin r))) :=
      hopen'.preimage (continuous_fst : Continuous (Prod.fst : Edges r → Fin r))
    have hmem : Prod.fst ⁻¹' ({z.1} : Set (Fin r)) ∈ 𝓝 z :=
      hopen.mem_nhds (by simp)
    filter_upwards [hmem] with y hy
    exact Set.mem_singleton_iff.mp hy
  have hmod :
      Continuous (fun y : Edges r => Real.sqrt (dist y.2 z.2) * ‖v‖) :=
    (Real.continuous_sqrt.comp (continuous_snd.dist continuous_const)).mul continuous_const
  have hm : ∀ᶠ y : Edges r in 𝓝 z,
      Real.sqrt (dist y.2 z.2) * ‖v‖ < ε :=
    hmod.continuousAt.eventually (Iio_mem_nhds (by simpa using hε))
  filter_upwards [he, hm] with y hey hmy
  rcases y with ⟨e, a⟩
  change e = z.1 at hey
  subst e
  rw [dist_eq_norm]
  exact (norm_primitiveFn_sub_le_dist r V v z.1 a z.2).trans_lt hmy

/-- The primitive is bounded by the integral of `|v|` over the edge. -/
private theorem norm_primitiveFn_le_integral_norm (r : ℕ) (V : Type)
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (v : Velocity (edgeMeasure r) V) (z : Edges r) :
    ‖primitiveFn r V v z‖ ≤ ∫ σ, ‖v.fn (z.1, σ)‖ := by
  have hi := (fn_slice_integrable r V v z.1).norm
  calc
    ‖primitiveFn r V v z‖ ≤ ∫ σ in Iic z.2, ‖v.fn (z.1, σ)‖ :=
      norm_integral_le_integral_norm _
    _ = ∫ σ, (Iic z.2).indicator (fun σ => ‖v.fn (z.1, σ)‖) σ :=
      (integral_indicator measurableSet_Iic).symm
    _ ≤ ∫ σ, ‖v.fn (z.1, σ)‖ := by
      apply integral_mono (hi.indicator measurableSet_Iic) hi
      intro σ
      by_cases hσ : σ ∈ Iic z.2
      · simp only [indicator_of_mem hσ, le_refl]
      · simp only [Set.indicator_of_notMem hσ]
        exact norm_nonneg _

/-- The integral of `|v|` over one edge is at most `‖v‖`. -/
private theorem integral_norm_slice_le_norm (r : ℕ) (V : Type)
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (v : Velocity (edgeMeasure r) V) (e : Fin r) :
    (∫ σ : unitInterval, ‖v.fn (e, σ)‖) ≤ ‖v‖ := by
  let m : ℝ := ∫ σ : unitInterval, ‖v.fn (e, σ)‖
  have hi := (fn_slice_integrable r V v e).norm
  have hsq := fn_slice_sq_norm_integrable r V v e
  have hconst : (∫ _σ : unitInterval, m ^ 2) = m ^ 2 := by
    simp
  have hi_sub :
      Integrable
        (fun σ : unitInterval =>
          ‖v.fn (e, σ)‖ ^ 2 - (2 * m) * ‖v.fn (e, σ)‖)
        volume :=
    hsq.sub (hi.const_mul (2 * m))
  have hadd :
      (∫ σ : unitInterval,
        (‖v.fn (e, σ)‖ ^ 2 - (2 * m) * ‖v.fn (e, σ)‖) + m ^ 2) =
        (∫ σ : unitInterval,
          ‖v.fn (e, σ)‖ ^ 2 - (2 * m) * ‖v.fn (e, σ)‖) +
          (∫ _σ : unitInterval, m ^ 2) :=
    integral_add hi_sub (integrable_const (m ^ 2))
  have hsub :
      (∫ σ : unitInterval,
        ‖v.fn (e, σ)‖ ^ 2 - (2 * m) * ‖v.fn (e, σ)‖) =
        (∫ σ : unitInterval, ‖v.fn (e, σ)‖ ^ 2) -
          (∫ σ : unitInterval, (2 * m) * ‖v.fn (e, σ)‖) :=
    integral_sub hsq (hi.const_mul (2 * m))
  have hmul :
      (∫ σ : unitInterval, (2 * m) * ‖v.fn (e, σ)‖) =
        (2 * m) * m := by
    rw [integral_const_mul]
  have hpoint :
      ∀ σ : unitInterval,
        (0 : ℝ) ≤
          (‖v.fn (e, σ)‖ ^ 2 - (2 * m) * ‖v.fn (e, σ)‖) + m ^ 2 := by
    intro σ
    nlinarith only [sq_nonneg (‖v.fn (e, σ)‖ - m)]
  have hvariance :
      0 ≤ (∫ σ : unitInterval, ‖v.fn (e, σ)‖ ^ 2) - m ^ 2 := by
    have hnonneg :
        (0 : ℝ) ≤
          (∫ σ : unitInterval,
            (‖v.fn (e, σ)‖ ^ 2 - (2 * m) * ‖v.fn (e, σ)‖) + m ^ 2) :=
      integral_nonneg hpoint
    rw [hadd, hsub, hmul, hconst] at hnonneg
    nlinarith only [hnonneg]
  have hbound : m ^ 2 ≤ ‖v‖ ^ 2 := by
    calc
      m ^ 2 ≤ ∫ σ : unitInterval, ‖v.fn (e, σ)‖ ^ 2 := by
        linarith
      _ ≤ ∫ z : Edges r, ‖v.fn z‖ ^ 2 ∂edgeMeasure r :=
        integral_sq_norm_slice_le r V v e
      _ = ‖v‖ ^ 2 := integral_sq_norm_eq_norm_sq r V v
  change m ≤ ‖v‖
  calc
    m ≤ |m| := le_abs_self m
    _ = Real.sqrt (m ^ 2) := (Real.sqrt_sq_eq_abs m).symm
    _ ≤ Real.sqrt (‖v‖ ^ 2) := Real.sqrt_le_sqrt hbound
    _ = ‖v‖ := Real.sqrt_sq (norm_nonneg v)

/-- The primitive is bounded by `‖v‖`. -/
private theorem norm_primitiveFn_le (r : ℕ) (V : Type)
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (v : Velocity (edgeMeasure r) V) (z : Edges r) :
    ‖primitiveFn r V v z‖ ≤ ‖v‖ := by
  exact (norm_primitiveFn_le_integral_norm r V v z).trans
    (integral_norm_slice_le_norm r V v z.1)

/-- The primitive of a sum. -/
private theorem primitiveFn_add (r : ℕ) (V : Type) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (v w : Velocity (edgeMeasure r) V) :
    primitiveFn r V (v + w) = primitiveFn r V v + primitiveFn r V w := by
  have hadd :
      (fun z : Edges r => (v + w).fn z) =ᵐ[edgeMeasure r]
        (fun z => v.fn z + w.fn z) :=
    Lp.coeFn_add (id v : Lp V 2 (edgeMeasure r)) (id w : Lp V 2 (edgeMeasure r))
  funext z
  change (∫ σ in Iic z.2, (v + w).fn (z.1, σ)) =
    (∫ σ in Iic z.2, v.fn (z.1, σ)) +
      (∫ σ in Iic z.2, w.fn (z.1, σ))
  calc
    _ = ∫ σ in Iic z.2, (v.fn (z.1, σ) + w.fn (z.1, σ)) := by
      apply integral_congr_ae
      exact ae_restrict_of_ae (ae_on_edge hadd z.1)
    _ = _ :=
      integral_add (fn_slice_integrable r V v z.1).integrableOn
        (fn_slice_integrable r V w z.1).integrableOn

/-- The primitive of a multiple. -/
private theorem primitiveFn_smul (r : ℕ) (V : Type) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (c : ℝ) (v : Velocity (edgeMeasure r) V) :
    primitiveFn r V (c • v) = c • primitiveFn r V v := by
  have hsmul :
      (fun z : Edges r => (c • v).fn z) =ᵐ[edgeMeasure r]
        (fun z => c • v.fn z) :=
    Lp.coeFn_smul c (id v : Lp V 2 (edgeMeasure r))
  funext z
  change (∫ σ in Iic z.2, (c • v).fn (z.1, σ)) =
    c • (∫ σ in Iic z.2, v.fn (z.1, σ))
  calc
    _ = ∫ σ in Iic z.2, c • v.fn (z.1, σ) := by
      apply integral_congr_ae
      exact ae_restrict_of_ae (ae_on_edge hsmul z.1)
    _ = _ := integral_smul c _

/-- The primitive as a bounded linear operator into the bounded continuous functions. -/
private noncomputable def primitiveOperator (r : ℕ) (V : Type)
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (hc : ∀ v : Velocity (edgeMeasure r) V, Continuous (primitiveFn r V v))
    (hb : ∀ (v : Velocity (edgeMeasure r) V) (z : Edges r),
      ‖primitiveFn r V v z‖ ≤ ‖v‖) :
    Velocity (edgeMeasure r) V →L[ℝ] (Edges r →ᵇ V) :=
  LinearMap.mkContinuous
    { toFun := fun v =>
        BoundedContinuousFunction.ofNormedAddCommGroup
          (primitiveFn r V v) (hc v) ‖v‖ (hb v)
      map_add' := fun v w => by
        ext z
        change primitiveFn r V (v + w) z =
          primitiveFn r V v z + primitiveFn r V w z
        exact congrFun (primitiveFn_add r V v w) z
      map_smul' := fun c v => by
        ext z
        change primitiveFn r V (c • v) z = c • primitiveFn r V v z
        exact congrFun (primitiveFn_smul r V c v) z }
    1 fun v => by
      rw [one_mul]
      exact BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _
        (norm_nonneg _) (hb v)

/-- The primitives are continuous and bounded by `‖v‖`, and the operator is compact, by the Hölder
estimate and the theorem of Arzelà and Ascoli. -/
private theorem primitive_estimates_and_compactness (r : ℕ) (V : Type)
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    ∃ (hc : ∀ v : Velocity (edgeMeasure r) V, Continuous (primitiveFn r V v))
      (hb : ∀ (v : Velocity (edgeMeasure r) V) (z : Edges r),
        ‖primitiveFn r V v z‖ ≤ ‖v‖),
      IsCompactOperator (primitiveOperator r V hc hb) := by
  let hb : ∀ (v : Velocity (edgeMeasure r) V) (z : Edges r),
      ‖primitiveFn r V v z‖ ≤ ‖v‖ :=
    norm_primitiveFn_le r V
  suffices h :
      ∃ hc : ∀ v : Velocity (edgeMeasure r) V, Continuous (primitiveFn r V v),
        IsCompactOperator (primitiveOperator r V hc hb) by
    obtain ⟨hc, hcompact⟩ := h
    exact ⟨hc, hb, hcompact⟩
  refine ⟨continuous_primitiveFn r V, ?_⟩
  let P := primitiveOperator r V (continuous_primitiveFn r V) hb
  let A : Set (Edges r →ᵇ V) :=
    P '' Metric.closedBall (0 : Velocity (edgeMeasure r) V) 1
  have hA : ∀ f ∈ A, ∀ z : Edges r, f z ∈ Metric.closedBall (0 : V) 1 := by
    rintro f ⟨v, hv, rfl⟩ z
    have hvnorm : ‖v‖ ≤ 1 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hv
    have hn : ‖(P v) z‖ ≤ 1 := (hb v z).trans hvnorm
    simpa only [Metric.mem_closedBall, dist_zero_right] using hn
  have hEq :
      Equicontinuous (fun f : A => fun z : Edges r => (f : Edges r →ᵇ V) z) := by
    intro z
    apply Metric.equicontinuousAt_iff_right.mpr
    intro ε hε
    have he : ∀ᶠ y : Edges r in 𝓝 z, y.1 = z.1 := by
      have hopen' : IsOpen ({z.1} : Set (Fin r)) := isOpen_discrete _
      have hopen : IsOpen (Prod.fst ⁻¹' ({z.1} : Set (Fin r))) :=
        hopen'.preimage (continuous_fst : Continuous (Prod.fst : Edges r → Fin r))
      have hmem : Prod.fst ⁻¹' ({z.1} : Set (Fin r)) ∈ 𝓝 z :=
        hopen.mem_nhds (by simp)
      filter_upwards [hmem] with y hy
      exact Set.mem_singleton_iff.mp hy
    have hmod :
        Continuous (fun y : Edges r => Real.sqrt (dist z.2 y.2)) :=
      Real.continuous_sqrt.comp (continuous_const.dist continuous_snd)
    have hm : ∀ᶠ y : Edges r in 𝓝 z, Real.sqrt (dist z.2 y.2) < ε :=
      hmod.continuousAt.eventually (Iio_mem_nhds (by simpa using hε))
    filter_upwards [he, hm] with y hey hmy
    intro f
    obtain ⟨v, hv, hvf⟩ := f.property
    have hvnorm : ‖v‖ ≤ 1 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hv
    rcases y with ⟨e, a⟩
    change e = z.1 at hey
    subst e
    change dist ((f : Edges r →ᵇ V) z)
      ((f : Edges r →ᵇ V) (z.1, a)) < ε
    rw [← hvf, dist_eq_norm]
    change ‖primitiveFn r V v z - primitiveFn r V v (z.1, a)‖ < ε
    calc
      ‖primitiveFn r V v z - primitiveFn r V v (z.1, a)‖ ≤
          Real.sqrt (dist z.2 a) * ‖v‖ :=
        norm_primitiveFn_sub_le_dist r V v z.1 z.2 a
      _ ≤ Real.sqrt (dist z.2 a) * 1 :=
        mul_le_mul_of_nonneg_left hvnorm (Real.sqrt_nonneg _)
      _ < ε := by
        simpa only [mul_one] using hmy
  have hcompact : IsCompact (closure A) := by
    exact BoundedContinuousFunction.arzela_ascoli
      (Metric.closedBall (0 : V) 1) (isCompact_closedBall (0 : V) 1) A
      (fun f z hf => hA f hf z) hEq
  exact
    (isCompactOperator_iff_isCompact_closure_image_closedBall
      P.toLinearMap (r := 1) (by norm_num)).mpr hcompact

/-- **Integration of velocities.** There is a compact linear operator that sends a velocity `v` to
the continuous function `(e, τ) ↦ ∫_0^τ v (e, σ) dσ`. -/
theorem exists_primitive (r : ℕ) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] :
    ∃ P : Velocity (edgeMeasure r) V →L[ℝ] (Edges r →ᵇ V),
      (∀ v e τ, P v (e, τ) = ∫ σ in Iic τ, v.fn (e, σ)) ∧ IsCompactOperator P := by
  obtain ⟨hc, hb, hcompact⟩ := primitive_estimates_and_compactness r V
  refine ⟨primitiveOperator r V hc hb, ?_, hcompact⟩
  intro v e τ
  rfl

end DistinctAreas
