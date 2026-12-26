/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Equidistribution.Exceptional
public import DistinctAreas.Equidistribution.Derivatives

/-!
# The defect sets are null on lines

On a line in the direction `k` the rescaled widths are uniformly Lipschitz and converge to a power
of the volume, by the Weyl law. So for almost every time their derivatives are not eventually larger
than the derivative of the limit by a fixed amount. These derivatives are the derivatives of the
masses of all realizing varifolds.
-/

@[expose] public section

open scoped Manifold ContDiff Topology ENNReal
open MeasureTheory Set Filter

namespace DistinctAreas

variable {n : ℕ} {M : ClosedManifold n}

/-- The limit in the Weyl law is differentiable along a path of metrics. Its derivative is the
product of the limit and of half of the mean trace of the velocity. -/
theorem hasDerivAt_weylLimit {γ γ' : ℝ → SymTensor n M} (hγ : HasPathDeriv γ γ') (a : ℝ) {t : ℝ}
    (ht : γ t ∈ Met n M) :
    HasDerivAt (fun t => a * totalVolume (γ t) ^ ((n - 1 : ℝ) / n))
      (a * totalVolume (γ t) ^ ((n - 1 : ℝ) / n) * meanTrace (γ t) (γ' t) / 2) t := by
  have hv := totalVolume_pos ht
  have h1 := ((hasDerivAt_totalVolume hγ ht).rpow_const (p := (n - 1 : ℝ) / n)
    (Or.inl hv.ne')).const_mul a
  convert h1 using 1
  rw [Real.rpow_sub_one hv.ne', meanTrace]
  ring

/-- The total volume and the mean trace of the velocity are continuous along a path of metrics. -/
theorem continuousOn_meanTrace {γ γ' : ℝ → SymTensor n M} (hγ : HasPathDeriv γ γ') {s : Set ℝ}
    (hs : ∀ t ∈ s, γ t ∈ Met n M) : ContinuousOn (fun t => totalVolume (γ t)) s ∧
      ContinuousOn (fun t => meanTrace (γ t) (γ' t)) s := by
  have h : ∀ (x : ℕ → s) (b : s), Tendsto x atTop (𝓝 b) → _ := fun x b hx =>
    tendsto_integral_trace (fun j => hs _ (x j).2) (hs _ b.2)
      (((hγ.continuous.comp continuous_subtype_val).tendsto b).comp hx)
      (((hγ.continuous_deriv.comp continuous_subtype_val).tendsto b).comp hx)
  refine ⟨continuousOn_iff_continuous_domRestrict.2 (SeqContinuous.continuous fun x b hx =>
    (h x b hx).1), continuousOn_iff_continuous_domRestrict.2
      (SeqContinuous.continuous fun x b hx => ?_)⟩
  have h1 := h x b hx
  exact ((tendsto_const_nhds.div h1.1 (totalVolume_pos (hs _ b.2)).ne').mul h1.2).const_mul _

/-- Numbers `u q → F > 0` and `d q` with `(m + c) u q ≤ 2 d q` for large `q` cannot have
`d q < F m / 2 + ε` for infinitely many `q` and every `ε > 0`. -/
private theorem false_of_bounds {u d : ℕ → ℝ} {P : ℕ → Prop} {F m c : ℝ} (hF : 0 < F) (hc : 0 < c)
    (hu : Tendsto u atTop (𝓝 F)) {j : ℕ} (h1 : ∀ q, j ≤ q → P q → (m + c) * u q ≤ 2 * d q)
    (h2 : ∀ ε > 0, ∀ i : ℕ, ∃ q, i ≤ q ∧ P q ∧ d q < F * m / 2 + ε) : False := by
  have hcF := mul_pos hc hF
  have h3 : ∀ᶠ q in atTop, (m + c) * F - c * F / 2 < (m + c) * u q :=
    (hu.const_mul (m + c)).eventually (lt_mem_nhds (by linarith))
  obtain ⟨i, hi⟩ := eventually_atTop.1 h3
  obtain ⟨q, hq, hP, hd⟩ := h2 (c * F / 8) (by positivity) (max i j)
  have h4 := hi q ((le_max_left _ _).trans hq)
  have h5 := h1 q ((le_max_right _ _).trans hq) hP
  linarith

/-- **The defect sets have measure zero on every line in the direction `k`.** The hypothesis `hW` is
the Weyl law for the manifold `M`. -/
theorem volume_defectSet_line (hn : 2 ≤ n) (hmod : HasModels M (n - 1))
    {B : ℕ → SymTensor n M → Set (Measure (Plane n M))} (hB : ∀ p, 1 ≤ p → RealizesWidth p (B p))
    {a : ℝ} (ha : 0 < a) (hW : ∀ g ∈ Met n M,
      Tendsto (fun p : ℕ => (width g p).toReal * (p : ℝ) ^ (-(1 / n : ℝ))) atTop
        (𝓝 (a * totalVolume g ^ ((n - 1 : ℝ) / n))))
    (k : SymTensor n M) (I j : ℕ) (g : SymTensor n M) :
    volume {t : ℝ | g + t • k ∈ defectSet B k I j} = 0 := by
  let γ : ℝ → SymTensor n M := fun t => g + t • k
  have hγ : HasPathDeriv γ fun _ => k := hasPathDeriv_line g k
  change volume {t : ℝ | γ t ∈ defectSet B k I j} = 0
  refine measure_null_of_locally_null _ fun t₀ ht₀ => ?_
  have h₀ : γ t₀ ∈ Met n M := ht₀.1
  obtain ⟨ε, hε, L, hL0, hmet, hLip⟩ := exists_lipschitz_width hγ h₀
  let J : Set ℝ := Ioo (t₀ - ε) (t₀ + ε)
  have hJ₀ : t₀ ∈ J := ⟨by linarith, by linarith⟩
  have habs : ∀ t ∈ J, |t - t₀| < ε := fun t ht => abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hJM : ∀ t ∈ J, γ t ∈ Met n M := fun t ht => hmet t (habs t ht)
  -- the rescaled widths `h q` and their limit `f`
  let w : ℕ → ℝ → ℝ := fun q t => (width (γ t) (q + 1)).toReal
  let r : ℕ → ℝ := fun q => ((q + 1 : ℕ) : ℝ) ^ (-(1 / n : ℝ))
  let h : ℕ → ℝ → ℝ := fun q t => w q t * r q
  let f : ℝ → ℝ := fun t => a * totalVolume (γ t) ^ ((n - 1 : ℝ) / n)
  have hr : ∀ q, 0 < r q := fun q => Real.rpow_pos_of_pos (by positivity) _
  have hBq : ∀ q, RealizesWidth (q + 1) (B (q + 1)) := fun q => hB (q + 1) (by omega)
  have hlim : ∀ t ∈ J, Tendsto (fun q => h q t) atTop (𝓝 (f t)) := fun t ht =>
    (hW (γ t) (hJM t ht)).comp (tendsto_add_atTop_nat 1)
  obtain ⟨C, hC⟩ := (hlim t₀ hJ₀).bddAbove_range
  have hC' : ∀ q, h q t₀ ≤ C := fun q => hC ⟨q, rfl⟩
  have hC0 : 0 ≤ C := (mul_nonneg ENNReal.toReal_nonneg (hr 0).le).trans (hC' 0)
  have hLipK : ∀ q, LipschitzOnWith (L * C).toNNReal (h q) J := by
    refine fun q => LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (mul_nonneg hL0 hC0)]
    have h5 : |w q x - w q y| ≤ L * w q t₀ * |x - y| :=
      (hLip (q + 1) ((hBq q).width_pos hn h₀).2).2 y x (habs y hy) (habs x hx)
    calc |h q x - h q y| = |w q x - w q y| * r q := by
          change |w q x * r q - w q y * r q| = _
          rw [← sub_mul, abs_mul, abs_of_pos (hr q)]
      _ ≤ L * w q t₀ * |x - y| * r q := mul_le_mul_of_nonneg_right h5 (hr q).le
      _ = L * h q t₀ * |x - y| := by ring
      _ ≤ L * C * |x - y| := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hC' q) hL0) (abs_nonneg _)
  have hf' : ContinuousOn (fun t => f t * meanTrace (γ t) k / 2) J := by
    obtain ⟨h1, h2⟩ := continuousOn_meanTrace hγ hJM
    refine ((continuousOn_const.mul (h1.rpow_const fun t ht => ?_)).mul h2).div_const 2
    exact Or.inl (totalVolume_pos (hJM t ht)).ne'
  have hderiv := ae_exists_deriv_lt hLipK hlim
    (fun t ht => hasDerivAt_weylLimit hγ a (hJM t ht)) hf'
  have hmass := ae_all_iff.2 fun q => ae_massDerivative_eq hmod hγ (w q)
  have hae : ∀ᵐ t : ℝ, t ∈ J → γ t ∉ defectSet B k I j := by
    filter_upwards [hderiv, hmass] with t h1 h2 ht hdef
    have htM := hJM t ht
    have hF : 0 < f t := mul_pos ha (Real.rpow_pos_of_pos (totalVolume_pos htM) _)
    refine false_of_bounds (u := fun q => h q t) (d := fun q => deriv (h q) t)
      (P := fun q => DifferentiableAt ℝ (h q) t) (m := meanTrace (γ t) k)
      (c := 1 / ((I : ℝ) + 1)) (j := j) hF (by positivity) (hlim t ht) (fun q hq hdiff => ?_)
      fun ε' hε' i => h1 ht ε' hε' i
    obtain ⟨V, hV, hdefect⟩ := hdef.2 (q + 1) (by omega) (by omega)
    have hVm : V.real univ = w q t := by rw [measureReal_def, hV.2]
    have hdw : DifferentiableAt ℝ (w q) t := by
      refine (hdiff.mul_const (r q)⁻¹).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
      exact (mul_inv_cancel_right₀ (hr q).ne' (w q s)).symm
    have h7 : massDerivative (γ t) k V = deriv (w q) t :=
      h2 q htM hdw V (((hBq q).realizers_nonempty hn htM).2 V hV) hVm
    have h8 : deriv (h q) t = deriv (w q) t * r q := deriv_mul_const_field _
    have hw₀ : 0 < w q t :=
      ENNReal.toReal_pos ((hBq q).width_pos hn htM).1.ne' ((hBq q).width_pos hn htM).2
    rw [traceDefect, hVm, h7, le_sub_iff_add_le, le_div_iff₀ hw₀] at hdefect
    have h9 := mul_le_mul_of_nonneg_right hdefect (hr q).le
    change (meanTrace (γ t) k + 1 / ((I : ℝ) + 1)) * (w q t * r q) ≤ 2 * deriv (h q) t
    rw [h8]
    linarith
  refine ⟨{t : ℝ | γ t ∈ defectSet B k I j} ∩ J, inter_mem self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hJ₀)), measure_mono_null ?_ (ae_iff.1 hae)⟩
  rintro t ⟨ht, htJ⟩ h10
  exact h10 htJ ht

end DistinctAreas
