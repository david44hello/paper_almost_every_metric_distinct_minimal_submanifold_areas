/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Surface.ChartJet
public import DistinctAreas.Surface.Lagrangian
public import DistinctAreas.Surface.AreaLagrangian

/-!
# The first variation of functionals on the space of jets

Derivatives of a smooth function along lines, and the derivative of the functional with a smooth
Lagrangian at any element of the space of jets, in the direction of a smooth function.
-/

@[expose] public section

open scoped Manifold ContDiff Topology
open MeasureTheory Set Filter

namespace DistinctAreas

section Lines

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

private theorem hasDerivAt_ray (q v : E) (t : ℝ) : HasDerivAt (fun s : ℝ => q + s • v) v t := by
  simpa using ((hasDerivAt_id t).smul_const v).const_add q

/-- The derivative of a smooth function along a line. -/
theorem hasDerivAt_along_line {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (q v : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (q + s • v)) (fderiv ℝ f (q + t • v) v) t :=
  ((hf.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt t (hasDerivAt_ray q v t)

/-- The second derivative of a smooth function along a line. -/
theorem hasDerivAt_fderiv_along_line {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (q v : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => fderiv ℝ f (q + s • v) v)
      (fderiv ℝ (fderiv ℝ f) (q + t • v) v v) t := by
  have h1 : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  have h2 := ((h1.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt t (hasDerivAt_ray q v t)
  simpa using h2.clm_apply (hasDerivAt_const t v)

/-- Two smooth functions that agree along two lines up to a factor have the same first and second
derivatives along these lines up to the factor. -/
theorem fderiv_eq_of_line {f : E → ℝ} {f' : F → ℝ} (hf : ContDiff ℝ ∞ f) (hf' : ContDiff ℝ ∞ f')
    {q v : E} {q' v' : F} {c : ℝ} (h : ∀ t : ℝ, f (q + t • v) = c * f' (q' + t • v')) :
    fderiv ℝ f q v = c * fderiv ℝ f' q' v' ∧
      fderiv ℝ (fderiv ℝ f) q v v = c * fderiv ℝ (fderiv ℝ f') q' v' v' := by
  have h1 : ∀ t : ℝ, fderiv ℝ f (q + t • v) v = c * fderiv ℝ f' (q' + t • v') v' := fun t =>
    (hasDerivAt_along_line hf q v t).unique
      (((hasDerivAt_along_line hf' q' v' t).const_mul c).congr_of_eventuallyEq
        (Eventually.of_forall h))
  refine ⟨by simpa using h1 0, ?_⟩
  have h2 := (hasDerivAt_fderiv_along_line hf q v 0).unique
    (((hasDerivAt_fderiv_along_line hf' q' v' 0).const_mul c).congr_of_eventuallyEq
      (Eventually.of_forall h1))
  simpa using h2

end Lines

section Moved

variable {Z V : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup V]
  [NormedSpace ℝ V]

private theorem contDiff_movedLag {ℓ : Z × V → ℝ} (hℓ : ContDiff ℝ ∞ ℓ) {J : Z → V}
    (hJ : ContDiff ℝ ∞ J) : ContDiff ℝ ∞ fun p : ℝ × Z × V => ℓ (p.2.1, p.2.2 + p.1 • J p.2.1) :=
  hℓ.comp (contDiff_snd.fst.prodMk
    (contDiff_snd.snd.add (contDiff_fst.smul (hJ.comp contDiff_snd.fst))))

/-- The time derivative of a Lagrangian that is moved in the direction `J`. -/
private theorem fderiv_movedLag {ℓ : Z × V → ℝ} (hℓ : ContDiff ℝ ∞ ℓ) {J : Z → V}
    (hJ : ContDiff ℝ ∞ J) (z : Z) (ξ : V) :
    fderiv ℝ (fun p : ℝ × Z × V => ℓ (p.2.1, p.2.2 + p.1 • J p.2.1)) (0, z, ξ) (1, 0) =
      fderiv ℝ ℓ (z, ξ) (0, J z) := by
  have h1 := (fderiv_eq_of_line (contDiff_movedLag hℓ hJ) hℓ (q := (0, z, ξ)) (v := (1, 0))
    (q' := (z, ξ)) (v' := (0, J z)) (c := 1) fun t => by simp).1
  rw [h1, one_mul]

end Moved

namespace Ambient

variable {m N : ℕ} {S : ClosedManifold m} (B : Ambient S)

/-- The functional with a smooth Lagrangian is smooth. -/
theorem contDiff_lagEnergy_const (μ : Measure B.Pt) [IsFiniteMeasure μ]
    {ℓ : Eu B.N × Jet1 B.N (Eu N) → ℝ} (hℓ : ContDiff ℝ ∞ ℓ) :
    ContDiff ℝ ∞ (B.lagEnergy μ ℓ) :=
  (B.contDiff_lagEnergy μ (ℓ := fun p => ℓ p.2) (hℓ.comp contDiff_snd)).comp
    (contDiff_prodMk_right (𝕜 := ℝ) (n := ∞) (0 : ℝ))

theorem jet1At_add_smul (u v : B.JetSpace (Eu N)) (s : ℝ) (x : B.Pt) :
    B.jet1At (u + s • v) x = B.jet1At u x + s • B.jet1At v x := by
  unfold jet1At jetAt
  rw [map_add, map_smul, map_add, map_smul]
  rfl

/-- **The first variation**: the derivative of the functional at any element of the space of jets,
in the direction of a smooth function. -/
theorem fderiv_lagEnergy_apply (μ : Measure B.Pt) [IsFiniteMeasure μ]
    {ℓ : Eu B.N × Jet1 B.N (Eu N) → ℝ} (hℓ : ContDiff ℝ ∞ ℓ) (u : B.JetSpace (Eu N))
    (ψ : Smth S (Eu N)) :
    fderiv ℝ (B.lagEnergy μ ℓ) u (B.toJet (Eu N) ψ) =
      ∫ x : B.Pt, fderiv ℝ ℓ (B.e.1 x, B.jet1At u x) (0, B.jet1 ψ x) ∂μ := by
  let J : Eu B.N → Jet1 B.N (Eu N) := B.ext (B.jet1 ψ)
  have hJ : ContDiff ℝ ∞ J :=
    B.contDiff_ext (ψ.contMDiff.prodMk_space (B.contMDiff_D ψ.contMDiff))
  have h1 := B.hasDerivAt_lagEnergy μ (contDiff_movedLag hℓ hJ) 0 u
  have hline : ∀ s : ℝ, B.lagEnergy μ (fun z => ℓ (z.1, z.2 + s • J z.1)) u =
      B.lagEnergy μ ℓ (u + s • B.toJet (Eu N) ψ) := by
    intro s
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    beta_reduce
    rw [B.jet1At_add_smul, B.jet1At_toJet ψ x]
    have h2 : J (B.e.1 x) = B.jet1 ψ x := B.ext_apply _ x
    rw [h2]
  have h2 := hasDerivAt_along_line (B.contDiff_lagEnergy_const μ hℓ) u (B.toJet (Eu N) ψ) 0
  rw [zero_smul, add_zero] at h2
  have h3 := h2.unique (h1.congr_of_eventuallyEq (Eventually.of_forall fun s => (hline s).symm))
  rw [h3]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have h4 : J (B.e.1 x) = B.jet1 ψ x := B.ext_apply _ x
  exact (fderiv_movedLag hℓ hJ (B.e.1 x) (B.jet1At u x)).trans (by rw [h4])

end Ambient

end DistinctAreas
