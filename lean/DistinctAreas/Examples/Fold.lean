/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Analysis.Reduction

/-!
# All hypotheses of the reduction theorem hold together

The function `A (t, (a, b)) = t a + a³ / 3 + b² / 2` with the gradient `H = (t + a², b)` satisfies
all hypotheses of `exists_finite_reduction` at the origin. The derivative of `H (0, ·)` at `0` has
the kernel `ℝ × 0`, so the degenerate case is included.
-/

@[expose] public section

open scoped ContDiff Topology
open ContinuousLinearMap

namespace DistinctAreas.Fold

/-- The function `A (t, (a, b)) = t a + a³ / 3 + b² / 2`. -/
noncomputable def A (p : ℝ × (ℝ × ℝ)) : ℝ := p.1 * p.2.1 + p.2.1 ^ 3 / 3 + p.2.2 ^ 2 / 2

/-- The gradient `H (t, (a, b)) = (t + a², b)` of `A` in the second variable. -/
noncomputable def H (p : ℝ × (ℝ × ℝ)) : ℝ × ℝ := (p.1 + p.2.1 ^ 2, p.2.2)

/-- The Euclidean pairing of `ℝ²`. -/
noncomputable def B : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ :=
  (mul ℝ ℝ).bilinearComp (fst ℝ ℝ ℝ) (fst ℝ ℝ ℝ) + (mul ℝ ℝ).bilinearComp (snd ℝ ℝ ℝ) (snd ℝ ℝ ℝ)

/-- The function `A` is smooth. -/
theorem contDiff_A : ContDiff ℝ ∞ A := by unfold A; fun_prop

/-- The gradient `H` is smooth. -/
theorem contDiff_H : ContDiff ℝ ∞ H := by unfold H; fun_prop

/-- The derivative of `A`. -/
theorem hasFDerivAt_A (p : ℝ × (ℝ × ℝ)) : HasFDerivAt A
    (p.1 • (fst ℝ ℝ ℝ ∘L snd ℝ ℝ (ℝ × ℝ)) + p.2.1 • fst ℝ ℝ (ℝ × ℝ) +
      p.2.1 ^ 2 • (fst ℝ ℝ ℝ ∘L snd ℝ ℝ (ℝ × ℝ)) + p.2.2 • (snd ℝ ℝ ℝ ∘L snd ℝ ℝ (ℝ × ℝ))) p := by
  have ht : HasFDerivAt (fun p : ℝ × (ℝ × ℝ) => p.1) (fst ℝ ℝ (ℝ × ℝ)) p := hasFDerivAt_fst
  have ha : HasFDerivAt (fun p : ℝ × (ℝ × ℝ) => p.2.1) (fst ℝ ℝ ℝ ∘L snd ℝ ℝ (ℝ × ℝ)) p :=
    (fst ℝ ℝ ℝ ∘L snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt
  have hb : HasFDerivAt (fun p : ℝ × (ℝ × ℝ) => p.2.2) (snd ℝ ℝ ℝ ∘L snd ℝ ℝ (ℝ × ℝ)) p :=
    (snd ℝ ℝ ℝ ∘L snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt
  have h := ((ht.mul ha).add ((ha.pow 3).mul_const (1 / 3))).add ((hb.pow 2).mul_const (1 / 2))
  convert h using 1
  · ext q; simp [A]; ring
  · ext <;> simp

/-- The function `H` is the gradient of `A` in the second variable. -/
theorem gradient (p : ℝ × (ℝ × ℝ)) (v : ℝ × ℝ) : fderiv ℝ A p (0, v) = B (H p) v := by
  rw [(hasFDerivAt_A p).fderiv]
  simp [B, H]

/-- The derivative of `H (0, ·)` at the origin is a Fredholm operator. -/
theorem isFredholm : (fderiv ℝ H (0, (0, 0)) ∘L .inr ℝ ℝ (ℝ × ℝ)).IsFredholm := by
  set J := fderiv ℝ H (0, (0, 0)) ∘L .inr ℝ ℝ (ℝ × ℝ)
  have hm : Set.MapsTo J (⊥ : Submodule ℝ (ℝ × ℝ)) (⊥ : Submodule ℝ (ℝ × ℝ)) := by
    intro x hx
    have : x = 0 := hx
    simp [this]
  refine IsFredholm.of_isInvertible_restrict (E₁ := ⊥) (F₁ := ⊥) isClosed_singleton
    isClosed_singleton hm ⟨ContinuousLinearEquiv.refl ℝ _, ?_⟩
  ext x

/-- The kernel of the linearized gradient is not zero. -/
theorem kernel : (fderiv ℝ H (0, (0, 0)) ∘L .inr ℝ ℝ (ℝ × ℝ)) (1, 0) = 0 := by
  have h1 : HasFDerivAt (fun p : ℝ × (ℝ × ℝ) => p.1 + p.2.1 ^ 2) (fst ℝ ℝ (ℝ × ℝ) +
      (2 * (0 : ℝ)) • (fst ℝ ℝ ℝ ∘L snd ℝ ℝ (ℝ × ℝ))) (0, (0, 0)) := by
    have ha : HasFDerivAt (fun p : ℝ × (ℝ × ℝ) => p.2.1) (fst ℝ ℝ ℝ ∘L snd ℝ ℝ (ℝ × ℝ))
        (0, (0, 0)) := (fst ℝ ℝ ℝ ∘L snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt
    have h := (hasFDerivAt_fst (𝕜 := ℝ) (p := ((0, (0, 0)) : ℝ × (ℝ × ℝ)))).add (ha.pow 2)
    convert h using 1
    ext <;> simp
  have h2 : HasFDerivAt (fun p : ℝ × (ℝ × ℝ) => p.2.2) (snd ℝ ℝ ℝ ∘L snd ℝ ℝ (ℝ × ℝ))
      (0, (0, 0)) := (snd ℝ ℝ ℝ ∘L snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt
  have h3 : fderiv ℝ H (0, (0, 0)) = _ := (h1.prodMk h2).fderiv
  rw [h3]
  simp

/-- The reduction theorem applies to the fold. -/
theorem reduction : ∃ (q : ℕ) (W : Set (ℝ × EuclideanSpace ℝ (Fin q)))
    (L : ℝ × EuclideanSpace ℝ (Fin q) → ℝ), IsOpen W ∧ ContDiffOn ℝ ∞ L W ∧
      ∀ᶠ p in 𝓝 ((0, (0, 0)) : ℝ × (ℝ × ℝ)), H p = 0 → ∃ x, (p.1, x) ∈ W ∧ L (p.1, x) = A p ∧
        (∀ y, fderiv ℝ L (p.1, x) (0, y) = 0) ∧
        fderiv ℝ L (p.1, x) (1, 0) = fderiv ℝ A p (1, 0) :=
  exists_finite_reduction A H B isOpen_univ contDiff_A.contDiffOn contDiff_H.contDiffOn
    (fun p _ v => gradient p v) (Set.mem_univ _) (by simp [H]) isFredholm

end DistinctAreas.Fold
