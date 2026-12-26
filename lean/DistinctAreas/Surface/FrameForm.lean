/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Surface.Family
public import DistinctAreas.Surface.GraphEnergy

/-!
# The scalar product of the derivatives in the global frame is nonnegative

The form `∑ G^{ab} ⟨C_a, C_b⟩`, with the inverse `G^{ab}` of the matrix of the metric `f₀^* g₀` in
the global frame, is a sum of squares, so it is nonnegative.
-/

@[expose] public section

open scoped Manifold ContDiff Topology
open MeasureTheory Set Filter

namespace DistinctAreas

section Matrices

variable {K N : ℕ}

/-- A positive semidefinite matrix and a scalar product give a sum of squares. -/
private theorem exists_sum_squares {G : Matrix (Fin K) (Fin K) ℝ} (hG : G.PosSemidef) :
    ∃ (l : ℕ) (v : Fin l → Fin K → ℝ), ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
      (s : V →L[ℝ] V →L[ℝ] ℝ) (C : Fin K → V), ∑ a, ∑ a', G a a' * s (C a) (C a') =
        ∑ i, s (∑ a, v i a • C a) (∑ a, v i a • C a) := by
  obtain ⟨l, v, hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.1 hG
  refine ⟨l, v, fun V _ _ s C => ?_⟩
  have h1 : ∀ a a', G a a' = ∑ i, v i a * v i a' := by
    intro a a'
    rw [hv, Matrix.sum_apply]
    exact Finset.sum_congr rfl fun i _ => by simp [Matrix.vecMulVec_apply]
  have h2 : ∀ i, s (∑ a, v i a • C a) (∑ a, v i a • C a) =
      ∑ a, ∑ a', v i a * v i a' * s (C a) (C a') := by
    intro i
    simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => by ring
  simp only [h1, h2, Finset.sum_mul]
  rw [Finset.sum_comm' (s := Finset.univ) (t := fun _ => Finset.univ) (t' := Finset.univ)
    (s' := fun _ => Finset.univ) (by simp)]
  rw [Finset.sum_comm]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin l)))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin l)))]

/-- A positive semidefinite matrix and a scalar product give a nonnegative form. -/
theorem sum_form_nonneg {G : Matrix (Fin K) (Fin K) ℝ} (hG : G.PosSemidef)
    (s : Eu N →L[ℝ] Eu N →L[ℝ] ℝ) (hs : ∀ v, v ≠ 0 → 0 < s v v) (C : Fin K → Eu N) :
    0 ≤ ∑ a, ∑ a', G a a' * s (C a) (C a') := by
  obtain ⟨l, v, hv⟩ := exists_sum_squares hG
  rw [hv]
  refine Finset.sum_nonneg fun i _ => ?_
  rcases eq_or_ne (∑ a, v i a • C a) 0 with h | h
  · rw [h, map_zero]
  · exact (hs _ h).le

end Matrices

namespace Base

variable {m n : ℕ} {M : ClosedManifold n} {S : ClosedManifold m} (𝓑 : Base M S)

/-- The inverse matrix of the metric `f₀^* g₀` in the global frame is positive definite. -/
theorem posDef_matG_inv (x : S) :
    (AreaAux.matG 𝓑.B 𝓑.pull (AreaAux.emb 𝓑.B x))⁻¹.PosDef :=
  (𝓑.B.posDef_metric 𝓑.pull_mem_Met (𝓑.B.e.1 x)).inv

/-- The scalar product of the derivatives in the global frame is nonnegative. -/
theorem frameForm_nonneg (x : S) (C : Fin 𝓑.B.N → Eu 𝓑.A.N) : 0 ≤ 𝓑.frameForm x C C :=
  sum_form_nonneg (𝓑.posDef_matG_inv x).posSemidef (BForm.bil (𝓑.scal x)) (𝓑.scal_symm_pos.2 x) C

end Base

end DistinctAreas
