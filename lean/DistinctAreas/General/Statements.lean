/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.General.Inputs
public import DistinctAreas.Paper.Statements

/-!
# Full statements of Theorems 1.3 (a)–(c), Theorem 1.4, and the abstract widths claim

These statements cover the full dimensional range of the paper:
* curves (`m = 1`) in every closed connected manifold of dimension `n ≥ 2`, and
* hypersurfaces (`m = n - 1`) in closed connected manifolds of dimension `3 ≤ n ≤ 7`,

using the general mod-2 `m`-cycle `p`-widths `mWidth m lam g hg p` (`ω_p^m(g)`) on the path
component of zero in `Mod2Cycle m M`.
-/

@[expose] public section

open scoped Manifold ContDiff Topology ENNReal
open MeasureTheory Set Filter

namespace DistinctAreas

open MinimalEquidistribution

/-- The dimensional range of Theorems 1.3 and 1.4: either curves (`m = 1`) in any closed manifold
of dimension `n ≥ 2`, or hypersurfaces (`m = n - 1`) in dimensions `3 ≤ n ≤ 7`. -/
def ValidWidthDim (n m : ℕ) : Prop :=
  (2 ≤ n ∧ m = 1) ∨ (3 ≤ n ∧ n ≤ 7 ∧ m = n - 1)

theorem ValidWidthDim.two_le {n m : ℕ} (h : ValidWidthDim n m) : 2 ≤ n := by
  rcases h with ⟨h2, _⟩ | ⟨h3, _, _⟩ <;> omega

theorem ValidWidthDim.one_le {n m : ℕ} (h : ValidWidthDim n m) : 1 ≤ m := by
  rcases h with ⟨_, rfl⟩ | ⟨h3, _, rfl⟩ <;> omega

theorem ValidWidthDim.le_pred {n m : ℕ} (h : ValidWidthDim n m) : m ≤ n - 1 := by
  rcases h with ⟨h2, rfl⟩ | ⟨h3, _, rfl⟩ <;> omega

variable {n : ℕ} {M : ClosedManifold n}

/-- The varifolds in `S_m(g)` realizing the general `m`-cycle widths `ω_{P i}^m(g)` are
**equidistributed on average** along the sequence `P : ℕ → ℕ`: for every continuous symmetric
2-tensor `k`, the ratio `∑_{i < q} ∫ tr_S k dV_i / ∑_{i < q} ω_{P i}^m(g)` converges to
`(m / n) (1 / vol_g M) ∫ tr_g k dvol_g`. -/
def IsMEquidistributed (m : ℕ) (lam : Cocycle (ZeroCycleComp m M) (n - m))
    (g : SymTensor n M) (P : ℕ → ℕ) : Prop :=
  ∃ hg : g ∈ Met n M,
    (∀ i, ∃ V ∈ stationaryClass g m, V univ = mWidth m lam g hg (P i)) ∧
    ∀ V : ℕ → Measure (Plane n M),
      (∀ i, V i ∈ stationaryClass g m ∧ V i univ = mWidth m lam g hg (P i)) →
      ∀ k : ContinuousTensor M,
        Tendsto (fun q : ℕ => (∑ i ∈ Finset.range q, ∫ S, k.trace g S ∂V i) /
          ∑ i ∈ Finset.range q, (mWidth m lam g hg (P i)).toReal) atTop
          (𝓝 ((m : ℝ) / (n : ℝ) * ((1 / totalVolume g) *
            ∫ x, k.trace g ⟨x, ⊤⟩ ∂(areaMeasure g M id))))

/-- **Theorem 1.4 (full dimensional range):** for `m = 1` (`n ≥ 2`) or `m = n - 1` (`3 ≤ n ≤ 7`),
and any width cohomology generator `lam`, there is a residual set `U' ⊆ U` with shy complement in
`Met(M)` such that for every `g ∈ U'` there are integers `P i → ∞` along which the unique
realizers `V_{P i}(g) ∈ S_m(g)` of `ω_{P i}^m(g)` are equidistributed on average. -/
def TheoremEquidistributionGeneral (n m : ℕ) (M : ClosedManifold n)
    (lam : Cocycle (ZeroCycleComp m M) (n - m)) : Prop :=
  ValidWidthDim n m → ConnectedSpace M → IsWidthGenerator n m M lam →
    ∃ U' : Set (SymTensor n M), U' ⊆ {g | g ∈ Met n M ∧ HasIndependentMasses g} ∧
      {g : Met n M | g.1 ∈ U'} ∈ residual (Met n M) ∧
      IsShy {g : SymTensor n M | g ∈ Met n M ∧ g ∉ U'} ∧
      ∀ g ∈ U', ∃ P : ℕ → ℕ, (∀ i, 1 ≤ P i) ∧ Tendsto P atTop atTop ∧
        IsMEquidistributed m lam g P

open scoped Classical in
/-- **The abstract widths claim (full dimensional range):** for `m = 1` (`n ≥ 2`) or `m = n - 1`
(`3 ≤ n ≤ 7`) and any width generator `lam`, there is a residual set `U' ⊆ U` with shy complement
in `Met(M)` such that for every `g ∈ U'`:
1. the widths `ω_p^m(g)` (`p ≥ 1`) are pairwise different (`p < q → ω_p^m(g) < ω_q^m(g)`),
2. each width `ω_p^m(g)` (`p ≥ 1`) is realized by a unique `V_p(g) ∈ S_m(g)`,
3. along every smooth path `(γ, γ')` with `γ 0 = g`, `t ↦ ω_p^m(γ t)` is differentiable at `0`
   with derivative `D_{γ' 0}(V_p(g))`, and
4. a sequence of these unique minimal objects `V_{P i}(g)` (`P i → ∞`) is equidistributed on
   average. -/
def AbstractWidthsClaim (n m : ℕ) (M : ClosedManifold n)
    (lam : Cocycle (ZeroCycleComp m M) (n - m)) : Prop :=
  ValidWidthDim n m → ConnectedSpace M → IsWidthGenerator n m M lam →
    ∃ U' : Set (SymTensor n M), U' ⊆ {g | g ∈ Met n M ∧ HasIndependentMasses g} ∧
      {g : Met n M | g.1 ∈ U'} ∈ residual (Met n M) ∧
      IsShy {g : SymTensor n M | g ∈ Met n M ∧ g ∉ U'} ∧
      ∀ g ∈ U', ∃ hg : g ∈ Met n M,
        (∀ p q : ℕ, 1 ≤ p → p < q → mWidth m lam g hg p < mWidth m lam g hg q) ∧
        (∀ p : ℕ, 1 ≤ p →
          ∃! V : Measure (Plane n M), V ∈ stationaryClass g m ∧ V univ = mWidth m lam g hg p) ∧
        (∀ (p : ℕ), 1 ≤ p → ∀ (γ γ' : ℝ → SymTensor n M), HasPathDeriv γ γ' → γ 0 = g →
          ∀ V : Measure (Plane n M), V ∈ stationaryClass g m → V univ = mWidth m lam g hg p →
            HasDerivAt (fun t => if h : γ t ∈ Met n M then (mWidth m lam (γ t) h p).toReal else 0)
              (massDerivative g (γ' 0) V) 0) ∧
        (∃ P : ℕ → ℕ, (∀ i, 1 ≤ P i) ∧ Tendsto P atTop atTop ∧ IsMEquidistributed m lam g P)

end DistinctAreas
