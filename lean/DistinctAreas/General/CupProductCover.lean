/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import MinimalEquidistribution.Proofs.Cohomology
public import MinimalEquidistribution.Proofs.HomotopyInvariance
public import DistinctAreas.General.CubicalRetraction

/-!
# Singular `ℤ/2`-cohomology cup-product vanishing on a two-piece cover

We prove:
1. The pullback of any singular cocycle of degree `d ≥ 1` along a constant map is a coboundary.
2. A singular cochain whose restriction to each member of a pairwise disjoint open cover is a
   coboundary is globally a coboundary.
3. **Open-cover cup-product lemma:** if `U, W` are open sets covering a topological space `S`,
   `c₁` is a `p`-cocycle (`p ≥ 1`) whose restriction to `U` is a coboundary, and `c₂` is a
   `q`-cocycle (`q ≥ 1`) whose restriction to `W` is a coboundary, then `cochainCup c₁ c₂` is a
   coboundary on `S` (via affine barycentric subdivision of `StdSimplex` and the Lebesgue number
   lemma).
4. **Cubical Lusternik–Schnirelmann lemma:** if a finite cubical complex `X` is the union of two
   subcomplexes `Y, Z` (`X.cells = Y.cells ∪ Z.cells`), `c` is a `d`-cocycle (`d ≥ 1`) on `|X|`
   whose restriction to `|Y|` is a coboundary and whose `p`-th cup power restricts to a coboundary
   on `|Z|` (`p ≥ 1`), then `cochainCupPow c (p + 1)` is a coboundary on `|X|`.
-/

@[expose] public section

open scoped Topology
open Set

namespace DistinctAreas

open MinimalEquidistribution

/-! ### Basic `ZMod 2` singular cochain algebra -/

private theorem zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

private theorem zmod2_sub_eq_add (a b : ZMod 2) : a - b = a + b := by
  fin_cases a <;> fin_cases b <;> decide

private theorem zmod2_cup_decomp (a1 b1 a2 b2 : ZMod 2) :
    a1 * a2 = (a1 + b1) * (a2 + b2) + b1 * (a2 + b2) + a1 * b2 := by
  fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;> decide

private theorem zmod2_cast_two_mul_add_one (n : ℕ) : ((2 * n + 1 : ℕ) : ZMod 2) = 1 := by
  rw [Nat.cast_add, Nat.cast_mul]
  have h2 : ((2 : ℕ) : ZMod 2) = 0 := by decide
  rw [h2, zero_mul, zero_add, Nat.cast_one]

private theorem cochain_add_self {X : Type*} [TopologicalSpace X] {k : ℕ}
    (c : SingularCochain X k) : c + c = 0 := by
  funext σ; exact zmod2_add_self (c σ)

private theorem cochain_sub_eq_add {X : Type*} [TopologicalSpace X] {k : ℕ}
    (c₁ c₂ : SingularCochain X k) : c₁ - c₂ = c₁ + c₂ := by
  funext σ; exact zmod2_sub_eq_add (c₁ σ) (c₂ σ)

private theorem coboundary_zero {X : Type*} [TopologicalSpace X] (k : ℕ) :
    coboundary (0 : SingularCochain X k) = 0 := by
  funext σ
  change ∑ _i : Fin (k + 2), (0 : ZMod 2) = 0
  exact Finset.sum_const_zero

private theorem coboundary_add {X : Type*} [TopologicalSpace X] {k : ℕ}
    (c₁ c₂ : SingularCochain X k) :
    coboundary (c₁ + c₂) = coboundary c₁ + coboundary c₂ := by
  funext σ
  change (∑ i : Fin (k + 2),
      (c₁ (σ.comp ⟨simplexFace i, continuous_simplexFace i⟩) +
       c₂ (σ.comp ⟨simplexFace i, continuous_simplexFace i⟩))) =
    (∑ i : Fin (k + 2), c₁ (σ.comp ⟨simplexFace i, continuous_simplexFace i⟩)) +
    (∑ i : Fin (k + 2), c₂ (σ.comp ⟨simplexFace i, continuous_simplexFace i⟩))
  exact Finset.sum_add_distrib

private theorem isCoboundary_zero' {X : Type*} [TopologicalSpace X] :
    ∀ n : ℕ, IsCoboundary (0 : SingularCochain X n)
  | 0 => rfl
  | k + 1 => ⟨0, coboundary_zero k⟩

private theorem isCoboundary_add' {X : Type*} [TopologicalSpace X] :
    ∀ {n : ℕ} {c₁ c₂ : SingularCochain X n},
      IsCoboundary c₁ → IsCoboundary c₂ → IsCoboundary (c₁ + c₂)
  | 0, _, _, h₁, h₂ => by subst h₁; subst h₂; exact add_zero 0
  | _ + 1, _, _, ⟨b₁, hb₁⟩, ⟨b₂, hb₂⟩ => ⟨b₁ + b₂, by rw [coboundary_add, hb₁, hb₂]⟩

private theorem isCocycle_add {X : Type*} [TopologicalSpace X] {n : ℕ}
    {c₁ c₂ : SingularCochain X n} (h₁ : IsCocycle c₁) (h₂ : IsCocycle c₂) :
    IsCocycle (c₁ + c₂) := by
  unfold IsCocycle at *
  rw [coboundary_add, h₁, h₂, add_zero]

private theorem cochain_cast_symm {X : Type*} [TopologicalSpace X] {a b : ℕ}
    (h : a = b) (c : SingularCochain X a) :
    h.symm ▸ (h ▸ c) = c := by
  subst h; rfl

private theorem cochainPullback_cast' {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {a b : ℕ} (h : a = b) (f : C(X, Y)) (c : SingularCochain Y a) :
    cochainPullback f (h ▸ c) = h ▸ cochainPullback f c := by
  subst h; rfl

/-! ### Theorem 1: Pullback along a constant map -/

/-- The pullback of any singular `ℤ/2`-cocycle of degree `d ≥ 1` along a constant map is a
coboundary. -/
theorem isCoboundary_cochainPullback_const {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {d : ℕ} (hd : 1 ≤ d) {c : SingularCochain Y d} (hc : IsCocycle c) (y₀ : Y) :
    IsCoboundary (cochainPullback (ContinuousMap.const X y₀) c) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  let σ₀ : C(StdSimplex (k + 1), Y) := ContinuousMap.const _ y₀
  have hpull : ∀ σ : C(StdSimplex (k + 1), X),
      cochainPullback (ContinuousMap.const X y₀) c σ = c σ₀ := by
    intro σ
    show c ((ContinuousMap.const X y₀).comp σ) = c σ₀
    congr 1
  have hcoc : ((k + 3 : ℕ) : ZMod 2) * c σ₀ = 0 := by
    have h0 : coboundary c (ContinuousMap.const (StdSimplex (k + 2)) y₀) = 0 := by
      rw [hc]; rfl
    change (∑ i : Fin (k + 3),
      c ((ContinuousMap.const (StdSimplex (k + 2)) y₀).comp
        ⟨simplexFace i, continuous_simplexFace i⟩)) = 0 at h0
    have hface : ∀ i : Fin (k + 3),
        (ContinuousMap.const (StdSimplex (k + 2)) y₀).comp
          ⟨simplexFace i, continuous_simplexFace i⟩ = σ₀ := by
      intro i; ext t; rfl
    simp_rw [hface] at h0
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at h0
    exact h0
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hcast : ((m + m + 3 : ℕ) : ZMod 2) = 1 := by
      have hEq : m + m + 3 = 2 * (m + 1) + 1 := by omega
      rw [hEq]
      exact zmod2_cast_two_mul_add_one (m + 1)
    rw [hcast, one_mul] at hcoc
    refine ⟨0, ?_⟩
    rw [coboundary_zero]
    funext σ
    change (0 : ZMod 2) = cochainPullback (ContinuousMap.const X y₀) c σ
    rw [hpull σ, hcoc]
  · refine ⟨fun _ => c σ₀, ?_⟩
    funext σ
    rw [hpull σ]
    change (∑ _i : Fin (2 * m + 1 + 2), c σ₀) = c σ₀
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hcast : ((2 * m + 1 + 2 : ℕ) : ZMod 2) = 1 := by
      have hEq : 2 * m + 1 + 2 = 2 * (m + 1) + 1 := by omega
      rw [hEq]
      exact zmod2_cast_two_mul_add_one (m + 1)
    rw [hcast, one_mul]

/-! ### Convexity, compactness, and connectedness of `StdSimplex` -/

private def stdVertex (k : ℕ) (j : Fin (k + 1)) : StdSimplex k :=
  ⟨fun i => if i = j then 1 else 0, by
    refine ⟨fun i => ?_, ?_⟩
    · dsimp only; split_ifs <;> norm_num
    · simp⟩

private instance (k : ℕ) : Nonempty (StdSimplex k) := ⟨stdVertex k 0⟩

private theorem convex_stdSimplex (k : ℕ) : Convex ℝ (StdSimplex k) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i => add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hx.2, hy.2, mul_one, mul_one, hab]

private instance (k : ℕ) : PreconnectedSpace (StdSimplex k) :=
  Subtype.preconnectedSpace ((convex_stdSimplex k).isPreconnected)

private instance (k : ℕ) : ConnectedSpace (StdSimplex k) :=
  ⟨inferInstance⟩

private theorem isCompact_stdSimplex (k : ℕ) : IsCompact (StdSimplex k) := by
  have hsub : StdSimplex k ⊆ Set.pi univ (fun _ : Fin (k + 1) => Icc (0 : ℝ) 1) := by
    intro x hx i _
    refine ⟨hx.1 i, ?_⟩
    calc x i ≤ ∑ j : Fin (k + 1), x j :=
          Finset.single_le_sum (fun j _ => hx.1 j) (Finset.mem_univ i)
      _ = 1 := hx.2
  have hclosed : IsClosed (StdSimplex k) := by
    have hEq : StdSimplex k =
        (⋂ i : Fin (k + 1), {x : Fin (k + 1) → ℝ | 0 ≤ x i}) ∩
        {x : Fin (k + 1) → ℝ | ∑ i : Fin (k + 1), x i = 1} := by
      ext x; simp [StdSimplex]
    rw [hEq]
    exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)
  exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hclosed hsub

private instance (k : ℕ) : CompactSpace (StdSimplex k) :=
  isCompact_iff_compactSpace.1 (isCompact_stdSimplex k)

/-! ### Theorem 2: Disjoint open cover -/

/-- If `S` is covered by pairwise disjoint open sets `U i` and a singular `d`-cochain `c` (`d ≥ 1`)
restricts to a coboundary on each `U i`, then `c` is a coboundary on `S`. -/
theorem isCoboundary_of_disjoint_open_cover {S ι : Type*} [TopologicalSpace S] {d : ℕ} (hd : 1 ≤ d)
    (U : ι → Set S) (hU : ∀ i, IsOpen (U i)) (hcov : ⋃ i, U i = univ)
    (hdisj : Pairwise fun i j => Disjoint (U i) (U j))
    (c : SingularCochain S d)
    (hc : ∀ i, IsCoboundary (cochainPullback (⟨Subtype.val, continuous_subtype_val⟩ : C(U i, S)) c)) :
    IsCoboundary c := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  choose b hb using hc
  have hmem_index : ∀ {m : ℕ} (τ : C(StdSimplex m, S)),
      ∃ i : ι, range τ ⊆ U i := by
    intro m τ
    have hv : τ (stdVertex m 0) ∈ ⋃ i, U i := by rw [hcov]; trivial
    obtain ⟨i, hi⟩ := mem_iUnion.1 hv
    refine ⟨i, ?_⟩
    have hconn : IsPreconnected (range τ) := isPreconnected_range τ.continuous
    have hsub : range τ ⊆ U i ∪ (⋃ j ≠ i, U j) := by
      intro y _
      have hy : y ∈ ⋃ j, U j := by rw [hcov]; trivial
      obtain ⟨j, hj⟩ := mem_iUnion.1 hy
      by_cases hji : j = i
      · subst hji; exact Or.inl hj
      · exact Or.inr (mem_biUnion hji hj)
    have hopen2 : IsOpen (⋃ j ≠ i, U j) := isOpen_biUnion fun j _ => hU j
    have hdisj_sets : Disjoint (U i) (⋃ j ≠ i, U j) := by
      rw [disjoint_iUnion₂_right]
      intro j hji
      exact hdisj (Ne.symm hji)
    rcases hconn.subset_or_subset (hU i) hopen2 hdisj_sets hsub with h1 | h2
    · exact h1
    · exfalso
      exact Set.disjoint_left.1 hdisj_sets hi (h2 (mem_range_self (stdVertex m 0)))
  have huniq : ∀ {m : ℕ} (τ : C(StdSimplex m, S)) {i j : ι},
      range τ ⊆ U i → range τ ⊆ U j → i = j := by
    intro m τ i j hi hj
    by_contra hne
    exact Set.disjoint_left.1 (hdisj hne) (hi (mem_range_self (stdVertex m 0)))
      (hj (mem_range_self (stdVertex m 0)))
  classical
  let B : SingularCochain S k := fun τ =>
    let i := Classical.choose (hmem_index τ)
    let hi : range τ ⊆ U i := Classical.choose_spec (hmem_index τ)
    b i ⟨fun t => ⟨τ t, hi (mem_range_self t)⟩, τ.continuous.subtype_mk _⟩
  refine ⟨B, ?_⟩
  funext σ
  obtain ⟨i, hi⟩ := hmem_index σ
  let σ' : C(StdSimplex (k + 1), U i) :=
    ⟨fun t => ⟨σ t, hi (mem_range_self t)⟩, σ.continuous.subtype_mk _⟩
  have hbi := congrFun (hb i) σ'
  have hface_eq : ∀ r : Fin (k + 2),
      B (σ.comp ⟨simplexFace r, continuous_simplexFace r⟩) =
        b i (σ'.comp ⟨simplexFace r, continuous_simplexFace r⟩) := by
    intro r
    let τ := σ.comp ⟨simplexFace r, continuous_simplexFace r⟩
    have hτi : range τ ⊆ U i := by
      rintro _ ⟨t, rfl⟩; exact hi (mem_range_self _)
    let j := Classical.choose (hmem_index τ)
    have hj : range τ ⊆ U j := Classical.choose_spec (hmem_index τ)
    have hji : j = i := huniq τ hj hτi
    show b j ⟨fun t => ⟨τ t, hj (mem_range_self t)⟩, _⟩ =
      b i (σ'.comp ⟨simplexFace r, continuous_simplexFace r⟩)
    subst hji
    rfl
  calc coboundary B σ
      = ∑ r : Fin (k + 2), B (σ.comp ⟨simplexFace r, continuous_simplexFace r⟩) := rfl
    _ = ∑ r : Fin (k + 2), b i (σ'.comp ⟨simplexFace r, continuous_simplexFace r⟩) :=
        Finset.sum_congr rfl fun r _ => hface_eq r
    _ = coboundary (b i) σ' := rfl
    _ = cochainPullback (⟨Subtype.val, continuous_subtype_val⟩ : C(U i, S)) c σ' := hbi
    _ = c σ := rfl

/-! ### Affine simplices, barycentric subdivision, and chain homotopy over `ZMod 2` -/

/-- An affine `k`-simplex inside `StdSimplex m` is specified by its `k + 1` vertices. -/
private abbrev AffSimplex (m k : ℕ) := Fin (k + 1) → StdSimplex m

/-- An affine `k`-chain inside `StdSimplex m` represented as a formal list (summed in `ZMod 2`). -/
private abbrev AffChain (m k : ℕ) := List (AffSimplex m k)

/-- The identity affine `m`-simplex on `StdSimplex m`. -/
private def idAffSimplex (m : ℕ) : AffSimplex m m := stdVertex m

/-- Continuous affine map `StdSimplex k → StdSimplex m` determined by `v : AffSimplex m k`. -/
private def affMap {m k : ℕ} (v : AffSimplex m k) : C(StdSimplex k, StdSimplex m) :=
  ⟨fun t => ⟨fun j => ∑ i : Fin (k + 1), t.1 i * (v i).1 j, by
    refine ⟨fun j => Finset.sum_nonneg fun i _ => mul_nonneg (t.2.1 i) ((v i).2.1 j), ?_⟩
    rw [Finset.sum_comm]
    have h1 : ∀ i : Fin (k + 1),
        (∑ j : Fin (m + 1), t.1 i * (v i).1 j) = t.1 i := by
      intro i
      rw [← Finset.mul_sum, (v i).2.2, mul_one]
    simp_rw [h1]
    exact t.2.2⟩,
    Continuous.subtype_mk (continuous_pi fun j =>
      continuous_finsetSum _ fun i _ =>
        ((continuous_apply i).comp continuous_subtype_val).mul continuous_const) _⟩

private theorem affMap_id (m : ℕ) : affMap (idAffSimplex m) = ContinuousMap.id (StdSimplex m) := by
  ext t j
  show (∑ i : Fin (m + 1), t.1 i * (if j = i then (1 : ℝ) else 0)) = t.1 j
  simp

/-- The `i`-th face of an affine `(k + 1)`-simplex, dropping vertex `i`. -/
private def affFace {m k : ℕ} (i : Fin (k + 2)) (v : AffSimplex m (k + 1)) : AffSimplex m k :=
  fun j => v (i.succAbove j)

private theorem affMap_affFace {m k : ℕ} (i : Fin (k + 2)) (v : AffSimplex m (k + 1)) :
    affMap (affFace i v) = (affMap v).comp ⟨simplexFace i, continuous_simplexFace i⟩ := by
  ext t j
  show (∑ l : Fin (k + 1), t.1 l * (v (i.succAbove l)).1 j) =
    ∑ r : Fin (k + 2), (i.insertNth (α := fun _ => ℝ) 0 t.1 r) * (v r).1 j
  rw [Fin.sum_univ_succAbove _ i]
  simp

private theorem affMap_recover_vertices {m k : ℕ} (w : AffSimplex m k) :
    (fun i => affMap w (stdVertex k i)) = w := by
  funext i
  ext r
  show (∑ a : Fin (k + 1), (if a = i then (1 : ℝ) else 0) * (w a).1 r) = (w i).1 r
  simp

/-- Pushforward of an affine `k`-simplex in `StdSimplex m` along `f : C(StdSimplex p, StdSimplex m)`. -/
private def affPush {p m k : ℕ} (f : C(StdSimplex p, StdSimplex m)) (v : AffSimplex p k) :
    AffSimplex m k :=
  fun i => f (v i)

/-- If `f = affMap u` is affine, then `affMap (affPush (affMap u) v) = (affMap u).comp (affMap v)`. -/
private theorem affMap_affPush {p m k : ℕ} (u : AffSimplex m p) (v : AffSimplex p k) :
    affMap (affPush (affMap u) v) = (affMap u).comp (affMap v) := by
  ext t j
  show (∑ i : Fin (k + 1), t.1 i * ∑ l : Fin (p + 1), (v i).1 l * (u l).1 j) =
    ∑ l : Fin (p + 1), (∑ i : Fin (k + 1), t.1 i * (v i).1 l) * (u l).1 j
  simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

/-- Boundary of a single affine `(k + 1)`-simplex. -/
private def affSimplexBoundary {m k : ℕ} (v : AffSimplex m (k + 1)) : AffChain m k :=
  (List.finRange (k + 2)).map (fun i => affFace i v)

/-- Boundary of an affine `(k + 1)`-chain. -/
private def affBoundary {m k : ℕ} (α : AffChain m (k + 1)) : AffChain m k :=
  α.flatMap affSimplexBoundary

/-- Cone of an affine `k`-simplex from apex `b : StdSimplex m`. -/
private def affConeSimplex {m k : ℕ} (b : StdSimplex m) (v : AffSimplex m k) :
    AffSimplex m (k + 1) :=
  Fin.cons b v

/-- Cone of an affine `k`-chain from apex `b : StdSimplex m`. -/
private def affCone {m k : ℕ} (b : StdSimplex m) (α : AffChain m k) : AffChain m (k + 1) :=
  α.map (affConeSimplex b)

private theorem affFace_zero_cone {m k : ℕ} (b : StdSimplex m) (v : AffSimplex m k) :
    affFace 0 (affConeSimplex b v) = v := by
  funext j
  simp [affFace, affConeSimplex]

private theorem affFace_succ_cone {m k : ℕ} (b : StdSimplex m) (i : Fin (k + 2))
    (v : AffSimplex m (k + 1)) :
    affFace i.succ (affConeSimplex b v) = affConeSimplex b (affFace i v) := by
  funext j
  refine Fin.cases ?_ (fun l => ?_) j
  · simp [affFace, affConeSimplex]
  · simp [affFace, affConeSimplex, Fin.succ_succAbove_succ]

/-- The barycenter of an affine `k`-simplex in `StdSimplex m`. -/
private noncomputable def affBarycenter {m k : ℕ} (v : AffSimplex m k) : StdSimplex m :=
  ⟨fun j => (∑ i : Fin (k + 1), (v i).1 j) / ((k + 1 : ℕ) : ℝ), by
    have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    refine ⟨fun j => div_nonneg (Finset.sum_nonneg fun i _ => (v i).2.1 j) hpos.le, ?_⟩
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
    rw [Finset.sum_comm]
    simp_rw [(v _).2.2, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
    exact mul_inv_cancel₀ hpos.ne'⟩

/-- Barycentric subdivision `sd_k(v)` of an affine `k`-simplex in `StdSimplex m`. -/
private noncomputable def affSdSimplex {m : ℕ} : ∀ {k : ℕ}, AffSimplex m k → AffChain m k
  | 0, v => [v]
  | _ + 1, v => affCone (affBarycenter v) ((affSimplexBoundary v).flatMap affSdSimplex)

private noncomputable def affSd {m k : ℕ} (α : AffChain m k) : AffChain m k :=
  α.flatMap affSdSimplex

/-- Iterated barycentric subdivision `sd^n(α)`. -/
private noncomputable def affSdIter {m k : ℕ} : ℕ → AffChain m k → AffChain m k
  | 0, α => α
  | n + 1, α => affSd (affSdIter n α)

/-- Hatcher's chain homotopy `T_k(v)` between `id` and `sd_k` on affine simplices. -/
private noncomputable def affTSimplex {m : ℕ} : ∀ {k : ℕ}, AffSimplex m k → AffChain m (k + 1)
  | 0, _ => []
  | _ + 1, v =>
      affCone (affBarycenter v)
        (v :: (affSdSimplex v ++ (affSimplexBoundary v).flatMap affTSimplex))

private noncomputable def affT {m k : ℕ} (α : AffChain m k) : AffChain m (k + 1) :=
  α.flatMap affTSimplex

/-! ### Evaluation of singular cochains on affine chains in `StdSimplex m` -/

/-- Evaluate a `k`-cochain `c` on `S` along `σ : C(StdSimplex m, S)` at an affine `k`-chain `α`. -/
private def evalAffChain {S : Type*} [TopologicalSpace S] {m k : ℕ}
    (c : SingularCochain S k) (σ : C(StdSimplex m, S)) (α : AffChain m k) : ZMod 2 :=
  (α.map (fun v => c (σ.comp (affMap v)))).sum

private theorem evalAffChain_nil {S : Type*} [TopologicalSpace S] {m k : ℕ}
    (c : SingularCochain S k) (σ : C(StdSimplex m, S)) :
    evalAffChain c σ [] = 0 := rfl

private theorem evalAffChain_cons {S : Type*} [TopologicalSpace S] {m k : ℕ}
    (c : SingularCochain S k) (σ : C(StdSimplex m, S)) (v : AffSimplex m k) (α : AffChain m k) :
    evalAffChain c σ (v :: α) = c (σ.comp (affMap v)) + evalAffChain c σ α := by
  simp [evalAffChain]

private theorem evalAffChain_append {S : Type*} [TopologicalSpace S] {m k : ℕ}
    (c : SingularCochain S k) (σ : C(StdSimplex m, S)) (α β : AffChain m k) :
    evalAffChain c σ (α ++ β) = evalAffChain c σ α + evalAffChain c σ β := by
  simp [evalAffChain, List.map_append, List.sum_append]

private theorem evalAffChain_flatMap {S : Type*} [TopologicalSpace S] {m k : ℕ} {A : Type*}
    (c : SingularCochain S k) (σ : C(StdSimplex m, S)) (l : List A) (f : A → AffChain m k) :
    evalAffChain c σ (l.flatMap f) = (l.map (fun a => evalAffChain c σ (f a))).sum := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.flatMap_cons, evalAffChain_append, List.map_cons, List.sum_cons, ih]

private theorem list_map_finRange_eq_sum {n : ℕ} {M : Type*} [AddCommMonoid M] (f : Fin n → M) :
    ((List.finRange n).map f).sum = ∑ i : Fin n, f i := by
  rw [← Fin.sum_univ_def]

/-- Adjointness `⟨c, ∂ α⟩ = ⟨δ c, α⟩`. -/
private theorem evalAffChain_boundary {S : Type*} [TopologicalSpace S] {m k : ℕ}
    (c : SingularCochain S k) (σ : C(StdSimplex m, S)) (α : AffChain m (k + 1)) :
    evalAffChain c σ (affBoundary α) = evalAffChain (coboundary c) σ α := by
  rw [affBoundary, evalAffChain_flatMap, evalAffChain]
  congr 1
  apply List.map_congr_left
  intro v _
  rw [affSimplexBoundary, evalAffChain, List.map_map, list_map_finRange_eq_sum]
  change (∑ i : Fin (k + 2), c (σ.comp (affMap (affFace i v)))) =
    ∑ i : Fin (k + 2), c ((σ.comp (affMap v)).comp ⟨simplexFace i, continuous_simplexFace i⟩)
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [affMap_affFace]
  rfl

private theorem list_flatMap_comp {A B C : Type*} (l : List A) (f : A → List B) (g : B → List C) :
    (l.flatMap f).flatMap g = l.flatMap (fun a => (f a).flatMap g) := by
  induction l with
  | nil => rfl
  | cons a tl ih => simp [List.flatMap_cons, List.flatMap_append, ih]

/-- `∂ (∂ v) = 0` on cochain evaluations over `ZMod 2`. -/
private theorem evalAffChain_boundary_simplexBoundary {S : Type*} [TopologicalSpace S] {m k : ℕ}
    (c : SingularCochain S k) (σ : C(StdSimplex m, S)) (v : AffSimplex m (k + 2)) :
    evalAffChain c σ (affBoundary (affSimplexBoundary v)) = 0 := by
  have h1 : evalAffChain c σ (affBoundary (affBoundary [v])) =
      evalAffChain (coboundary (coboundary c)) σ [v] := by
    rw [evalAffChain_boundary, evalAffChain_boundary]
  have h2 : affBoundary [v] = affSimplexBoundary v := by
    simp [affBoundary]
  rw [← h2, h1, coboundary_coboundary, evalAffChain_cons, evalAffChain_nil, add_zero]
  rfl

/-- Cone boundary formula for `k = 0`: `⟨c, ∂ (cone b [v₀])⟩ = c(v₀) + c(b)` where `b` is constant
`0`-simplex. -/
private theorem evalAffChain_boundary_cone_zero {S : Type*} [TopologicalSpace S] {m : ℕ}
    (c : SingularCochain S 0) (σ : C(StdSimplex m, S)) (b : StdSimplex m) (v : AffSimplex m 0) :
    evalAffChain c σ (affSimplexBoundary (affConeSimplex b v)) =
      c (σ.comp (affMap v)) + c (σ.comp (affMap (fun _ => b))) := by
  rw [affSimplexBoundary, evalAffChain, List.map_map, list_map_finRange_eq_sum, Fin.sum_univ_two]
  have h0 : affFace 0 (affConeSimplex b v) = v := affFace_zero_cone b v
  have h1 : affFace 1 (affConeSimplex b v) = (fun _ : Fin 1 => b) := by
    funext j
    fin_cases j
    rfl
  rw [Function.comp_apply, Function.comp_apply, h0, h1]

/-- Cone boundary formula for `k + 1`: `∂ (cone b α) = α + cone b (∂ α)` on cochain evaluations. -/
private theorem evalAffChain_boundary_cone_succ {S : Type*} [TopologicalSpace S] {m k : ℕ}
    (c : SingularCochain S (k + 1)) (σ : C(StdSimplex m, S)) (b : StdSimplex m)
    (α : AffChain m (k + 1)) :
    evalAffChain c σ (affBoundary (affCone b α)) =
      evalAffChain c σ α + evalAffChain c σ (affCone b (affBoundary α)) := by
  induction α with
  | nil => simp [affCone, affBoundary, evalAffChain]
  | cons v tl ih =>
    have hcons_cone : affCone b (v :: tl) = affConeSimplex b v :: affCone b tl := rfl
    have hcons_bd : affBoundary (affConeSimplex b v :: affCone b tl) =
        affSimplexBoundary (affConeSimplex b v) ++ affBoundary (affCone b tl) := rfl
    rw [hcons_cone, hcons_bd, evalAffChain_append, ih]
    have hv : evalAffChain c σ (affSimplexBoundary (affConeSimplex b v)) =
        c (σ.comp (affMap v)) + evalAffChain c σ (affCone b (affSimplexBoundary v)) := by
      have hLHS : evalAffChain c σ (affSimplexBoundary (affConeSimplex b v)) =
          ∑ r : Fin (k + 3), c (σ.comp (affMap (affFace r (affConeSimplex b v)))) := by
        rw [affSimplexBoundary, evalAffChain, List.map_map, list_map_finRange_eq_sum]
        rfl
      have hRHS : evalAffChain c σ (affCone b (affSimplexBoundary v)) =
          ∑ i : Fin (k + 2), c (σ.comp (affMap (affConeSimplex b (affFace i v)))) := by
        rw [affCone, affSimplexBoundary, List.map_map, evalAffChain, List.map_map,
          list_map_finRange_eq_sum]
        rfl
      rw [hLHS, hRHS, Fin.sum_univ_succ, affFace_zero_cone]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [affFace_succ_cone]
    rw [hv, evalAffChain_cons]
    have hbd_cons : affCone b (affBoundary (v :: tl)) =
        affCone b (affSimplexBoundary v) ++ affCone b (affBoundary tl) := by
      simp [affBoundary, affCone, List.map_append]
    rw [hbd_cons, evalAffChain_append]
    abel

/-- Evaluate a linear functional `φ : AffSimplex m k → ZMod 2` on an affine chain `α`. -/
private def evalAffFun {m k : ℕ} (φ : AffSimplex m k → ZMod 2) (α : AffChain m k) : ZMod 2 :=
  (α.map φ).sum

private theorem evalAffFun_eq_evalAffChain {S : Type*} [TopologicalSpace S] {m k : ℕ}
    (c : SingularCochain S k) (σ : C(StdSimplex m, S)) (α : AffChain m k) :
    evalAffChain c σ α = evalAffFun (fun v => c (σ.comp (affMap v))) α := rfl

private theorem evalAffFun_append {m k : ℕ} (φ : AffSimplex m k → ZMod 2) (α β : AffChain m k) :
    evalAffFun φ (α ++ β) = evalAffFun φ α + evalAffFun φ β := by
  simp [evalAffFun, List.map_append, List.sum_append]

private theorem evalAffFun_flatMap {m k : ℕ} {A : Type*} (φ : AffSimplex m k → ZMod 2)
    (l : List A) (f : A → AffChain m k) :
    evalAffFun φ (l.flatMap f) = (l.map (fun a => evalAffFun φ (f a))).sum := by
  induction l with
  | nil => rfl
  | cons a tl ih => simp [List.flatMap_cons, evalAffFun_append, ih]

private def funCochain {m k : ℕ} (φ : AffSimplex m k → ZMod 2) :
    SingularCochain (StdSimplex m) k :=
  fun τ => φ (fun i => τ (stdVertex k i))

private theorem evalAffFun_eq_funCochain {m k : ℕ} (φ : AffSimplex m k → ZMod 2)
    (α : AffChain m k) :
    evalAffFun φ α = evalAffChain (funCochain φ) (ContinuousMap.id (StdSimplex m)) α := by
  induction α with
  | nil => rfl
  | cons w tl ih =>
    change φ w + evalAffFun φ tl =
      funCochain φ ((ContinuousMap.id (StdSimplex m)).comp (affMap w)) +
      evalAffChain (funCochain φ) (ContinuousMap.id (StdSimplex m)) tl
    rw [ih]
    congr 1
    change φ w = φ (fun i => affMap w (stdVertex k i))
    rw [affMap_recover_vertices]

private theorem evalAffChain_cone_eq {S : Type*} [TopologicalSpace S] {m k : ℕ}
    (c : SingularCochain S (k + 1)) (σ : C(StdSimplex m, S)) (b : StdSimplex m)
    (β : AffChain m k) :
    evalAffChain c σ (affCone b β) =
      evalAffFun (fun w => c (σ.comp (affMap (affConeSimplex b w)))) β := by
  simp [evalAffChain, evalAffFun, affCone, List.map_map, Function.comp_def]

private theorem evalAffChain_T_eq {S : Type*} [TopologicalSpace S] {m k : ℕ}
    (c : SingularCochain S (k + 1)) (σ : C(StdSimplex m, S)) (β : AffChain m k) :
    evalAffChain c σ (affT β) =
      evalAffFun (fun w => evalAffChain c σ (affTSimplex w)) β := by
  unfold affT
  rw [evalAffChain_flatMap]
  rfl

private theorem evalAffChain_sd_eq {S : Type*} [TopologicalSpace S] {m k : ℕ}
    (c : SingularCochain S k) (σ : C(StdSimplex m, S)) (β : AffChain m k) :
    evalAffChain c σ (affSd β) =
      evalAffFun (fun w => evalAffChain c σ (affSdSimplex w)) β := by
  unfold affSd
  rw [evalAffChain_flatMap]
  rfl

private theorem evalAffFun_boundary_simplexBoundary {m k : ℕ}
    (φ : AffSimplex m k → ZMod 2) (v : AffSimplex m (k + 2)) :
    evalAffFun φ (affBoundary (affSimplexBoundary v)) = 0 := by
  rw [evalAffFun_eq_funCochain, evalAffChain_boundary_simplexBoundary]

/-- `∂ (sd_{k+1} v) = sd_k (∂ v)` on linear functionals `AffSimplex m k → ZMod 2`. -/
private theorem evalAffFun_boundary_sdSimplex {m : ℕ} :
    ∀ {k : ℕ} (φ : AffSimplex m k → ZMod 2) (v : AffSimplex m (k + 1)),
      evalAffFun φ (affBoundary (affSdSimplex v)) =
        evalAffFun φ (affSd (affSimplexBoundary v))
  | 0, φ, v => by
    rw [evalAffFun_eq_funCochain, evalAffFun_eq_funCochain]
    let c := funCochain φ
    let σ := ContinuousMap.id (StdSimplex m)
    have hsd1 : affSdSimplex v =
        affCone (affBarycenter v) [affFace 0 v, affFace 1 v] := by
      simp [affSdSimplex, affSimplexBoundary, List.finRange_succ]
    rw [hsd1]
    change evalAffChain c σ (affSimplexBoundary (affConeSimplex (affBarycenter v) (affFace 0 v)) ++
      (affSimplexBoundary (affConeSimplex (affBarycenter v) (affFace 1 v)) ++ [])) = _
    rw [evalAffChain_append, evalAffChain_append, evalAffChain_nil, add_zero,
      evalAffChain_boundary_cone_zero, evalAffChain_boundary_cone_zero]
    have hsd0 : evalAffChain c σ (affSd (affSimplexBoundary v)) =
        c (σ.comp (affMap (affFace 0 v))) + c (σ.comp (affMap (affFace 1 v))) := by
      simp [affSd, affSdSimplex, affSimplexBoundary, List.finRange_succ, evalAffChain]
    rw [hsd0]
    set a0 := c (σ.comp (affMap (affFace 0 v)))
    set a1 := c (σ.comp (affMap (affFace 1 v)))
    set ab := c (σ.comp (affMap fun _ => affBarycenter v))
    have hcancel : (a0 + ab) + (a1 + ab) = a0 + a1 + (ab + ab) := by abel
    rw [hcancel, zmod2_add_self, add_zero]
  | k + 1, φ, v => by
    rw [evalAffFun_eq_funCochain, evalAffFun_eq_funCochain]
    let c := funCochain φ
    let σ := ContinuousMap.id (StdSimplex m)
    have hdef : affSdSimplex v = affCone (affBarycenter v) (affSd (affSimplexBoundary v)) := rfl
    rw [hdef, evalAffChain_boundary_cone_succ, evalAffChain_cone_eq]
    let ψ : AffSimplex m k → ZMod 2 := fun w =>
      c (σ.comp (affMap (affConeSimplex (affBarycenter v) w)))
    change evalAffChain c σ (affSd (affSimplexBoundary v)) +
      evalAffFun ψ (affBoundary (affSd (affSimplexBoundary v))) =
      evalAffChain c σ (affSd (affSimplexBoundary v))
    have hsub : evalAffFun ψ (affBoundary (affSd (affSimplexBoundary v))) =
        evalAffFun ψ (affSd (affBoundary (affSimplexBoundary v))) := by
      rw [affSd, affBoundary, list_flatMap_comp, evalAffFun_flatMap,
        affBoundary, affSd, list_flatMap_comp, evalAffFun_flatMap]
      congr 1
      apply List.map_congr_left
      intro w _
      exact evalAffFun_boundary_sdSimplex ψ w
    have hzero_rhs : evalAffFun ψ (affSd (affBoundary (affSimplexBoundary v))) = 0 := by
      rw [evalAffFun_eq_funCochain, evalAffChain_sd_eq, evalAffFun_boundary_simplexBoundary]
    rw [hsub, hzero_rhs, add_zero]

/-- `∂ (sd_{k+1} v) = sd_k (∂ v)` on cochain evaluations over `ZMod 2`. -/
private theorem evalAffChain_boundary_sdSimplex {S : Type*} [TopologicalSpace S] {m k : ℕ}
    (c : SingularCochain S k) (σ : C(StdSimplex m, S)) (v : AffSimplex m (k + 1)) :
    evalAffChain c σ (affBoundary (affSdSimplex v)) =
      evalAffChain c σ (affSd (affSimplexBoundary v)) :=
  evalAffFun_boundary_sdSimplex (fun w => c (σ.comp (affMap w))) v

/-- `sd` is a chain map: `⟨c, ∂ (sd α)⟩ = ⟨c, sd (∂ α)⟩`. -/
private theorem evalAffChain_boundary_sd {S : Type*} [TopologicalSpace S] {m k : ℕ}
    (c : SingularCochain S k) (σ : C(StdSimplex m, S)) (α : AffChain m (k + 1)) :
    evalAffChain c σ (affBoundary (affSd α)) = evalAffChain c σ (affSd (affBoundary α)) := by
  rw [affSd, affBoundary, list_flatMap_comp, evalAffChain_flatMap,
    affBoundary, affSd, list_flatMap_comp, evalAffChain_flatMap]
  congr 1
  apply List.map_congr_left
  intro v _
  exact evalAffChain_boundary_sdSimplex c σ v

/-- Hatcher's chain homotopy identity for `k + 1` on linear functionals `AffSimplex m (k + 1) → ZMod 2`. -/
private theorem evalAffFun_homotopy_simplex {m : ℕ} :
    ∀ {k : ℕ} (φ : AffSimplex m (k + 1) → ZMod 2) (v : AffSimplex m (k + 1)),
      evalAffFun φ (affBoundary (affTSimplex v)) +
        evalAffFun φ (affT (affSimplexBoundary v)) =
      φ v + evalAffFun φ (affSdSimplex v)
  | 0, φ, v => by
    rw [evalAffFun_eq_funCochain, evalAffFun_eq_funCochain, evalAffFun_eq_funCochain]
    let c := funCochain φ
    let σ := ContinuousMap.id (StdSimplex m)
    have hφv : φ v = c (σ.comp (affMap v)) := by
      change φ v = φ (fun i => affMap v (stdVertex 1 i))
      rw [affMap_recover_vertices]
    rw [hφv]
    have hflat0 : ∀ l : AffChain m 0, l.flatMap affTSimplex = [] := by
      intro l
      induction l with
      | nil => rfl
      | cons _ tl ih => exact ih
    have hT1 : affTSimplex v =
        affCone (affBarycenter v) (v :: affSdSimplex v) := by
      change affCone (affBarycenter v)
          (v :: (affSdSimplex v ++ (affSimplexBoundary v).flatMap affTSimplex)) = _
      rw [hflat0, List.append_nil]
    have hT0 : affT (affSimplexBoundary v) = [] := hflat0 _
    rw [hT1, hT0, evalAffChain_nil, add_zero, evalAffChain_boundary_cone_succ,
      evalAffChain_cons]
    have hbd : affBoundary (v :: affSdSimplex v) =
        affSimplexBoundary v ++ affBoundary (affSdSimplex v) := rfl
    rw [hbd, evalAffChain_cone_eq, evalAffFun_append, evalAffFun_boundary_sdSimplex]
    have hsd_id : ∀ l : AffChain m 0, affSd l = l := by
      intro l
      induction l with
      | nil => rfl
      | cons w tl ih => exact congrArg (List.cons w) ih
    rw [hsd_id (affSimplexBoundary v), zmod2_add_self, add_zero]
  | k + 1, φ, v => by
    rw [evalAffFun_eq_funCochain, evalAffFun_eq_funCochain, evalAffFun_eq_funCochain]
    let c := funCochain φ
    let σ := ContinuousMap.id (StdSimplex m)
    have hφv : φ v = c (σ.comp (affMap v)) := by
      change φ v = φ (fun i => affMap v (stdVertex (k + 2) i))
      rw [affMap_recover_vertices]
    rw [hφv]
    have hTdef : affTSimplex v =
        affCone (affBarycenter v) (v :: (affSdSimplex v ++ affT (affSimplexBoundary v))) := rfl
    rw [hTdef, evalAffChain_boundary_cone_succ, evalAffChain_cons, evalAffChain_append]
    have hzero : evalAffChain c σ
        (affCone (affBarycenter v)
          (affBoundary (v :: (affSdSimplex v ++ affT (affSimplexBoundary v))))) = 0 := by
      rw [evalAffChain_cone_eq]
      let ψ : AffSimplex m (k + 1) → ZMod 2 := fun w =>
        c (σ.comp (affMap (affConeSimplex (affBarycenter v) w)))
      change evalAffFun ψ
        (affBoundary (v :: (affSdSimplex v ++ affT (affSimplexBoundary v)))) = 0
      have hbd : affBoundary (v :: (affSdSimplex v ++ affT (affSimplexBoundary v))) =
          affSimplexBoundary v ++ (affBoundary (affSdSimplex v) ++
            affBoundary (affT (affSimplexBoundary v))) := by
        simp [affBoundary, List.flatMap_append]
      rw [hbd, evalAffFun_append, evalAffFun_append, evalAffFun_boundary_sdSimplex]
      have hIH_list : evalAffFun ψ (affBoundary (affT (affSimplexBoundary v))) =
          evalAffFun ψ (affSimplexBoundary v) +
          evalAffFun ψ (affSd (affSimplexBoundary v)) +
          evalAffFun ψ (affT (affBoundary (affSimplexBoundary v))) := by
        have h1 : affBoundary (affT (affSimplexBoundary v)) =
            (affSimplexBoundary v).flatMap (fun w => affBoundary (affTSimplex w)) := by
          unfold affT affBoundary; exact list_flatMap_comp _ _ _
        have h2 : affT (affBoundary (affSimplexBoundary v)) =
            (affSimplexBoundary v).flatMap (fun w => affT (affSimplexBoundary w)) := by
          unfold affT affBoundary; exact list_flatMap_comp _ _ _
        have hsum : evalAffFun ψ (affBoundary (affT (affSimplexBoundary v))) +
            evalAffFun ψ (affT (affBoundary (affSimplexBoundary v))) =
            evalAffFun ψ (affSimplexBoundary v) +
            evalAffFun ψ (affSd (affSimplexBoundary v)) := by
          rw [h1, h2, affSd, evalAffFun_flatMap, evalAffFun_flatMap, evalAffFun_flatMap]
          unfold evalAffFun
          induction (affSimplexBoundary v) with
          | nil => simp
          | cons w tl ih =>
            simp only [List.map_cons, List.sum_cons]
            have hw := evalAffFun_homotopy_simplex ψ w
            unfold evalAffFun at hw
            have hstep1 :
                ((List.map ψ (affBoundary (affTSimplex w))).sum +
                  (List.map (fun a => (List.map ψ (affBoundary (affTSimplex a))).sum) tl).sum) +
                ((List.map ψ (affT (affSimplexBoundary w))).sum +
                  (List.map (fun a => (List.map ψ (affT (affSimplexBoundary a))).sum) tl).sum) =
                ((List.map ψ (affBoundary (affTSimplex w))).sum +
                  (List.map ψ (affT (affSimplexBoundary w))).sum) +
                ((List.map (fun a => (List.map ψ (affBoundary (affTSimplex a))).sum) tl).sum +
                  (List.map (fun a => (List.map ψ (affT (affSimplexBoundary a))).sum) tl).sum) := by
              abel
            rw [hstep1, hw, ih]
            abel
        calc evalAffFun ψ (affBoundary (affT (affSimplexBoundary v)))
            = evalAffFun ψ (affBoundary (affT (affSimplexBoundary v))) +
                evalAffFun ψ (affT (affBoundary (affSimplexBoundary v))) +
                evalAffFun ψ (affT (affBoundary (affSimplexBoundary v))) := by
              rw [add_assoc, zmod2_add_self, add_zero]
          _ = _ := by rw [hsum]
      rw [hIH_list]
      have hT_zero : evalAffFun ψ (affT (affBoundary (affSimplexBoundary v))) = 0 := by
        rw [evalAffFun_eq_funCochain, evalAffChain_T_eq, evalAffFun_boundary_simplexBoundary]
      rw [hT_zero, add_zero]
      set s1 := evalAffFun ψ (affSimplexBoundary v)
      set s2 := evalAffFun ψ (affSd (affSimplexBoundary v))
      have hcanc : s1 + (s2 + (s1 + s2)) = (s1 + s1) + (s2 + s2) := by abel
      rw [hcanc, zmod2_add_self, zmod2_add_self, add_zero]
    rw [hzero, add_zero]
    set x0 := c (σ.comp (affMap v))
    set x1 := evalAffChain c σ (affSdSimplex v)
    set x2 := evalAffChain c σ (affT (affSimplexBoundary v))
    have hcanc : (x0 + (x1 + x2)) + x2 = x0 + x1 + (x2 + x2) := by abel
    rw [hcanc, zmod2_add_self, add_zero]

/-- Hatcher's chain homotopy identity for `k + 1`:
`∂ (T_{k+1} v) + T_k (∂ v) = v + sd_{k+1} v` on cochain evaluations over `ZMod 2`. -/
private theorem evalAffChain_homotopy_simplex {S : Type*} [TopologicalSpace S] {m k : ℕ}
    (c : SingularCochain S (k + 1)) (σ : C(StdSimplex m, S)) (v : AffSimplex m (k + 1)) :
    evalAffChain c σ (affBoundary (affTSimplex v)) +
      evalAffChain c σ (affT (affSimplexBoundary v)) =
    c (σ.comp (affMap v)) + evalAffChain c σ (affSdSimplex v) :=
  evalAffFun_homotopy_simplex (fun w => c (σ.comp (affMap w))) v

/-- Chain homotopy formula on chains of degree `k + 1`:
`⟨c, ∂ (T α)⟩ + ⟨c, T (∂ α)⟩ = ⟨c, α⟩ + ⟨c, sd α⟩`. -/
private theorem evalAffChain_homotopy_chain {S : Type*} [TopologicalSpace S] {m k : ℕ}
    (c : SingularCochain S (k + 1)) (σ : C(StdSimplex m, S)) (α : AffChain m (k + 1)) :
    evalAffChain c σ (affBoundary (affT α)) + evalAffChain c σ (affT (affBoundary α)) =
      evalAffChain c σ α + evalAffChain c σ (affSd α) := by
  induction α with
  | nil => simp [affT, affSd, affBoundary, evalAffChain]
  | cons v tl ih =>
    have h1 : affBoundary (affT (v :: tl)) = affBoundary (affTSimplex v) ++ affBoundary (affT tl) := by
      simp [affT, affBoundary, List.flatMap_append]
    have h2 : affT (affBoundary (v :: tl)) = affT (affSimplexBoundary v) ++ affT (affBoundary tl) := by
      simp [affT, affBoundary, List.flatMap_append]
    have h3 : affSd (v :: tl) = affSdSimplex v ++ affSd tl := rfl
    rw [h1, h2, h3, evalAffChain_append, evalAffChain_append, evalAffChain_append, evalAffChain_cons]
    have hv := evalAffChain_homotopy_simplex c σ v
    have hrearr :
        (evalAffChain c σ (affBoundary (affTSimplex v)) + evalAffChain c σ (affBoundary (affT tl))) +
          (evalAffChain c σ (affT (affSimplexBoundary v)) + evalAffChain c σ (affT (affBoundary tl))) =
        (evalAffChain c σ (affBoundary (affTSimplex v)) + evalAffChain c σ (affT (affSimplexBoundary v))) +
          (evalAffChain c σ (affBoundary (affT tl)) + evalAffChain c σ (affT (affBoundary tl))) := by
      abel
    rw [hrearr, hv, ih]
    abel

/-- Naturality of `affPush` along an affine map `affMap u`! -/
private theorem affBarycenter_affPush {p m k : ℕ} (u : AffSimplex m p) (v : AffSimplex p k) :
    affBarycenter (affPush (affMap u) v) = affMap u (affBarycenter v) := by
  ext j
  show (∑ i : Fin (k + 1), ∑ l : Fin (p + 1), (v i).1 l * (u l).1 j) / ((k + 1 : ℕ) : ℝ) =
    ∑ l : Fin (p + 1), ((∑ i : Fin (k + 1), (v i).1 l) / ((k + 1 : ℕ) : ℝ)) * (u l).1 j
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp_rw [div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private theorem affFace_affPush {p m k : ℕ} (f : C(StdSimplex p, StdSimplex m))
    (i : Fin (k + 2)) (v : AffSimplex p (k + 1)) :
    affFace i (affPush f v) = affPush f (affFace i v) := rfl

private theorem affConeSimplex_affPush {p m k : ℕ} (f : C(StdSimplex p, StdSimplex m))
    (b : StdSimplex p) (v : AffSimplex p k) :
    affConeSimplex (f b) (affPush f v) = affPush f (affConeSimplex b v) := by
  funext j
  refine Fin.cases rfl (fun _ => rfl) j

private theorem list_map_flatMap {A B C : Type*} (l : List A) (f : A → List B) (g : B → C) :
    (l.flatMap f).map g = l.flatMap (fun a => (f a).map g) := by
  induction l with
  | nil => rfl
  | cons a tl ih => simp [List.flatMap_cons, List.map_append, ih]

private theorem affCone_map_affPush {p m k : ℕ} (f : C(StdSimplex p, StdSimplex m))
    (b : StdSimplex p) (α : AffChain p k) :
    affCone (f b) (α.map (affPush f)) = (affCone b α).map (affPush f) := by
  unfold affCone
  rw [List.map_map, List.map_map]
  congr 1; funext w
  exact affConeSimplex_affPush f b w

private theorem affSdSimplex_affPush {p m : ℕ} (u : AffSimplex m p) :
    ∀ {k : ℕ} (v : AffSimplex p k),
      affSdSimplex (affPush (affMap u) v) = (affSdSimplex v).map (affPush (affMap u))
  | 0, _ => rfl
  | k + 1, v => by
    change affCone (affBarycenter (affPush (affMap u) v))
        ((affSimplexBoundary (affPush (affMap u) v)).flatMap affSdSimplex) =
      (affCone (affBarycenter v) ((affSimplexBoundary v).flatMap affSdSimplex)).map
        (affPush (affMap u))
    rw [affBarycenter_affPush]
    have hbd : (affSimplexBoundary (affPush (affMap u) v)).flatMap affSdSimplex =
        ((affSimplexBoundary v).flatMap affSdSimplex).map (affPush (affMap u)) := by
      unfold affSimplexBoundary
      rw [List.flatMap_map, List.flatMap_map, list_map_flatMap]
      congr 1; funext i
      exact affSdSimplex_affPush u (affFace i v)
    rw [hbd, affCone_map_affPush]

private theorem affTSimplex_affPush {p m : ℕ} (u : AffSimplex m p) :
    ∀ {k : ℕ} (v : AffSimplex p k),
      affTSimplex (affPush (affMap u) v) = (affTSimplex v).map (affPush (affMap u))
  | 0, _ => rfl
  | k + 1, v => by
    change affCone (affBarycenter (affPush (affMap u) v))
        (affPush (affMap u) v ::
          (affSdSimplex (affPush (affMap u) v) ++
            (affSimplexBoundary (affPush (affMap u) v)).flatMap affTSimplex)) =
      (affCone (affBarycenter v)
        (v :: (affSdSimplex v ++ (affSimplexBoundary v).flatMap affTSimplex))).map
        (affPush (affMap u))
    rw [affBarycenter_affPush, affSdSimplex_affPush]
    have hbd : (affSimplexBoundary (affPush (affMap u) v)).flatMap affTSimplex =
        ((affSimplexBoundary v).flatMap affTSimplex).map (affPush (affMap u)) := by
      unfold affSimplexBoundary
      rw [List.flatMap_map, List.flatMap_map, list_map_flatMap]
      congr 1; funext i
      exact affTSimplex_affPush u (affFace i v)
    rw [hbd]
    have hinner : affPush (affMap u) v ::
        ((affSdSimplex v).map (affPush (affMap u)) ++
          ((affSimplexBoundary v).flatMap affTSimplex).map (affPush (affMap u))) =
        (v :: (affSdSimplex v ++ (affSimplexBoundary v).flatMap affTSimplex)).map
          (affPush (affMap u)) := by
      simp [List.map_append]
    rw [hinner, affCone_map_affPush]

private theorem affSd_map_affPush {p m k : ℕ} (u : AffSimplex m p) (α : AffChain p k) :
    affSd (α.map (affPush (affMap u))) = (affSd α).map (affPush (affMap u)) := by
  induction α with
  | nil => rfl
  | cons v tl ih =>
    change affSdSimplex (affPush (affMap u) v) ++ affSd (tl.map (affPush (affMap u))) =
      (affSdSimplex v ++ affSd tl).map (affPush (affMap u))
    rw [affSdSimplex_affPush, ih, List.map_append]

private theorem affSdIter_map_affPush {p m k : ℕ} (u : AffSimplex m p) (n : ℕ) (α : AffChain p k) :
    affSdIter n (α.map (affPush (affMap u))) = (affSdIter n α).map (affPush (affMap u)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [affSdIter, ih, affSd_map_affPush]

private theorem affT_map_affPush {p m k : ℕ} (u : AffSimplex m p) (α : AffChain p k) :
    affT (α.map (affPush (affMap u))) = (affT α).map (affPush (affMap u)) := by
  induction α with
  | nil => rfl
  | cons v tl ih =>
    change affTSimplex (affPush (affMap u) v) ++ affT (tl.map (affPush (affMap u))) =
      (affTSimplex v ++ affT tl).map (affPush (affMap u))
    rw [affTSimplex_affPush, ih, List.map_append]

private theorem evalAffChain_map_affPush {S : Type*} [TopologicalSpace S] {p m k : ℕ}
    (c : SingularCochain S k) (σ : C(StdSimplex m, S)) (u : AffSimplex m p) (α : AffChain p k) :
    evalAffChain c σ (α.map (affPush (affMap u))) =
      evalAffChain c (σ.comp (affMap u)) α := by
  rw [evalAffChain, evalAffChain, List.map_map]
  congr 1
  apply List.map_congr_left
  intro v _
  simp only [Function.comp_apply, affMap_affPush]
  rfl

private theorem simplexFace_eq_affMap {k : ℕ} (i : Fin (k + 2)) :
    (⟨simplexFace i, continuous_simplexFace i⟩ : C(StdSimplex k, StdSimplex (k + 1))) =
      affMap (affFace i (idAffSimplex (k + 1))) := by
  rw [affMap_affFace, affMap_id, ContinuousMap.id_comp]

/-! ### Mesh / diameter contraction of barycentric subdivision -/

/-- Vertex-diameter of an affine `k`-simplex in `StdSimplex m`: `max_{i, j} dist (v i) (v j)`
expressed as a proposition `affMeshLe v r ↔ ∀ i j, dist (v i) (v j) ≤ r`. -/
private def affMeshLe {m k : ℕ} (v : AffSimplex m k) (r : ℝ) : Prop :=
  ∀ i j : Fin (k + 1), dist (v i) (v j) ≤ r

/-- Because `dist` on `StdSimplex m` is induced by the `ℓ^∞` norm on `Fin (m + 1) → ℝ`, every
point in the image of `affMap v` is within `r` of every vertex (and within `r` of every other
point in the image) whenever `affMeshLe v r`! -/
private theorem dist_affMap_le_of_affMeshLe {m k : ℕ} {v : AffSimplex m k} {r : ℝ}
    (hr : 0 ≤ r) (hv : affMeshLe v r) (s t : StdSimplex k) :
    dist (affMap v s) (affMap v t) ≤ r := by
  change dist (affMap v s).1 (affMap v t).1 ≤ r
  rw [dist_pi_le_iff hr]
  intro j
  have h1 : ∀ a : Fin (k + 1), |(affMap v s).1 j - (v a).1 j| ≤ r := by
    intro a
    calc |(affMap v s).1 j - (v a).1 j|
        = |(∑ i : Fin (k + 1), s.1 i * (v i).1 j) - (∑ i : Fin (k + 1), s.1 i) * (v a).1 j| := by
          rw [s.2.2, one_mul]; rfl
      _ = |∑ i : Fin (k + 1), s.1 i * ((v i).1 j - (v a).1 j)| := by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
      _ ≤ ∑ i : Fin (k + 1), |s.1 i * ((v i).1 j - (v a).1 j)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin (k + 1), s.1 i * |(v i).1 j - (v a).1 j| := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [abs_mul, abs_of_nonneg (s.2.1 i)]
      _ ≤ ∑ i : Fin (k + 1), s.1 i * r := by
          refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (s.2.1 i)
          exact (dist_le_pi_dist (v i).1 (v a).1 j).trans (hv i a)
      _ = r := by rw [← Finset.sum_mul, s.2.2, one_mul]
  calc dist ((affMap v s).1 j) ((affMap v t).1 j)
      = |(affMap v s).1 j - (affMap v t).1 j| := Real.dist_eq _ _
    _ = |(∑ a : Fin (k + 1), t.1 a) * (affMap v s).1 j -
          ∑ a : Fin (k + 1), t.1 a * (v a).1 j| := by
        rw [t.2.2, one_mul]; rfl
    _ = |∑ a : Fin (k + 1), t.1 a * ((affMap v s).1 j - (v a).1 j)| := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl fun a _ => ?_
        ring
    _ ≤ ∑ a : Fin (k + 1), |t.1 a * ((affMap v s).1 j - (v a).1 j)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ a : Fin (k + 1), t.1 a * |(affMap v s).1 j - (v a).1 j| := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [abs_mul, abs_of_nonneg (t.2.1 a)]
    _ ≤ ∑ a : Fin (k + 1), t.1 a * r :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h1 a) (t.2.1 a)
    _ = r := by rw [← Finset.sum_mul, t.2.2, one_mul]

/-- Distance from the barycenter of `v : AffSimplex m k` to any vertex `v a` is at most
`(k / (k + 1)) * r` whenever `affMeshLe v r`! -/
private theorem dist_affBarycenter_vertex_le {m k : ℕ} {v : AffSimplex m k} {r : ℝ}
    (hr : 0 ≤ r) (hv : affMeshLe v r) (a : Fin (k + 1)) :
    dist (affBarycenter v) (v a) ≤ ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) * r := by
  have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hnonneg : 0 ≤ ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) * r :=
    mul_nonneg (div_nonneg (Nat.cast_nonneg k) hpos.le) hr
  change dist (affBarycenter v).1 (v a).1 ≤ _
  rw [dist_pi_le_iff hnonneg]
  intro j
  rw [Real.dist_eq]
  change |(∑ i : Fin (k + 1), (v i).1 j) / ((k + 1 : ℕ) : ℝ) - (v a).1 j| ≤ _
  have hrewrite : (∑ i : Fin (k + 1), (v i).1 j) / ((k + 1 : ℕ) : ℝ) - (v a).1 j =
      (∑ i ∈ Finset.univ.erase a, ((v i).1 j - (v a).1 j)) / ((k + 1 : ℕ) : ℝ) := by
    rw [div_sub' hpos.ne']
    congr 1
    have hcard : (((k + 1 : ℕ) : ℝ) * (v a).1 j) = ∑ _i : Fin (k + 1), (v a).1 j := by
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    rw [hcard, ← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
    ring
  rw [hrewrite, abs_div, abs_of_pos hpos]
  calc (|∑ i ∈ Finset.univ.erase a, ((v i).1 j - (v a).1 j)|) / ((k + 1 : ℕ) : ℝ)
      ≤ (∑ i ∈ Finset.univ.erase a, |(v i).1 j - (v a).1 j|) / ((k + 1 : ℕ) : ℝ) := by
        gcongr; exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ (∑ _i ∈ Finset.univ.erase a, r) / ((k + 1 : ℕ) : ℝ) := by
        gcongr with i _
        exact (dist_le_pi_dist (v i).1 (v a).1 j).trans (hv i a)
    _ = ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) * r := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_fin,
          Nat.add_sub_cancel, nsmul_eq_mul]
        ring

/-- Every vertex of every simplex in `affSdSimplex v` lies in `range (affMap v)`. -/
private theorem mem_range_affMap_of_mem_affSdSimplex {m : ℕ} :
    ∀ {k : ℕ} (v : AffSimplex m k) {w : AffSimplex m k},
      w ∈ affSdSimplex v → ∀ x : Fin (k + 1), w x ∈ range (affMap v)
  | 0, v, w, hw, x => by
    simp only [affSdSimplex, List.mem_singleton] at hw
    rw [hw]
    exact ⟨stdVertex 0 x, congrFun (affMap_recover_vertices v) x⟩
  | k + 1, v, w, hw, x => by
    have hb : affMap v (affBarycenter (idAffSimplex (k + 1))) = affBarycenter v := by
      have h1 := affBarycenter_affPush v (idAffSimplex (k + 1))
      have hv : affPush (affMap v) (idAffSimplex (k + 1)) = v :=
        funext fun j => congrFun (affMap_recover_vertices v) j
      rw [hv] at h1
      exact h1.symm
    simp only [affSdSimplex, affCone, List.mem_map, List.mem_flatMap, affSimplexBoundary] at hw
    obtain ⟨u, ⟨f, ⟨i, _, rfl⟩, hu⟩, hw_eq⟩ := hw
    rw [← hw_eq]
    refine Fin.cases ?_ (fun y => ?_) x
    · simp only [affConeSimplex, Fin.cons_zero]
      exact ⟨affBarycenter (idAffSimplex (k + 1)), hb⟩
    · simp only [affConeSimplex, Fin.cons_succ]
      obtain ⟨s, hs⟩ := mem_range_affMap_of_mem_affSdSimplex _ hu y
      refine ⟨simplexFace i s, ?_⟩
      rw [← hs, affMap_affFace]
      rfl

/-- **Barycentric subdivision mesh contraction:** if `affMeshLe v r`, then every simplex
`w ∈ affSdSimplex v` satisfies `affMeshLe w ((k / (k + 1)) * r)`! -/
private theorem affMeshLe_of_mem_affSdSimplex {m : ℕ} :
    ∀ {k : ℕ} {v : AffSimplex m k} {r : ℝ} (_hr : 0 ≤ r) (_hv : affMeshLe v r)
      {w : AffSimplex m k} (_hw : w ∈ affSdSimplex v),
      affMeshLe w (((k : ℝ) / ((k + 1 : ℕ) : ℝ)) * r)
  | 0, v, r, _, _, w, hw => by
    simp only [affSdSimplex, List.mem_singleton] at hw
    subst hw
    intro i j
    fin_cases i; fin_cases j
    simp
  | k + 1, v, r, hr, hv, w, hw => by
    simp only [affSdSimplex, affCone, List.mem_map, List.mem_flatMap, affSimplexBoundary] at hw
    obtain ⟨u, ⟨f, ⟨i, _, hf⟩, hu⟩, hw_eq⟩ := hw
    subst hf
    subst hw_eq
    have hface : affMeshLe (affFace i v) r := fun a b => hv (i.succAbove a) (i.succAbove b)
    have hu_mesh : affMeshLe u (((k : ℝ) / ((k + 1 : ℕ) : ℝ)) * r) :=
      affMeshLe_of_mem_affSdSimplex hr hface hu
    have hratio : (k : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      push_cast; nlinarith
    -- Every point `affMap v s` has `dist (affBarycenter v) (affMap v s) ≤ ((k+1)/(k+2)) * r`!
    have hdist_bary : ∀ s : StdSimplex (k + 1),
        dist (affBarycenter v) (affMap v s) ≤ (((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ)) * r := by
      intro s
      have hpos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
      have hnn : 0 ≤ (((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ)) * r :=
        mul_nonneg (div_nonneg (by positivity) hpos.le) hr
      change dist (affBarycenter v).1 (affMap v s).1 ≤ _
      rw [dist_pi_le_iff hnn]
      intro j
      rw [Real.dist_eq]
      calc |(affBarycenter v).1 j - ∑ a : Fin (k + 2), s.1 a * (v a).1 j|
          = |(∑ a : Fin (k + 2), s.1 a) * (affBarycenter v).1 j -
              ∑ a : Fin (k + 2), s.1 a * (v a).1 j| := by
            rw [s.2.2, one_mul]
        _ = |∑ a : Fin (k + 2), s.1 a * ((affBarycenter v).1 j - (v a).1 j)| := by
            rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
            congr 1
            refine Finset.sum_congr rfl fun a _ => ?_
            ring
        _ ≤ ∑ a : Fin (k + 2), |s.1 a * ((affBarycenter v).1 j - (v a).1 j)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ a : Fin (k + 2), s.1 a * |(affBarycenter v).1 j - (v a).1 j| := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [abs_mul, abs_of_nonneg (s.2.1 a)]
        _ ≤ ∑ a : Fin (k + 2), s.1 a * ((((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ)) * r) := by
            refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (s.2.1 a)
            exact (dist_le_pi_dist (affBarycenter v).1 (v a).1 j).trans
              (dist_affBarycenter_vertex_le hr hv a)
        _ = (((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ)) * r := by
            rw [← Finset.sum_mul, s.2.2, one_mul]
    intro x y
    refine Fin.cases ?_ (fun x' => ?_) x
    · refine Fin.cases ?_ (fun y' => ?_) y
      · simp only [affConeSimplex, Fin.cons_zero, dist_self]
        exact mul_nonneg (div_nonneg (by positivity) (by positivity)) hr
      · simp only [affConeSimplex, Fin.cons_zero, Fin.cons_succ]
        obtain ⟨s, hs⟩ := mem_range_affMap_of_mem_affSdSimplex (affFace i v) hu y'
        have hs' : affMap v (simplexFace i s) = u y' := by
          rw [← hs, affMap_affFace]; rfl
        rw [← hs']
        exact hdist_bary (simplexFace i s)
    · refine Fin.cases ?_ (fun y' => ?_) y
      · simp only [affConeSimplex, Fin.cons_zero, Fin.cons_succ]
        rw [dist_comm]
        obtain ⟨s, hs⟩ := mem_range_affMap_of_mem_affSdSimplex (affFace i v) hu x'
        have hs' : affMap v (simplexFace i s) = u x' := by
          rw [← hs, affMap_affFace]; rfl
        rw [← hs']
        exact hdist_bary (simplexFace i s)
      · simp only [affConeSimplex, Fin.cons_succ]
        exact (hu_mesh x' y').trans (mul_le_mul_of_nonneg_right hratio hr)

private theorem affMeshLe_id (m : ℕ) : affMeshLe (idAffSimplex m) 1 := by
  intro i j
  change dist (stdVertex m i).1 (stdVertex m j).1 ≤ 1
  rw [dist_pi_le_iff zero_le_one]
  intro l
  rw [Real.dist_eq]
  change |(if l = i then (1 : ℝ) else 0) - (if l = j then (1 : ℝ) else 0)| ≤ 1
  split_ifs <;> norm_num

private theorem affMeshLe_affSdIter_id (m : ℕ) :
    ∀ (n : ℕ) {w : AffSimplex m m},
      w ∈ affSdIter n [idAffSimplex m] →
      affMeshLe w ((((m : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ n))
  | 0, w, hw => by
    simp only [affSdIter, List.mem_singleton] at hw
    subst hw
    simpa using affMeshLe_id m
  | n + 1, w, hw => by
    simp only [affSdIter, affSd, List.mem_flatMap] at hw
    rcases hw with ⟨u, hu, hw⟩
    have hu_mesh := affMeshLe_affSdIter_id m n hu
    have hr_nn : 0 ≤ (((m : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ n) :=
      pow_nonneg (div_nonneg (Nat.cast_nonneg m) (by positivity)) n
    have hw_mesh := affMeshLe_of_mem_affSdSimplex hr_nn hu_mesh hw
    rwa [pow_succ']

/-! ### Lebesgue number & subdivision depth `m(σ)` -/

/-- Every continuous simplex `σ : C(StdSimplex k, S)` into `{U, W}` admits a Lebesgue number
`n : ℕ` such that every `(x, y)` in `StdSimplex k` at distance `≤ ((k : ℝ) / (k + 1)) ^ n` lies
together in `σ ⁻¹' U` or in `σ ⁻¹' W`! -/
private theorem exists_subdiv_level {S : Type*} [TopologicalSpace S] {k : ℕ}
    (U W : Set S) (hU : IsOpen U) (hW : IsOpen W) (hcov : U ∪ W = univ)
    (σ : C(StdSimplex k, S)) :
    ∃ n : ℕ, ∀ x : StdSimplex k,
      Metric.closedBall x (((k : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ n) ⊆ σ ⁻¹' U ∨
      Metric.closedBall x (((k : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ n) ⊆ σ ⁻¹' W := by
  let c : Bool → Set (StdSimplex k) := fun b => if b then σ ⁻¹' U else σ ⁻¹' W
  have hc_open : ∀ b : Bool, IsOpen (c b) := by
    intro b; cases b
    · exact hW.preimage σ.continuous
    · exact hU.preimage σ.continuous
  have hc_cov : (univ : Set (StdSimplex k)) ⊆ ⋃ b : Bool, c b := by
    intro x _
    have hx : σ x ∈ U ∪ W := by rw [hcov]; trivial
    rw [mem_iUnion]
    rcases hx with hxU | hxW
    · exact ⟨true, hxU⟩
    · exact ⟨false, hxW⟩
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_univ hc_open hc_cov
  have hratio_nn : 0 ≤ (k : ℝ) / ((k + 1 : ℕ) : ℝ) :=
    div_nonneg (Nat.cast_nonneg k) (by positivity)
  have hratio_lt : (k : ℝ) / ((k + 1 : ℕ) : ℝ) < 1 := by
    rw [div_lt_one (by positivity)]; norm_cast; omega
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hδ hratio_lt
  refine ⟨n, fun x => ?_⟩
  obtain ⟨b, hb⟩ := hleb x (mem_univ x)
  have hball : Metric.closedBall x (((k : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ n) ⊆ Metric.ball x δ :=
    Metric.closedBall_subset_ball hn
  cases b
  · exact Or.inr (hball.trans hb)
  · exact Or.inl (hball.trans hb)

/-- `simplexFace i` is a distance-preserving map (`dist (simplexFace i x) (simplexFace i y) = dist x y`
or at least `≤ dist x y`). -/
private theorem dist_simplexFace_le {k : ℕ} (i : Fin (k + 2)) (x y : StdSimplex k) :
    dist (simplexFace i x) (simplexFace i y) ≤ dist x y := by
  change dist (simplexFace i x).1 (simplexFace i y).1 ≤ dist x.1 y.1
  rw [dist_pi_le_iff dist_nonneg]
  intro j
  by_cases hj : j = i
  · subst hj
    simp only [simplexFace, Fin.insertNth_apply_same, dist_self]
    exact dist_nonneg
  · obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hj
    simp only [simplexFace, Fin.insertNth_apply_succAbove]
    exact dist_le_pi_dist x.1 y.1 j'

/-! ### Theorem 3: Open-cover cup-product lemma -/

/-- Helper lemma: a cocycle of degree `d + 1` that vanishes on every `(d + 1)`-simplex landing in
`U` or in `W` (where `U, W` are open sets with `U ∪ W = univ`) is a coboundary. -/
private theorem isCoboundary_of_vanish_on_open_cover {S : Type*} [TopologicalSpace S]
    {d : ℕ} (U W : Set S) (hU : IsOpen U) (hW : IsOpen W) (hcov : U ∪ W = univ)
    (z : SingularCochain S (d + 1)) (hz : IsCocycle z)
    (hvan : ∀ σ : C(StdSimplex (d + 1), S),
      (range σ ⊆ U ∨ range σ ⊆ W) → z σ = 0) :
    IsCoboundary z := by
  classical
  -- Predicate `SmallEnough k σ n`: closed balls of radius `(k / (k + 1))^n` lie in `σ⁻¹ U` or `σ⁻¹ W`.
  let SmallEnough : ∀ {k : ℕ}, C(StdSimplex k, S) → ℕ → Prop := fun {k} σ n =>
    ∀ x : StdSimplex k,
      Metric.closedBall x (((k : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ n) ⊆ σ ⁻¹' U ∨
      Metric.closedBall x (((k : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ n) ⊆ σ ⁻¹' W
  have hEx : ∀ {k : ℕ} (σ : C(StdSimplex k, S)), ∃ n, SmallEnough σ n :=
    fun σ => exists_subdiv_level U W hU hW hcov σ
  let mLevel : ∀ {k : ℕ}, C(StdSimplex k, S) → ℕ := fun σ => Nat.find (hEx σ)
  have hm_spec : ∀ {k : ℕ} (σ : C(StdSimplex k, S)), SmallEnough σ (mLevel σ) :=
    fun σ => Nat.find_spec (hEx σ)
  -- Key monotonicity: `mLevel (σ.comp (simplexFace i)) ≤ mLevel σ`!
  have hm_face_le : ∀ {k : ℕ} (σ : C(StdSimplex (k + 1), S)) (i : Fin (k + 2)),
      mLevel (σ.comp ⟨simplexFace i, continuous_simplexFace i⟩) ≤ mLevel σ := by
    intro k σ i
    apply Nat.find_min'
    intro x
    have hratio : (k : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      push_cast; nlinarith
    have hpow : (((k : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ mLevel σ) ≤
        ((((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ)) ^ mLevel σ) :=
      pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg k) (by positivity)) hratio (mLevel σ)
    rcases hm_spec σ (simplexFace i x) with hU_sub | hW_sub
    · left
      intro y hy
      apply hU_sub
      rw [Metric.mem_closedBall] at hy ⊢
      exact (dist_simplexFace_le i y x).trans (hy.trans hpow)
    · right
      intro y hy
      apply hW_sub
      rw [Metric.mem_closedBall] at hy ⊢
      exact (dist_simplexFace_le i y x).trans (hy.trans hpow)
  -- Define Hatcher's homotopy operator `D_k(n) : AffChain k (k + 1)` on the standard simplex:
  -- `D_k(n) = ∑_{j < n} T_k (sd^j [id_k])`!
  let DChain : ∀ (k n : ℕ), AffChain k (k + 1) := fun k n =>
    (List.range n).flatMap (fun j => affT (affSdIter j [idAffSimplex k]))
  -- Telescoping identity for `DChain`:
  -- For any `(d + 1)`-cochain `c` and `τ : C(StdSimplex d, S)`, wait: `DChain d n` has simplices of degree `d + 1`!
  -- And for `σ : C(StdSimplex (d + 1), S)`, `DChain (d + 1) n` has simplices of degree `d + 2`!
  -- Let's prove the telescoping identity for `DChain (k + 1) n`:
  have hD_telescope : ∀ {k : ℕ} (c : SingularCochain S (k + 1)) (τ : C(StdSimplex (k + 1), S))
      (n : ℕ),
      evalAffChain c τ (affBoundary (DChain (k + 1) n)) +
        (∑ j ∈ Finset.range n,
          evalAffChain c τ (affT (affBoundary (affSdIter j [idAffSimplex (k + 1)])))) =
      c τ + evalAffChain c τ (affSdIter n [idAffSimplex (k + 1)]) := by
    intro k c τ n
    induction n with
    | zero =>
      simp only [DChain, List.range_zero, List.flatMap_nil, affBoundary, evalAffChain_nil,
        Finset.range_zero, Finset.sum_empty, add_zero, affSdIter, evalAffChain_cons, affMap_id,
        ContinuousMap.comp_id, zmod2_add_self]
    | succ n ih =>
      have hD_succ : DChain (k + 1) (n + 1) =
          DChain (k + 1) n ++ affT (affSdIter n [idAffSimplex (k + 1)]) := by
        simp [DChain, List.range_succ]
      have hbd_succ : affBoundary (DChain (k + 1) (n + 1)) =
          affBoundary (DChain (k + 1) n) ++ affBoundary (affT (affSdIter n [idAffSimplex (k + 1)])) := by
        rw [hD_succ, affBoundary, List.flatMap_append]; rfl
      rw [hbd_succ, evalAffChain_append, Finset.sum_range_succ]
      have hstep := evalAffChain_homotopy_chain c τ (affSdIter n [idAffSimplex (k + 1)])
      have hsd_step : affSd (affSdIter n [idAffSimplex (k + 1)]) =
          affSdIter (n + 1) [idAffSimplex (k + 1)] := rfl
      rw [hsd_step] at hstep
      calc (evalAffChain c τ (affBoundary (DChain (k + 1) n)) +
            evalAffChain c τ (affBoundary (affT (affSdIter n [idAffSimplex (k + 1)])))) +
          ((∑ j ∈ Finset.range n,
              evalAffChain c τ (affT (affBoundary (affSdIter j [idAffSimplex (k + 1)])))) +
            evalAffChain c τ (affT (affBoundary (affSdIter n [idAffSimplex (k + 1)]))))
          = (evalAffChain c τ (affBoundary (DChain (k + 1) n)) +
              ∑ j ∈ Finset.range n,
                evalAffChain c τ (affT (affBoundary (affSdIter j [idAffSimplex (k + 1)])))) +
            (evalAffChain c τ (affBoundary (affT (affSdIter n [idAffSimplex (k + 1)]))) +
              evalAffChain c τ (affT (affBoundary (affSdIter n [idAffSimplex (k + 1)])))) := by
            abel
        _ = (c τ + evalAffChain c τ (affSdIter n [idAffSimplex (k + 1)])) +
            (evalAffChain c τ (affSdIter n [idAffSimplex (k + 1)]) +
              evalAffChain c τ (affSdIter (n + 1) [idAffSimplex (k + 1)])) := by
            rw [ih, hstep]
        _ = c τ + evalAffChain c τ (affSdIter (n + 1) [idAffSimplex (k + 1)]) := by
            set u1 := c τ
            set u2 := evalAffChain c τ (affSdIter n [idAffSimplex (k + 1)])
            set u3 := evalAffChain c τ (affSdIter (n + 1) [idAffSimplex (k + 1)])
            have hcanc : (u1 + u2) + (u2 + u3) = u1 + (u2 + u2) + u3 := by abel
            rw [hcanc, zmod2_add_self, add_zero]
  -- Also check that `affT (affBoundary (affSdIter j [id_{d+1}]))` equals the sum over faces `i` of
  -- `(affT (affSdIter j [id_d])).map (affPush (simplexFace i))` on cochain evaluations!
  have hT_bd_sdIter : ∀ (σ : C(StdSimplex (d + 1), S)) (j : ℕ),
      evalAffChain z σ (affT (affBoundary (affSdIter j [idAffSimplex (d + 1)]))) =
        ∑ i : Fin (d + 2),
          evalAffChain z (σ.comp ⟨simplexFace i, continuous_simplexFace i⟩)
            (affT (affSdIter j [idAffSimplex d])) := by
    intro σ j
    -- First commute `affBoundary` past `affSdIter j` on any `φ : AffSimplex (d + 1) d → ZMod 2`:
    have hcomm : ∀ (n : ℕ) (φ : AffSimplex (d + 1) d → ZMod 2) (α : AffChain (d + 1) (d + 1)),
        evalAffFun φ (affBoundary (affSdIter n α)) =
          evalAffFun φ (affSdIter n (affBoundary α)) := by
      intro n
      induction n with
      | zero => intros; rfl
      | succ n ih =>
        intro φ α
        change evalAffFun φ (affBoundary (affSd (affSdIter n α))) =
          evalAffFun φ (affSd (affSdIter n (affBoundary α)))
        rw [evalAffFun_eq_funCochain φ, evalAffChain_boundary_sd, evalAffChain_sd_eq, ih,
          ← evalAffChain_sd_eq, ← evalAffFun_eq_funCochain]
    rw [evalAffChain_T_eq z σ, hcomm, ← evalAffChain_T_eq z σ]
    -- Now `affBoundary [idAffSimplex (d + 1)] = (List.finRange (d + 2)).map (fun i => affFace i (idAffSimplex (d + 1)))`!
    have hbd_id : affBoundary [idAffSimplex (d + 1)] =
        (List.finRange (d + 2)).map (fun i =>
          affPush (affMap (affFace i (idAffSimplex (d + 1)))) (idAffSimplex d)) := by
      simp only [affBoundary, List.flatMap_singleton, affSimplexBoundary]
      congr 1; funext i
      exact (affMap_recover_vertices (affFace i (idAffSimplex (d + 1)))).symm
    rw [hbd_id]
    -- Split over `i ∈ List.finRange (d + 2)`:
    have hsd_sum : affT (affSdIter j ((List.finRange (d + 2)).map (fun i =>
        affPush (affMap (affFace i (idAffSimplex (d + 1)))) (idAffSimplex d)))) =
        (List.finRange (d + 2)).flatMap (fun i =>
          (affT (affSdIter j [idAffSimplex d])).map
            (affPush (affMap (affFace i (idAffSimplex (d + 1)))))) := by
      have hlin : ∀ (n : ℕ) (l : List (Fin (d + 2))) (f : Fin (d + 2) → AffSimplex (d + 1) d),
          affSdIter n (l.map f) = l.flatMap (fun a => affSdIter n [f a]) := by
        intro n
        induction n with
        | zero =>
          intro l f
          induction l with
          | nil => rfl
          | cons a tl ih0 => exact congrArg (List.cons (f a)) ih0
        | succ n ih =>
          intro l f
          change affSd (affSdIter n (l.map f)) = l.flatMap (fun a => affSd (affSdIter n [f a]))
          rw [ih, affSd, list_flatMap_comp]
          rfl
      rw [hlin, affT, list_flatMap_comp]
      congr 1; funext i
      have h1 : [affPush (affMap (affFace i (idAffSimplex (d + 1)))) (idAffSimplex d)] =
          ([idAffSimplex d]).map (affPush (affMap (affFace i (idAffSimplex (d + 1))))) := rfl
      rw [h1, affSdIter_map_affPush, ← affT_map_affPush]
      rfl
    rw [hsd_sum, evalAffChain_flatMap, list_map_finRange_eq_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [evalAffChain_map_affPush, ← simplexFace_eq_affMap]
  -- Check that `z` vanishes on every simplex of `affSdIter n [id_{d+1}]` whenever `n ≥ mLevel σ`,
  -- AND also vanishes on `(affT (affSdIter j [id_d]))` along `σ ∘ simplexFace i` whenever `j ≥ mLevel (σ ∘ simplexFace i)`!
  have hvan_sdIter : ∀ (σ : C(StdSimplex (d + 1), S)),
      evalAffChain z σ (affSdIter (mLevel σ) [idAffSimplex (d + 1)]) = 0 := by
    intro σ
    rw [evalAffChain]
    apply List.sum_eq_zero
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨w, hw, hxw⟩ := hx
    rw [← hxw]
    apply hvan (σ.comp (affMap w))
    have hw_mesh := affMeshLe_affSdIter_id (d + 1) (mLevel σ) hw
    have hr_nn : 0 ≤ ((((d + 1 : ℕ) : ℝ) / ((d + 2 : ℕ) : ℝ)) ^ mLevel σ) :=
      pow_nonneg (div_nonneg (by positivity) (by positivity)) _
    rcases hm_spec σ (w 0) with hU_sub | hW_sub
    · left
      rintro _ ⟨t, rfl⟩
      apply hU_sub
      rw [Metric.mem_closedBall]
      have h0 : w 0 = affMap w (stdVertex (d + 1) 0) :=
        (congrFun (affMap_recover_vertices w) 0).symm
      rw [h0]
      exact dist_affMap_le_of_affMeshLe hr_nn hw_mesh t (stdVertex (d + 1) 0)
    · right
      rintro _ ⟨t, rfl⟩
      apply hW_sub
      rw [Metric.mem_closedBall]
      have h0 : w 0 = affMap w (stdVertex (d + 1) 0) :=
        (congrFun (affMap_recover_vertices w) 0).symm
      rw [h0]
      exact dist_affMap_le_of_affMeshLe hr_nn hw_mesh t (stdVertex (d + 1) 0)
  -- Also every vertex of `affTSimplex u` lies in `range (affMap u)`!
  have hmem_range_T : ∀ {m k : ℕ} (u : AffSimplex m k) {w : AffSimplex m (k + 1)},
      w ∈ affTSimplex u → ∀ x : Fin (k + 2), w x ∈ range (affMap u) := by
    intro m k
    induction k with
    | zero =>
      intro u w hw _
      simp [affTSimplex] at hw
    | succ k ih =>
      intro u w hw x
      have hb : affMap u (affBarycenter (idAffSimplex (k + 1))) = affBarycenter u := by
        have h1 := affBarycenter_affPush u (idAffSimplex (k + 1))
        have hu : affPush (affMap u) (idAffSimplex (k + 1)) = u :=
          funext fun j => congrFun (affMap_recover_vertices u) j
        rw [hu] at h1
        exact h1.symm
      have hrec : ∀ y : Fin (k + 2), affMap u (stdVertex (k + 1) y) = u y :=
        fun y => congrFun (affMap_recover_vertices u) y
      simp only [affTSimplex, affCone, List.mem_map] at hw
      obtain ⟨w', hw', hw_eq⟩ := hw
      rw [← hw_eq]
      refine Fin.cases ?_ (fun y => ?_) x
      · simp only [affConeSimplex, Fin.cons_zero]
        exact ⟨affBarycenter (idAffSimplex (k + 1)), hb⟩
      · simp only [affConeSimplex, Fin.cons_succ]
        simp only [List.mem_cons, List.mem_append, List.mem_flatMap, affSimplexBoundary,
          List.mem_map] at hw'
        rcases hw' with h_eq | hsd | ⟨u', ⟨i, _, rfl⟩, hT⟩
        · rw [h_eq]; exact ⟨stdVertex (k + 1) y, hrec y⟩
        · exact mem_range_affMap_of_mem_affSdSimplex _ hsd y
        · obtain ⟨s, hs⟩ := ih _ hT y
          refine ⟨simplexFace i s, ?_⟩
          rw [← hs, affMap_affFace]; rfl
  have hvan_T_face : ∀ (τ : C(StdSimplex d, S)) {j : ℕ} (hj : mLevel τ ≤ j),
      evalAffChain z τ (affT (affSdIter j [idAffSimplex d])) = 0 := by
    intro τ j hj
    rw [affT, evalAffChain_flatMap]
    apply List.sum_eq_zero
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨u, hu, hxu⟩ := hx
    rw [← hxu, evalAffChain]
    apply List.sum_eq_zero
    intro y hy
    rw [List.mem_map] at hy
    obtain ⟨w, hw, hyw⟩ := hy
    rw [← hyw]
    apply hvan (τ.comp (affMap w))
    -- Every point `affMap w t` is a convex combination of `w l`, each of which is `affMap u s_l`,
    -- hence `affMap w t ∈ range (affMap u)` by convexity of `StdSimplex d` and affinity of `affMap u`!
    have hw_in_u : ∀ t : StdSimplex (d + 1), affMap w t ∈ range (affMap u) := by
      intro t
      have hverts : ∀ l : Fin (d + 2), ∃ s : StdSimplex d, affMap u s = w l :=
        fun l => hmem_range_T u hw l
      choose s hs using hverts
      -- `affPush (affMap u) s = w`, so `affMap w t = affMap u (affMap s t)`!
      have hpush : affPush (affMap u) s = w := funext hs
      refine ⟨affMap s t, ?_⟩
      rw [← hpush, affMap_affPush]
      rfl
    have hu_mesh := affMeshLe_affSdIter_id d j hu
    have hr_j_nn : 0 ≤ (((d : ℝ) / ((d + 1 : ℕ) : ℝ)) ^ j) :=
      pow_nonneg (div_nonneg (Nat.cast_nonneg d) (by positivity)) j
    have hpow_le : (((d : ℝ) / ((d + 1 : ℕ) : ℝ)) ^ j) ≤
        (((d : ℝ) / ((d + 1 : ℕ) : ℝ)) ^ mLevel τ) :=
      pow_le_pow_of_le_one (div_nonneg (Nat.cast_nonneg d) (by positivity))
        (div_le_one_of_le₀ (by norm_cast; omega) (by positivity)) hj
    rcases hm_spec τ (u 0) with hU_sub | hW_sub
    · left
      rintro _ ⟨t, rfl⟩
      obtain ⟨s, hs⟩ := hw_in_u t
      change τ (affMap w t) ∈ U
      rw [← hs]
      apply hU_sub
      rw [Metric.mem_closedBall]
      have h0 : u 0 = affMap u (stdVertex d 0) :=
        (congrFun (affMap_recover_vertices u) 0).symm
      rw [h0]
      exact (dist_affMap_le_of_affMeshLe hr_j_nn hu_mesh s (stdVertex d 0)).trans hpow_le
    · right
      rintro _ ⟨t, rfl⟩
      obtain ⟨s, hs⟩ := hw_in_u t
      change τ (affMap w t) ∈ W
      rw [← hs]
      apply hW_sub
      rw [Metric.mem_closedBall]
      have h0 : u 0 = affMap u (stdVertex d 0) :=
        (congrFun (affMap_recover_vertices u) 0).symm
      rw [h0]
      exact (dist_affMap_le_of_affMeshLe hr_j_nn hu_mesh s (stdVertex d 0)).trans hpow_le
  -- Now define the primitive `b : SingularCochain S d`!
  let b : SingularCochain S d := fun τ =>
    evalAffChain z τ (DChain d (mLevel τ))
  refine ⟨b, ?_⟩
  funext σ
  -- Evaluate `coboundary b σ`:
  have hcob_b : coboundary b σ =
      ∑ i : Fin (d + 2), ∑ j ∈ Finset.range (mLevel σ),
        evalAffChain z (σ.comp ⟨simplexFace i, continuous_simplexFace i⟩)
          (affT (affSdIter j [idAffSimplex d])) := by
    change (∑ i : Fin (d + 2), b (σ.comp ⟨simplexFace i, continuous_simplexFace i⟩)) = _
    refine Finset.sum_congr rfl fun i _ => ?_
    let τ := σ.comp ⟨simplexFace i, continuous_simplexFace i⟩
    have hb_eq : b τ = ∑ j ∈ Finset.range (mLevel τ),
        evalAffChain z τ (affT (affSdIter j [idAffSimplex d])) := by
      simp only [b, DChain, evalAffChain_flatMap]
      have hlist : ∀ n : ℕ,
          ((List.range n).map (fun j => evalAffChain z τ (affT (affSdIter j [idAffSimplex d])))).sum =
          ∑ j ∈ Finset.range n, evalAffChain z τ (affT (affSdIter j [idAffSimplex d])) := by
        intro n
        induction n with
        | zero => simp
        | succ n ih => simp [List.range_succ, List.sum_append, Finset.sum_range_succ, ih]
      exact hlist (mLevel τ)
    rw [hb_eq]
    refine Finset.sum_subset (Finset.range_mono (hm_face_le σ i)) ?_
    intro j _ hnot
    rw [Finset.mem_range, not_lt] at hnot
    exact hvan_T_face τ hnot
  rw [hcob_b, Finset.sum_comm]
  have hsum_faces : (∑ j ∈ Finset.range (mLevel σ), ∑ i : Fin (d + 2),
      evalAffChain z (σ.comp ⟨simplexFace i, continuous_simplexFace i⟩)
        (affT (affSdIter j [idAffSimplex d]))) =
      ∑ j ∈ Finset.range (mLevel σ),
        evalAffChain z σ (affT (affBoundary (affSdIter j [idAffSimplex (d + 1)]))) :=
    Finset.sum_congr rfl fun j _ => (hT_bd_sdIter σ j).symm
  rw [hsum_faces]
  -- Apply `hD_telescope z σ (mLevel σ)`!
  have htele := hD_telescope z σ (mLevel σ)
  have hbd_zero : evalAffChain z σ (affBoundary (DChain (d + 1) (mLevel σ))) = 0 := by
    rw [evalAffChain_boundary, hz]
    have h0list : ∀ l : AffChain (d + 1) (d + 2),
        evalAffChain (0 : SingularCochain S (d + 2)) σ l = 0 := by
      intro l
      induction l with
      | nil => rfl
      | cons _ tl ih =>
        rw [evalAffChain_cons, ih]
        rfl
    exact h0list (DChain (d + 1) (mLevel σ))
  rw [hbd_zero, zero_add, hvan_sdIter σ, add_zero] at htele
  exact htele

/-- **Open-cover cup-product lemma (Lusternik–Schnirelmann):** if `U, W ⊆ S` are open with
`U ∪ W = univ`, `c₁` is a `p`-cocycle (`p ≥ 1`) restricting to a coboundary on `U`, and `c₂` is a
`q`-cocycle (`q ≥ 1`) restricting to a coboundary on `W`, then `cochainCup c₁ c₂` is a coboundary
on `S`. -/
theorem isCoboundary_cochainCup_of_open_cover {S : Type*} [TopologicalSpace S]
    {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (U W : Set S) (hU : IsOpen U) (hW : IsOpen W) (hcov : U ∪ W = univ)
    (c₁ : SingularCochain S p) (hc₁ : IsCocycle c₁)
    (c₂ : SingularCochain S q) (hc₂ : IsCocycle c₂)
    (h1 : IsCoboundary (cochainPullback (⟨Subtype.val, continuous_subtype_val⟩ : C(U, S)) c₁))
    (h2 : IsCoboundary (cochainPullback (⟨Subtype.val, continuous_subtype_val⟩ : C(W, S)) c₂)) :
    IsCoboundary (cochainCup c₁ c₂) := by
  obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  obtain ⟨b₁, hb₁⟩ := h1
  obtain ⟨b₂, hb₂⟩ := h2
  classical
  let B₁ : SingularCochain S p' := fun τ =>
    if h : range τ ⊆ U then
      b₁ ⟨fun t => ⟨τ t, h (mem_range_self t)⟩, τ.continuous.subtype_mk _⟩
    else 0
  let B₂ : SingularCochain S q' := fun τ =>
    if h : range τ ⊆ W then
      b₂ ⟨fun t => ⟨τ t, h (mem_range_self t)⟩, τ.continuous.subtype_mk _⟩
    else 0
  let c₁' : SingularCochain S (p' + 1) := c₁ + coboundary B₁
  let c₂' : SingularCochain S (q' + 1) := c₂ + coboundary B₂
  have hB₁_cob : IsCoboundary (coboundary B₁) := ⟨B₁, rfl⟩
  have hB₂_cob : IsCoboundary (coboundary B₂) := ⟨B₂, rfl⟩
  have hc₁' : IsCocycle c₁' := isCocycle_add hc₁ (coboundary_coboundary B₁)
  have hc₂' : IsCocycle c₂' := isCocycle_add hc₂ (coboundary_coboundary B₂)
  have hc₁'_van : ∀ α : C(StdSimplex (p' + 1), S), range α ⊆ U → c₁' α = 0 := by
    intro α hα
    let α' : C(StdSimplex (p' + 1), U) :=
      ⟨fun t => ⟨α t, hα (mem_range_self t)⟩, α.continuous.subtype_mk _⟩
    have hface : ∀ i : Fin (p' + 2),
        B₁ (α.comp ⟨simplexFace i, continuous_simplexFace i⟩) =
          b₁ (α'.comp ⟨simplexFace i, continuous_simplexFace i⟩) := by
      intro i
      have hi : range (α.comp ⟨simplexFace i, continuous_simplexFace i⟩) ⊆ U := by
        rintro _ ⟨t, rfl⟩; exact hα (mem_range_self _)
      simp only [B₁, dite_eq_left hi]
      rfl
    have hcob : coboundary B₁ α = c₁ α := by
      calc coboundary B₁ α
          = ∑ i : Fin (p' + 2), B₁ (α.comp ⟨simplexFace i, continuous_simplexFace i⟩) := rfl
        _ = ∑ i : Fin (p' + 2), b₁ (α'.comp ⟨simplexFace i, continuous_simplexFace i⟩) :=
            Finset.sum_congr rfl fun i _ => hface i
        _ = coboundary b₁ α' := rfl
        _ = cochainPullback (⟨Subtype.val, continuous_subtype_val⟩ : C(U, S)) c₁ α' :=
            congrFun hb₁ α'
        _ = c₁ α := rfl
    show c₁ α + coboundary B₁ α = 0
    rw [hcob]
    exact zmod2_add_self (c₁ α)
  have hc₂'_van : ∀ β : C(StdSimplex (q' + 1), S), range β ⊆ W → c₂' β = 0 := by
    intro β hβ
    let β' : C(StdSimplex (q' + 1), W) :=
      ⟨fun t => ⟨β t, hβ (mem_range_self t)⟩, β.continuous.subtype_mk _⟩
    have hface : ∀ i : Fin (q' + 2),
        B₂ (β.comp ⟨simplexFace i, continuous_simplexFace i⟩) =
          b₂ (β'.comp ⟨simplexFace i, continuous_simplexFace i⟩) := by
      intro i
      have hi : range (β.comp ⟨simplexFace i, continuous_simplexFace i⟩) ⊆ W := by
        rintro _ ⟨t, rfl⟩; exact hβ (mem_range_self _)
      simp only [B₂, dite_eq_left hi]
      rfl
    have hcob : coboundary B₂ β = c₂ β := by
      calc coboundary B₂ β
          = ∑ i : Fin (q' + 2), B₂ (β.comp ⟨simplexFace i, continuous_simplexFace i⟩) := rfl
        _ = ∑ i : Fin (q' + 2), b₂ (β'.comp ⟨simplexFace i, continuous_simplexFace i⟩) :=
            Finset.sum_congr rfl fun i _ => hface i
        _ = coboundary b₂ β' := rfl
        _ = cochainPullback (⟨Subtype.val, continuous_subtype_val⟩ : C(W, S)) c₂ β' :=
            congrFun hb₂ β'
        _ = c₂ β := rfl
    show c₂ β + coboundary B₂ β = 0
    rw [hcob]
    exact zmod2_add_self (c₂ β)
  let z : SingularCochain S ((p' + 1) + (q' + 1)) := cochainCup c₁' c₂'
  have hz_coc : IsCocycle z := isCocycle_cup hc₁' hc₂'
  have hz_van : ∀ σ : C(StdSimplex ((p' + 1) + (q' + 1)), S),
      (range σ ⊆ U ∨ range σ ⊆ W) → z σ = 0 := by
    intro σ hσ
    rcases hσ with hσU | hσW
    · have hf : range (σ.comp ⟨simplexFront (p' + 1) (q' + 1),
          continuous_simplexFront (p' + 1) (q' + 1)⟩) ⊆ U := by
        rintro _ ⟨t, rfl⟩; exact hσU (mem_range_self _)
      simp only [z, cochainCup, hc₁'_van _ hf, zero_mul]
    · have hb : range (σ.comp ⟨simplexBack (p' + 1) (q' + 1),
          continuous_simplexBack (p' + 1) (q' + 1)⟩) ⊆ W := by
        rintro _ ⟨t, rfl⟩; exact hσW (mem_range_self _)
      simp only [z, cochainCup, hc₂'_van _ hb, mul_zero]
  have hd_eq : (p' + 1) + (q' + 1) = (p' + q' + 1) + 1 := by omega
  have hz_cob : IsCoboundary z := by
    have hz_cast_coc : IsCocycle (hd_eq ▸ z) := isCocycle_cast hd_eq hz_coc
    have hz_cast_cob : IsCoboundary (hd_eq ▸ z) := by
      refine isCoboundary_of_vanish_on_open_cover U W hU hW hcov (hd_eq ▸ z) hz_cast_coc ?_
      intro σ hσ
      have hcast_app : (hd_eq ▸ z) σ = z (σ.comp (simplexCast hd_eq)) :=
        cochainCast_apply hd_eq z σ
      rw [hcast_app]
      apply hz_van
      rcases hσ with hσU | hσW
      · left; rintro _ ⟨t, rfl⟩; exact hσU (mem_range_self _)
      · right; rintro _ ⟨t, rfl⟩; exact hσW (mem_range_self _)
    have hback := isCoboundary_cast hd_eq.symm hz_cast_cob
    rwa [cochain_cast_symm hd_eq z] at hback
  have hcup_decomp : cochainCup c₁ c₂ =
      z + cochainCup (coboundary B₁) c₂' + cochainCup c₁ (coboundary B₂) := by
    funext σ
    change c₁ (σ.comp ⟨simplexFront (p' + 1) (q' + 1),
        continuous_simplexFront (p' + 1) (q' + 1)⟩) *
      c₂ (σ.comp ⟨simplexBack (p' + 1) (q' + 1),
        continuous_simplexBack (p' + 1) (q' + 1)⟩) =
      (c₁ (σ.comp ⟨simplexFront (p' + 1) (q' + 1),
          continuous_simplexFront (p' + 1) (q' + 1)⟩) +
        coboundary B₁ (σ.comp ⟨simplexFront (p' + 1) (q' + 1),
          continuous_simplexFront (p' + 1) (q' + 1)⟩)) *
      (c₂ (σ.comp ⟨simplexBack (p' + 1) (q' + 1),
          continuous_simplexBack (p' + 1) (q' + 1)⟩) +
        coboundary B₂ (σ.comp ⟨simplexBack (p' + 1) (q' + 1),
          continuous_simplexBack (p' + 1) (q' + 1)⟩)) +
      coboundary B₁ (σ.comp ⟨simplexFront (p' + 1) (q' + 1),
        continuous_simplexFront (p' + 1) (q' + 1)⟩) *
      (c₂ (σ.comp ⟨simplexBack (p' + 1) (q' + 1),
          continuous_simplexBack (p' + 1) (q' + 1)⟩) +
        coboundary B₂ (σ.comp ⟨simplexBack (p' + 1) (q' + 1),
          continuous_simplexBack (p' + 1) (q' + 1)⟩)) +
      c₁ (σ.comp ⟨simplexFront (p' + 1) (q' + 1),
        continuous_simplexFront (p' + 1) (q' + 1)⟩) *
      coboundary B₂ (σ.comp ⟨simplexBack (p' + 1) (q' + 1),
        continuous_simplexBack (p' + 1) (q' + 1)⟩)
    exact zmod2_cup_decomp _ _ _ _
  rw [hcup_decomp]
  exact isCoboundary_add'
    (isCoboundary_add' hz_cob (isCoboundary_cup_left hB₁_cob hc₂'))
    (isCoboundary_cup_right hc₁ hB₂_cob)

/-! ### Theorem 4: Cubical Lusternik–Schnirelmann lemma -/

/-- **Cubical Lusternik–Schnirelmann lemma:** if `X.cells = Y.cells ∪ Z.cells`, `d ≥ 1`, `p ≥ 1`,
`c` is a `d`-cocycle on `X.carrier` whose restriction to `Y.carrier` is a coboundary and whose
`p`-th cup power restricts to a coboundary on `Z.carrier`, then `cochainCupPow c (p + 1)` is a
coboundary on `X.carrier`. -/
theorem isCoboundary_cupPow_succ_of_cubical_union {N L d p : ℕ}
    (X Y Z : CubicalComplex N L) (hYZ : X.cells = Y.cells ∪ Z.cells)
    (hd : 1 ≤ d) (hp : 1 ≤ p)
    (c : SingularCochain X.carrier d) (hc : IsCocycle c)
    (hY_sub : Y.carrier ⊆ X.carrier) (hZ_sub : Z.carrier ⊆ X.carrier)
    (hY : IsCoboundary (cochainPullback
      (⟨fun x => ⟨x.1, hY_sub x.2⟩, continuous_subtype_val.subtype_mk fun x => hY_sub x.2⟩ :
        C(Y.carrier, X.carrier)) c))
    (hZ : IsCoboundary (cochainPullback
      (⟨fun x => ⟨x.1, hZ_sub x.2⟩, continuous_subtype_val.subtype_mk fun x => hZ_sub x.2⟩ :
        C(Z.carrier, X.carrier)) (cochainCupPow c p))) :
    IsCoboundary (cochainCupPow c (p + 1)) := by
  have hY_cells : Y.cells ⊆ X.cells := by rw [hYZ]; exact Finset.subset_union_left
  have hZ_cells : Z.cells ⊆ X.cells := by rw [hYZ]; exact Finset.subset_union_right
  obtain ⟨UY, hUY_open, hUY_mem, rY, HY, hHY0, hHY1⟩ :=
    exists_open_retract_cubicalSubcomplex X Y hY_cells
  obtain ⟨UZ, hUZ_open, hUZ_mem, rZ, HZ, hHZ0, hHZ1⟩ :=
    exists_open_retract_cubicalSubcomplex X Z hZ_cells
  have hcov : UY ∪ UZ = univ := by
    ext x
    simp only [mem_union, mem_univ, iff_true]
    obtain ⟨α, hαX, hxα⟩ := mem_iUnion₂.1 x.2
    rw [hYZ, Finset.mem_union] at hαX
    rcases hαX with hαY | hαZ
    · left
      have hxY : x.1 ∈ Y.carrier := mem_iUnion₂.2 ⟨α, hαY, hxα⟩
      exact hUY_mem ⟨x.1, hxY⟩
    · right
      have hxZ : x.1 ∈ Z.carrier := mem_iUnion₂.2 ⟨α, hαZ, hxα⟩
      exact hUZ_mem ⟨x.1, hxZ⟩
  let iY : C(Y.carrier, X.carrier) :=
    ⟨fun x => ⟨x.1, hY_sub x.2⟩, continuous_subtype_val.subtype_mk fun x => hY_sub x.2⟩
  let iZ : C(Z.carrier, X.carrier) :=
    ⟨fun x => ⟨x.1, hZ_sub x.2⟩, continuous_subtype_val.subtype_mk fun x => hZ_sub x.2⟩
  let iUY : C(UY, X.carrier) := ⟨Subtype.val, continuous_subtype_val⟩
  let iUZ : C(UZ, X.carrier) := ⟨Subtype.val, continuous_subtype_val⟩
  have hUY_cob : IsCoboundary (cochainPullback iUY c) := by
    obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
    have hhom := isCoboundary_sub_of_homotopic HY hc
    let f₀ : C(UY, X.carrier) :=
      ⟨fun u => HY (0, u), HY.continuous.comp (continuous_const.prodMk continuous_id)⟩
    let f₁ : C(UY, X.carrier) :=
      ⟨fun u => HY (1, u), HY.continuous.comp (continuous_const.prodMk continuous_id)⟩
    have hf₀ : f₀ = iUY := ContinuousMap.ext fun u => hHY0 u
    have hf₁ : f₁ = iY.comp rY := ContinuousMap.ext fun u => Subtype.ext (congrArg Subtype.val (hHY1 u))
    change IsCoboundary (cochainPullback f₁ c - cochainPullback f₀ c) at hhom
    rw [hf₀, hf₁, cochain_sub_eq_add] at hhom
    have hpull_comp : cochainPullback (iY.comp rY) c = cochainPullback rY (cochainPullback iY c) :=
      rfl
    rw [hpull_comp] at hhom
    obtain ⟨bY, hbY⟩ := hY
    have h1_cob : IsCoboundary (cochainPullback rY (cochainPullback iY c)) := by
      rw [← hbY, cochainPullback_coboundary]
      exact ⟨cochainPullback rY bY, rfl⟩
    have hsum := isCoboundary_add' h1_cob hhom
    have heq : cochainPullback rY (cochainPullback iY c) +
        (cochainPullback rY (cochainPullback iY c) + cochainPullback iUY c) =
        cochainPullback iUY c := by
      rw [← add_assoc, cochain_add_self, zero_add]
    rwa [heq] at hsum
  have hpd : 1 ≤ p * d := Nat.mul_pos hp hd
  have hcp_coc : IsCocycle (cochainCupPow c p) := isCocycle_cupPow hc p
  have hUZ_cob : IsCoboundary (cochainPullback iUZ (cochainCupPow c p)) := by
    obtain ⟨m, hm⟩ : ∃ m, p * d = m + 1 := ⟨p * d - 1, by omega⟩
    let cp' : SingularCochain X.carrier (m + 1) := hm ▸ cochainCupPow c p
    have hcp'_coc : IsCocycle cp' := isCocycle_cast hm hcp_coc
    have hhom := isCoboundary_sub_of_homotopic HZ hcp'_coc
    let g₀ : C(UZ, X.carrier) :=
      ⟨fun u => HZ (0, u), HZ.continuous.comp (continuous_const.prodMk continuous_id)⟩
    let g₁ : C(UZ, X.carrier) :=
      ⟨fun u => HZ (1, u), HZ.continuous.comp (continuous_const.prodMk continuous_id)⟩
    have hg₀ : g₀ = iUZ := ContinuousMap.ext fun u => hHZ0 u
    have hg₁ : g₁ = iZ.comp rZ := ContinuousMap.ext fun u => Subtype.ext (congrArg Subtype.val (hHZ1 u))
    change IsCoboundary (cochainPullback g₁ cp' - cochainPullback g₀ cp') at hhom
    rw [hg₀, hg₁, cochain_sub_eq_add] at hhom
    have hZ' : IsCoboundary (cochainPullback iZ cp') := by
      change IsCoboundary (cochainPullback iZ (hm ▸ cochainCupPow c p))
      rw [cochainPullback_cast' hm iZ (cochainCupPow c p)]
      exact isCoboundary_cast hm hZ
    obtain ⟨bZ, hbZ⟩ := hZ'
    have h1_cob : IsCoboundary (cochainPullback (iZ.comp rZ) cp') := by
      have hcomp : cochainPullback (iZ.comp rZ) cp' = cochainPullback rZ (cochainPullback iZ cp') :=
        rfl
      rw [hcomp, ← hbZ, cochainPullback_coboundary]
      exact ⟨cochainPullback rZ bZ, rfl⟩
    have hsum := isCoboundary_add' h1_cob hhom
    have heq : cochainPullback (iZ.comp rZ) cp' +
        (cochainPullback (iZ.comp rZ) cp' + cochainPullback iUZ cp') =
        cochainPullback iUZ cp' := by
      rw [← add_assoc, cochain_add_self, zero_add]
    rw [heq] at hsum
    have hback := isCoboundary_cast hm.symm hsum
    have hpull_back : hm.symm ▸ cochainPullback iUZ cp' =
        cochainPullback iUZ (cochainCupPow c p) := by
      change hm.symm ▸ cochainPullback iUZ (hm ▸ cochainCupPow c p) = _
      rw [cochainPullback_cast' hm iUZ (cochainCupPow c p), cochain_cast_symm hm]
    rwa [hpull_back] at hback
  have hcup_cob : IsCoboundary (cochainCup (cochainCupPow c p) c) :=
    isCoboundary_cochainCup_of_open_cover hpd hd UZ UY hUZ_open hUY_open
      (by rw [union_comm]; exact hcov)
      (cochainCupPow c p) hcp_coc c hc hUZ_cob hUY_cob
  have hEq : p * d + d = (p + 1) * d := by ring
  change IsCoboundary (hEq ▸ cochainCup (cochainCupPow c p) c)
  exact isCoboundary_cast hEq hcup_cob

end DistinctAreas
