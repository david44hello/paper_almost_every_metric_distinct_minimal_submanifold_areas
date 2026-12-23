/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import Mathlib

@[expose] public section

/-!
# Challenge file for the registry

The definitions are those of the files `Defs/All`, `Inputs/Laplace`, `Inputs/Textbook`, `Inputs/Compactness`,
`Paper/ClosedGeodesics`, `Inputs/Widths`, `Paper/Statements` and `Paper/WidthStatements` in the folder
`DistinctAreas`, word for word, each file in a section of its own. The theorems are stated here with open proofs.
`RegistrySolution.lean` imports the library, which proves them under the same names.
-/

namespace DistinctAreas

section
/-!
# The objects of the paper

Smooth symmetric 2-tensors and Riemannian metrics on a manifold with the `C^∞` topology, conformal metrics, shy sets,
the bundle of tangent planes, varifolds, stationary integral 1-varifolds, closed minimal immersions, the property (1)
of a metric, smooth paths of tensors, the derivative of the mass, and the min-max widths in codimension one.
-/
open scoped Manifold ContDiff Topology UniformConvergence
open MeasureTheory Set

/-- The Euclidean space of dimension `m`. -/
abbrev Eu (m : ℕ) := EuclideanSpace ℝ (Fin m)

/-! ### Smooth tensors, metrics and functions with the `C^∞` topology -/

section Tensors

variable (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Eu n) M] [IsManifold (𝓡 n) ∞ M]

/-- Smooth sections of the bundle of bilinear forms on the tangent spaces. -/
abbrev BilinearSection :=
  Cₛ^∞⟮𝓡 n; Eu n →L[ℝ] Eu n →L[ℝ] ℝ,
    fun x : M => TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x →L[ℝ] ℝ⟯

set_option synthInstance.maxHeartbeats 200000 in
noncomputable instance : AddCommGroup (BilinearSection n M) := inferInstance

set_option synthInstance.maxHeartbeats 200000 in
noncomputable instance : Module ℝ (BilinearSection n M) := inferInstance

/-- The space `E` of smooth symmetric 2-tensors on `M`. -/
def SymTensor : Submodule ℝ (BilinearSection n M) where
  carrier := {k | ∀ (x : M) (v w : TangentSpace (𝓡 n) x), k x v w = k x w v}
  add_mem' := fun {a b} ha hb x v w => by
    have h1 := ha x v w
    have h2 := hb x v w
    simp [h1, h2]
  zero_mem' := fun x v w => by simp
  smul_mem' := fun c a ha x v w => by
    have h1 := ha x v w
    simp [h1]

noncomputable instance : AddCommGroup (SymTensor n M) := Submodule.addCommGroup _

noncomputable instance : Module ℝ (SymTensor n M) := Submodule.module _

set_option synthInstance.maxHeartbeats 200000 in
noncomputable instance : SMul ℝ (SymTensor n M) := Submodule.smul _

/-- The smooth real functions on `M`. -/
abbrev SmoothFun := C^∞⟮𝓡 n, M; 𝓘(ℝ), ℝ⟯

variable {n M}

/-- A tensor in the coordinates of the chart `φ` at `p`: the bilinear form `(v, w) ↦ k (dφ⁻¹ v, dφ⁻¹ w)` at the point
`φ⁻¹ y`, for `y` in the target of the chart. -/
noncomputable def SymTensor.coord (k : SymTensor n M) (p : M) (y : Eu n) :
    Eu n →L[ℝ] Eu n →L[ℝ] ℝ :=
  let D : Eu n →L[ℝ] Eu n := mfderiv (𝓡 n) (𝓡 n) (chartAt (Eu n) p).symm y
  let b : Eu n →L[ℝ] Eu n →L[ℝ] ℝ := k.1 ((chartAt (Eu n) p).symm y)
  b.bilinearComp D D

/-- The `C^∞` topology of a space `S` of objects on `M` with coordinate expressions `rep s p` in the chart at `p`:
uniform convergence of all derivatives of the coordinate expressions on all compact subsets of all charts. -/
@[instance_reducible]
noncomputable def smoothTopology {S F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (rep : S → M → Eu n → F) : TopologicalSpace S :=
  ⨅ (p : M) (j : ℕ), TopologicalSpace.induced
    (fun s => UniformOnFun.ofFun {K : Set (chartAt (Eu n) p).target | IsCompact K}
      fun y => iteratedFDeriv ℝ j (rep s p) y) inferInstance

/-- The `C^∞` topology on the smooth symmetric 2-tensors. -/
noncomputable instance : TopologicalSpace (SymTensor n M) := smoothTopology SymTensor.coord

/-- The `C^∞` topology on the smooth functions. -/
noncomputable instance : TopologicalSpace (SmoothFun n M) :=
  smoothTopology fun u p y => u ((chartAt (Eu n) p).symm y)

variable (n M) in
/-- The set `Met(M)` of all Riemannian metrics: the positive definite tensors. -/
def Met : Set (SymTensor n M) :=
  {g | ∀ (x : M) (v : TangentSpace (𝓡 n) x), v ≠ 0 → 0 < g.1 x v v}

end Tensors

/-! ### Conformal metrics -/

section Conformal

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Eu n) M] [IsManifold (𝓡 n) ∞ M]

/-- The conformal metric `e^{2u} g`. -/
noncomputable def conformal (u : SmoothFun n M) (g : SymTensor n M) : SymTensor n M :=
  ⟨⟨fun x => Real.exp (2 * u x) • g.1 x, by
      have h1 : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ fun x => Real.exp (2 * u x) :=
        (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contMDiff.comp u.contMDiff
      exact h1.smul_section g.1.contMDiff⟩, fun x v w => by
    have h := g.2 x v w
    change Real.exp (2 * u x) • (g.1 x v w) = Real.exp (2 * u x) • (g.1 x w v)
    rw [h]⟩

end Conformal

/-! ### Shy sets -/

/-- A set `S` in a topological vector space is **shy**: it is a Borel set, and there is a compactly supported Borel
probability measure `μ` with `μ (S - g) = 0` for every `g`. -/
def IsShy {E : Type} [AddCommGroup E] [TopologicalSpace E] (S : Set E) : Prop :=
  MeasurableSet[borel E] S ∧
    ∃ μ : @Measure E (borel E), μ univ = 1 ∧ (∃ K, IsCompact K ∧ μ Kᶜ = 0) ∧
      ∀ g : E, μ {x | x + g ∈ S} = 0

/-- A set is **contained in a shy Borel set**. A property holds for almost every point if the points where it fails
form such a set. -/
def InShyBorel {E : Type} [AddCommGroup E] [TopologicalSpace E] (S : Set E) : Prop :=
  ∃ B : Set E, S ⊆ B ∧ IsShy B

/-! ### Tangent planes and varifolds -/

section Varifolds

variable (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Eu n) M]

/-- A plane tangent to `M`: a point and a linear subspace of the tangent space, of any dimension. The planes of
dimension `m` form the bundle `G_m`. -/
structure Plane where
  /-- The base point. -/
  pt : M
  /-- The subspace of the tangent space. -/
  dir : Submodule ℝ (TangentSpace (𝓡 n) pt)

/-- The smooth injective immersions of `M` into `ℝ^N`. -/
def EuclideanEmbedding (N : ℕ) :=
  {e : M → Eu N // ContMDiff (𝓡 n) (𝓡 N) ∞ e ∧ Function.Injective e ∧
    ∀ x, Function.Injective (mfderiv (𝓡 n) (𝓡 N) e x)}

variable {n M} in
/-- The image `de (S)` of a tangent plane `(x, S)` in `ℝ^N`. -/
noncomputable def EuclideanEmbedding.image {N : ℕ} (e : EuclideanEmbedding n M N)
    (P : Plane n M) : Submodule ℝ (Eu N) :=
  P.dir.map (mfderiv (𝓡 n) (𝓡 N) e.1 P.pt).toLinearMap

/-- The topology of the bundle of tangent planes. For an embedding `e` of `M` in `ℝ^N` a plane `(x, S)` corresponds to
the point `e x` and the orthogonal projection onto `de (S)`. We take the coarsest topology for which all these maps
are continuous. If `M` is a closed manifold, such embeddings exist, and this is the usual topology. -/
noncomputable instance : TopologicalSpace (Plane n M) :=
  ⨅ (N : ℕ) (e : EuclideanEmbedding n M N), TopologicalSpace.induced
    (fun P : Plane n M => (e.1 P.pt, (e.image P).starProjection)) inferInstance

noncomputable instance : MeasurableSpace (Plane n M) := borel _

instance : BorelSpace (Plane n M) := ⟨rfl⟩

variable {n M} [IsManifold (𝓡 n) ∞ M] {m : ℕ}

/-- The Gram matrix of vectors in a tangent space for a tensor `g`. -/
def gram (g : SymTensor n M) (x : M) {ι : Type} (v : ι → TangentSpace (𝓡 n) x) : Matrix ι ι ℝ :=
  Matrix.of fun i j => g.1 x (v i) (v j)

/-- The area density of a map `F : ℝ^m → M` for the metric `g`, at a point where `F` is differentiable: the square
root of the determinant of the Gram matrix of the partial derivatives. -/
noncomputable def areaDensity (g : SymTensor n M) (F : Eu m → M) (y : Eu m) : ℝ :=
  √(gram g (F y) fun i : Fin m =>
    mfderiv (𝓡 m) (𝓡 n) F y (EuclideanSpace.single i (1 : ℝ))).det

/-- The varifold of the restriction of a map `F : ℝ^m → M` to a set `K`, for a map that is `C¹` near `K`: the image of
the area measure under `y ↦ dF (ℝ^m)`. -/
noncomputable def pieceVarifold (g : SymTensor n M) (F : Eu m → M) (K : Set (Eu m)) :
    Measure (Plane n M) :=
  ((volume.restrict K).withDensity fun y => ENNReal.ofReal (areaDensity g F y)).map
    fun y => ⟨F y, (mfderiv (𝓡 m) (𝓡 n) F y).range⟩

/-- `V` is an **integral `m`-varifold** of finite mass: a countable sum of varifolds of compact pieces of embedded
`C¹` submanifolds of dimension `m`. A piece that occurs `q` times contributes `q` to the multiplicity. -/
def IsIntegralVarifold (m : ℕ) (g : SymTensor n M) (V : Measure (Plane n M)) : Prop :=
  V univ ≠ ⊤ ∧ ∃ (F : ℕ → Eu m → M) (K : ℕ → Set (Eu m)),
    (∀ j, IsCompact (K j) ∧ InjOn (F j) (K j) ∧ ∃ O, IsOpen O ∧ K j ⊆ O ∧
      ContMDiffOn (𝓡 m) (𝓡 n) 1 (F j) O ∧
      ∀ y ∈ K j, Function.Injective (mfderiv (𝓡 m) (𝓡 n) (F j) y)) ∧
    V = Measure.sum fun j => pieceVarifold g (F j) (K j)

/-- The factor by which the map `φ : M → M` changes the area of the plane `P` for a metric `g`, if `φ` is
differentiable at the base point of `P`. -/
noncomputable def planeJacobian (g : SymTensor n M) (φ : M → M) (P : Plane n M) : ℝ :=
  √((gram g (φ P.pt) fun i => mfderiv (𝓡 n) (𝓡 n) φ P.pt (Module.finBasis ℝ P.dir i)).det /
    (gram g P.pt fun i => (Module.finBasis ℝ P.dir i : TangentSpace (𝓡 n) P.pt)).det)

/-- `V` is **stationary**: it has finite mass, and for every smooth family `Φ s` of maps of `M` with `Φ 0 = id` the
derivative of the mass of the image of `V` under `Φ s` vanishes at `s = 0`. -/
def IsStationary (g : SymTensor n M) (V : Measure (Plane n M)) : Prop :=
  V univ ≠ ⊤ ∧ ∀ Φ : ℝ × M → M, ContMDiff (𝓘(ℝ).prod (𝓡 n)) (𝓡 n) ∞ Φ → (∀ x, Φ (0, x) = x) →
    HasDerivAt (fun s => ∫ P, planeJacobian g (fun x => Φ (s, x)) P ∂V) 0 0

end Varifolds

/-! ### Closed immersed submanifolds -/

section Immersions

/-- A nonempty closed smooth manifold of dimension `m`, not necessarily connected or orientable. -/
structure ClosedManifold (m : ℕ) where
  /-- The underlying set. -/
  carrier : Type
  [top : TopologicalSpace carrier]
  [charts : ChartedSpace (Eu m) carrier]
  [smooth : IsManifold (𝓡 m) ∞ carrier]
  [compact : CompactSpace carrier]
  [hausdorff : T2Space carrier]
  [nonempty : Nonempty carrier]

attribute [instance] ClosedManifold.top ClosedManifold.charts ClosedManifold.smooth
  ClosedManifold.compact ClosedManifold.hausdorff ClosedManifold.nonempty

instance {m : ℕ} : CoeSort (ClosedManifold m) Type := ⟨ClosedManifold.carrier⟩

instance {m : ℕ} (S : ClosedManifold m) : MeasurableSpace S := borel _

instance {m : ℕ} (S : ClosedManifold m) : BorelSpace S := ⟨rfl⟩

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Eu n) M] [IsManifold (𝓡 n) ∞ M]
  {m : ℕ}

/-- `μ` is the area measure of the `C¹` map `f : S → M` for the metric `g`: in every chart of `S` it has the area
density of `f` in this chart. -/
def IsAreaMeasure (g : SymTensor n M) (S : ClosedManifold m) (f : S → M) (μ : Measure S) : Prop :=
  ∀ (p : S) (A : Set S), MeasurableSet A → A ⊆ (chartAt (Eu m) p).source →
    μ A = ∫⁻ y in chartAt (Eu m) p '' A,
      ENNReal.ofReal (areaDensity g (f ∘ (chartAt (Eu m) p).symm) y)

open scoped Classical in
/-- The **area measure** of a `C¹` map `f : S → M` for the metric `g`. The value is `0` for a map that has no area
measure. Every smooth map has one. -/
noncomputable def areaMeasure (g : SymTensor n M) (S : ClosedManifold m) (f : S → M) : Measure S :=
  if h : ∃ μ, IsAreaMeasure g S f μ then h.choose else 0

/-- The **varifold `V_f`** of an immersion `f : S → M`: the image of the area measure under `x ↦ df (T_x S)`. -/
noncomputable def immersedVarifold (g : SymTensor n M) (S : ClosedManifold m) (f : S → M) :
    Measure (Plane n M) :=
  (areaMeasure g S f).map fun x => ⟨f x, (mfderiv (𝓡 m) (𝓡 n) f x).range⟩

/-- `f : S → M` is a **closed minimal immersion**: a smooth immersion whose area is critical under all smooth
variations. -/
structure IsMinimalImmersion (g : SymTensor n M) (S : ClosedManifold m) (f : S → M) : Prop where
  smooth : ContMDiff (𝓡 m) (𝓡 n) ∞ f
  immersion : ∀ x, Function.Injective (mfderiv (𝓡 m) (𝓡 n) f x)
  critical : ∀ F : ℝ × S → M, ContMDiff (𝓘(ℝ).prod (𝓡 m)) (𝓡 n) ∞ F → (∀ x, F (0, x) = f x) →
    HasDerivAt (fun s => (areaMeasure g S fun x => F (s, x)).real univ) 0 0

/-- The set `S_m(g)`: for `m = 1` all nonzero stationary integral 1-varifolds, for `m ≥ 2` the varifolds of closed
minimal immersions of dimension `m`. -/
def stationaryClass (g : SymTensor n M) (m : ℕ) : Set (Measure (Plane n M)) :=
  if m = 1 then {V | V ≠ 0 ∧ IsIntegralVarifold 1 g V ∧ IsStationary g V}
  else {V | ∃ (S : ClosedManifold m) (f : S → M), IsMinimalImmersion g S f ∧
    V = immersedVarifold g S f}

/-- **Property (1)** of a metric `g`: every rational linear relation between the masses of elements of
`S_1(g) ∪ ... ∪ S_{n-1}(g)` is a relation between the varifolds. The conclusion says that the signed measure
`∑ c_a V_a` vanishes on every Borel set. -/
def HasIndependentMasses (g : SymTensor n M) : Prop :=
  ∀ (N : ℕ) (V : Fin N → Measure (Plane n M)) (c : Fin N → ℚ),
    (∀ a, ∃ m, 1 ≤ m ∧ m ≤ n - 1 ∧ V a ∈ stationaryClass g m) →
    ∑ a, (c a : ℝ) * (V a).real univ = 0 →
    ∀ A : Set (Plane n M), MeasurableSet A → ∑ a, (c a : ℝ) * (V a).real A = 0

end Immersions

/-!
## Smooth paths of tensors and the derivative of the mass

Paths of smooth symmetric 2-tensors that are smooth in the time and the point together, the trace of a tensor on a
tangent plane, and the derivative `D_k(V)` of the mass of a varifold.
-/

section Paths

open Bundle

variable {n : ℕ} {M : ClosedManifold n}

/-- A path of tensors that is smooth in the time and in the point of `M` together. -/
def IsSmoothPath (γ : ℝ → SymTensor n M) : Prop :=
  ContMDiff (𝓘(ℝ).prod (𝓡 n)) ((𝓡 n).prod 𝓘(ℝ, Eu n →L[ℝ] Eu n →L[ℝ] ℝ)) ∞
    fun p : ℝ × M => TotalSpace.mk' (Eu n →L[ℝ] Eu n →L[ℝ] ℝ)
      (E := fun x : M => TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x →L[ℝ] ℝ)
      p.2 ((γ p.1).1 p.2)

/-- A smooth path of tensors `γ` with the time derivative `γ'`. -/
structure HasPathDeriv (γ γ' : ℝ → SymTensor n M) : Prop where
  smooth : IsSmoothPath γ
  smooth_deriv : IsSmoothPath γ'
  hasDerivAt : ∀ (t : ℝ) (p : M) (v w : TangentSpace (𝓡 n) p),
    HasDerivAt (fun s => (γ s).1 p v w) ((γ' t).1 p v w) t

/-- The trace of the tensor `k` on the plane `P` with respect to the metric `g`. -/
noncomputable def planeTrace (g k : SymTensor n M) (P : Plane n M) : ℝ :=
  ((gram g P.pt fun i => (Module.finBasis ℝ P.dir i : TangentSpace (𝓡 n) P.pt))⁻¹ *
    gram k P.pt fun i => (Module.finBasis ℝ P.dir i : TangentSpace (𝓡 n) P.pt)).trace

/-- The derivative `D_k(V)` of the mass of a varifold `V` of finite mass if the metric `g` moves in the direction `k`.
-/
noncomputable def massDerivative (g k : SymTensor n M) (V : Measure (Plane n M)) : ℝ :=
  ∫ P, planeTrace g k P / 2 ∂V

variable (M) in
/-- A continuous symmetric 2-tensor on `M`. -/
structure ContinuousTensor where
  /-- The bilinear forms on the tangent spaces. -/
  form : ∀ x : M, TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x →L[ℝ] ℝ
  symm : ∀ (x : M) (v w : TangentSpace (𝓡 n) x), form x v w = form x w v
  continuous : Continuous fun x : M => TotalSpace.mk' (Eu n →L[ℝ] Eu n →L[ℝ] ℝ)
    (E := fun x : M => TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x →L[ℝ] ℝ) x (form x)

/-- The trace of a continuous tensor `k` on the plane `P` with respect to the metric `g`. -/
noncomputable def ContinuousTensor.trace (k : ContinuousTensor M) (g : SymTensor n M)
    (P : Plane n M) : ℝ :=
  ((gram g P.pt fun i => (Module.finBasis ℝ P.dir i : TangentSpace (𝓡 n) P.pt))⁻¹ *
    Matrix.of fun i j => k.form P.pt (Module.finBasis ℝ P.dir i : TangentSpace (𝓡 n) P.pt)
      (Module.finBasis ℝ P.dir j : TangentSpace (𝓡 n) P.pt)).trace

end Paths

/-!
## The widths of a closed Riemannian manifold in codimension one

The `p`-width `ω_p(g)`, `p ≥ 1`, of modulo 2 cycles of dimension `n - 1` in a closed connected manifold `M` of
dimension `n`, as in K. Irie, F. C. Marques, A. Neves, *Density of minimal hypersurfaces for generic metrics*, Ann. of
Math. 187 (2018), Section 2. Only boundaries are used, that is, the path component of zero in the space of cycles.

* A cycle is the boundary `T = ∂U` of a Borel set `U ⊆ M`. The sets `U` and `Uᶜ` have the same boundary, and there is
  no other set with this boundary, up to null sets.
* The mass of `∂U` is the area of the essential boundary of `U`: the points where `U` has neither density `0` nor
  density `1` (theorems of De Giorgi and Federer). The area is the Hausdorff measure of dimension `n - 1` for the
  distance of `g`.
* A family of cycles `∂U_x` over a finite simplicial complex is continuous in the flat topology if over every simplex
  one can choose between `U_x` and its complement such that the chosen sets depend continuously on `x` in `L¹`.
* Let `λ` be the generator of the first cohomology of the space of these cycles, with coefficients modulo 2. The
  pullback of `λ` by the family is the obstruction to such a choice over the whole complex. On an edge it is `0` if
  the chosen sets at the two end points are both the given sets `U_x` or both their complements, and `1` otherwise.
* The family is a `p`-sweepout if the `p`-th cup power of this class is not zero.
* `ω_p(g)` is the infimum, over all `p`-sweepouts without concentration of mass, of the supremum of the masses.
-/

section CodimensionOne

open scoped ENNReal symmDiff

/-! ### Hausdorff measure for a given distance function -/

section Hausdorff

variable {X : Type}

/-- The diameter of a set for the distance function `d`. -/
noncomputable def setDiam (d : X → X → ℝ≥0∞) (A : Set X) : ℝ≥0∞ :=
  ⨆ (x ∈ A) (y ∈ A), d x y

/-- The **Hausdorff measure** of dimension `m` for the distance function `d`, with the factor for which it is the
Lebesgue measure on `ℝ^m`. The formula is the one of `μH[m]` in Mathlib. -/
noncomputable def hausdorffArea (d : X → X → ℝ≥0∞) (m : ℕ) (A : Set X) : ℝ≥0∞ :=
  Measure.addHaarScalarFactor (volume : Measure (Eu m)) (Measure.hausdorffMeasure m) *
    ⨆ (r : ℝ≥0∞) (_ : 0 < r), ⨅ (t : ℕ → Set X) (_ : A ⊆ ⋃ i, t i) (_ : ∀ i, setDiam d (t i) ≤ r),
      ∑' i, ⨆ _ : (t i).Nonempty, setDiam d (t i) ^ m

end Hausdorff

section Cycles

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Eu n) M]

/-! ### The distance of a metric -/

/-- The length of a `C¹` curve on the unit interval for the metric `g`. -/
noncomputable def pathLength [IsManifold (𝓡 n) ∞ M] (g : SymTensor n M) (γ : ℝ → M) : ℝ≥0∞ :=
  ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal
    √(g.1 (γ t) (mfderiv 𝓘(ℝ) (𝓡 n) γ t (1 : ℝ)) (mfderiv 𝓘(ℝ) (𝓡 n) γ t (1 : ℝ)))

/-- The **distance** of two points for the metric `g`: the infimum of the lengths of the `C¹` curves from one to the
other. -/
noncomputable def riemDist [IsManifold (𝓡 n) ∞ M] (g : SymTensor n M) (x y : M) : ℝ≥0∞ :=
  ⨅ (γ : ℝ → M) (_ : ContMDiff 𝓘(ℝ) (𝓡 n) 1 γ ∧ γ 0 = x ∧ γ 1 = y), pathLength g γ

/-! ### Sets and their boundaries -/

/-- The set `A` has **density zero** at `x`: the part of `A` in a small ball around `x`, in the chart at `x`, has a
volume that is small compared with the volume of the ball. -/
def HasDensityZero (A : Set M) (x : M) : Prop :=
  Filter.Tendsto (fun r : ℝ =>
    volume ((chartAt (Eu n) x).symm ⁻¹' A ∩ Metric.ball (chartAt (Eu n) x x) r) /
      volume (Metric.ball (chartAt (Eu n) x x) r)) (𝓝[>] 0) (𝓝 0)

variable (n) in
/-- The **essential boundary** of `U`: the points where neither `U` nor its complement has density zero. -/
def essBoundary (U : Set M) : Set M :=
  {x | ¬ HasDensityZero (n := n) U x ∧ ¬ HasDensityZero (n := n) Uᶜ x}

/-- The mass of the cycle `∂U` in the set `B`, for the metric `g`: the area of the part of the essential boundary of
`U` that lies in `B`. -/
noncomputable def boundaryMass [IsManifold (𝓡 n) ∞ M] (g : SymTensor n M) (U B : Set M) : ℝ≥0∞ :=
  hausdorffArea (riemDist g) (n - 1) (essBoundary n U ∩ B)

variable (n) in
/-- The sets `V x` depend **continuously on `x ∈ s` in `L¹`**: the volume of the symmetric difference of `V y` and
`V x` tends to zero as `y → x` in `s`. Here `M` is compact. This does not depend on a metric, and it is expressed on
the compact subsets of the charts. -/
def IsL1Continuous {X : Type} [TopologicalSpace X] (V : X → Set M) (s : Set X) : Prop :=
  ∀ x ∈ s, ∀ (q : M) (C : Set (Eu n)), IsCompact C → C ⊆ (chartAt (Eu n) q).target →
    Filter.Tendsto (fun y => volume (C ∩ (chartAt (Eu n) q).symm ⁻¹' (V y ∆ V x))) (𝓝[s] x) (𝓝 0)

end Cycles

/-! ### Finite simplicial complexes -/

section Complexes

variable {N : ℕ}

/-- The closed simplex with the vertices `s` in `ℝ^N`: the points with barycentric coordinates `x_i ≥ 0`, `∑ x_i = 1`,
and `x_i = 0` for all `i` outside `s`. -/
def cell (s : Finset (Fin N)) : Set (Fin N → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 ∧ ∀ i ∉ s, x i = 0}

/-- The space `|K|` of a finite simplicial complex `K` whose vertices are among `1, ..., N`. -/
def realization (K : PreAbstractSimplicialComplex (Fin N)) : Set (Fin N → ℝ) :=
  ⋃ s ∈ K, cell s

/-- The vertex `i` as a point of `ℝ^N`. -/
def vertex (i : Fin N) : Fin N → ℝ := Pi.single i 1

/-- The `p`-th **cup power** of a 1-cochain `w` modulo 2 on a simplex with the vertices `i_0 < ... < i_p`: the product
`w (i_0, i_1) w (i_1, i_2) ⋯ w (i_{p-1}, i_p)`. -/
def cupPower (w : Fin N → Fin N → ZMod 2) (p : ℕ) (s : Finset (Fin N)) (hs : s.card = p + 1) :
    ZMod 2 :=
  ∏ a : Fin p, w (s.orderEmbOfFin hs a.castSucc) (s.orderEmbOfFin hs a.succ)

/-- The `p`-th cup power of the 1-cochain `w` is **not a coboundary** on `K`. If `w` is a cocycle, this says that the
class of the power in `H^p(K; ℤ/2)` is not zero. Here `p ≥ 1`. -/
def HasNonzeroPower (K : PreAbstractSimplicialComplex (Fin N)) (w : Fin N → Fin N → ZMod 2)
    (p : ℕ) : Prop :=
  ¬ ∃ c : Finset (Fin N) → ZMod 2, ∀ s ∈ K, ∀ hs : s.card = p + 1,
    cupPower w p s hs = ∑ i ∈ s, c (s.erase i)

end Complexes

/-! ### Families of cycles, sweepouts and widths -/

section Widths

/-- A **family of cycles** `∂U_x`, `x ∈ |K|`, that is continuous in the flat topology. Over each simplex `s` of `K`
there are sets `V_{s,x}` that depend continuously on `x` in `L¹`, and each of them is `U_x` or its complement. -/
structure CycleFamily (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Eu n) M] {N : ℕ}
    (K : PreAbstractSimplicialComplex (Fin N)) where
  /-- The sets `U_x`. -/
  region : (Fin N → ℝ) → Set M
  /-- The sets `V_{s,x}`. -/
  lift : Finset (Fin N) → (Fin N → ℝ) → Set M
  measurable : ∀ x ∈ realization K, MeasurableSet[borel M] (region x)
  lift_eq : ∀ s ∈ K, ∀ x ∈ cell s, lift s x = region x ∨ lift s x = (region x)ᶜ
  continuous : ∀ s ∈ K, IsL1Continuous n (lift s) (cell s)

namespace CycleFamily

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Eu n) M] {N : ℕ}
  {K : PreAbstractSimplicialComplex (Fin N)}

open scoped Classical in
/-- The pullback of the class `λ`, as a cochain on the edges: it is `0` on the edge from `i` to `j` if the sets
`V_{s,x}` for `s = {i, j}` agree with `U_x` at both end points or at none of them. It is a cocycle and does not depend
on the choice of the sets `V_{s,x}`. -/
noncomputable def edgeClass (Φ : CycleFamily n M K) (i j : Fin N) : ZMod 2 :=
  if (Φ.lift {i, j} (vertex i) = Φ.region (vertex i) ↔
    Φ.lift {i, j} (vertex j) = Φ.region (vertex j)) then 0 else 1

/-- The family is a **`p`-sweepout**: the pullback of `λ^p` is not zero in `H^p(K; ℤ/2)`. Here `p ≥ 1`. -/
def IsSweepout (Φ : CycleFamily n M K) (p : ℕ) : Prop :=
  HasNonzeroPower K Φ.edgeClass p

variable [IsManifold (𝓡 n) ∞ M]

/-- The family has **no concentration of mass**: the supremum of the masses of the cycles of the family in balls of
radius `r` tends to zero as `r → 0`. -/
def NoConcentration (Φ : CycleFamily n M K) (g : SymTensor n M) : Prop :=
  Filter.Tendsto (fun r : ℝ≥0∞ => ⨆ (x ∈ realization K) (q : M),
    boundaryMass g (Φ.region x) {y | riemDist g q y < r}) (𝓝[>] 0) (𝓝 0)

/-- The supremum of the masses of the cycles of the family. -/
noncomputable def maxMass (Φ : CycleFamily n M K) (g : SymTensor n M) : ℝ≥0∞ :=
  ⨆ x ∈ realization K, boundaryMass g (Φ.region x) univ

end CycleFamily

/-- The **`p`-width** `ω_p(g)` of `(M, g)` for modulo 2 cycles of dimension `n - 1`, where `p ≥ 1`. For `p = 0` the
value is `⊤`, since there is no sweepout. -/
noncomputable def width {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Eu n) M]
    [IsManifold (𝓡 n) ∞ M] (g : SymTensor n M) (p : ℕ) : ℝ≥0∞ :=
  ⨅ (N : ℕ) (K : PreAbstractSimplicialComplex (Fin N)) (Φ : CycleFamily n M K)
    (_ : Φ.IsSweepout p ∧ Φ.NoConcentration g), Φ.maxMass g

end Widths

end CodimensionOne

end

section
/-!
# Published theorems that the proof of Theorem 1.1 uses: the Laplace equation

1. Solvability of the Laplace equation for smooth functions on a closed connected Riemannian manifold (T. Aubin, *Some
   Nonlinear Problems in Riemannian Geometry*, Theorem 4.7).
2. The interior Schauder estimate for elliptic equations of second order in `ℝ^m` (D. Gilbarg, N. Trudinger, *Elliptic
   Partial Differential Equations of Second Order*, Corollary 6.3; Aubin, Section 3.61).

They are stated as propositions about the real objects, and the theorems that use them have them as hypotheses.
-/
open scoped Manifold ContDiff Topology
open MeasureTheory Set

/-- The scalar product of two covectors at `x` for the metric `h`: `∑ h^{ij} a_i b_j`. -/
noncomputable def covectorInner {m : ℕ} {S : ClosedManifold m} (h : SymTensor m S) (x : S)
    (a b : TangentSpace (𝓡 m) x →L[ℝ] ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin m,
    ((gram h x fun l : Fin m => (EuclideanSpace.single l (1 : ℝ) : Eu m))⁻¹ i j) *
      a (EuclideanSpace.single i (1 : ℝ) : Eu m) * b (EuclideanSpace.single j (1 : ℝ) : Eu m)

/-- **Solvability of the Laplace equation.** Let `(S, h)` be a closed connected Riemannian manifold of dimension
`m ≥ 1`. For every smooth function `f` with mean value zero there is a smooth function `u` with `-Δ u = f`, that is
`∫ ⟨du, dv⟩ = ∫ f v` for all smooth functions `v`. -/
def LaplaceSolvability : Prop :=
  ∀ (m : ℕ) (S : ClosedManifold m), 1 ≤ m → ConnectedSpace S → ∀ h ∈ Met m S,
    ∀ f : SmoothFun m S, ∫ x, f x ∂(areaMeasure h S id) = 0 →
      ∃ u : SmoothFun m S, ∀ v : SmoothFun m S,
        ∫ x, covectorInner h x (mfderiv (𝓡 m) 𝓘(ℝ) u x) (mfderiv (𝓡 m) 𝓘(ℝ) v x)
          ∂(areaMeasure h S id) = ∫ x, f x * v x ∂(areaMeasure h S id)

/-- The partial derivative of a differentiable function on `ℝ^m`. -/
noncomputable def partialDeriv {m : ℕ} (i : Fin m) (u : Eu m → ℝ) (y : Eu m) : ℝ :=
  fderiv ℝ u y (EuclideanSpace.single i (1 : ℝ))

/-- The operator `∑ a_{ij} ∂_i ∂_j u + ∑ b_i ∂_i u` for a twice differentiable function `u`. -/
noncomputable def ellipticOperator {m : ℕ} (a : Eu m → Fin m → Fin m → ℝ) (b : Eu m → Fin m → ℝ)
    (u : Eu m → ℝ) (y : Eu m) : ℝ :=
  ∑ i, ∑ j, a y i j * partialDeriv i (partialDeriv j u) y + ∑ i, b y i * partialDeriv i u y

/-- **The interior Schauder estimate** for elliptic operators with smooth coefficients and smooth functions `u`, on
two concentric balls and for a Hölder exponent `0 < β < 1`: if `u` and `L u` are bounded by `Λ` on the larger ball and
the Hölder constant of `L u` there is at most `Λ`, then the derivatives of `u` of order one and two on the smaller
ball are bounded by `C Λ`, and the Hölder constants of the second derivatives are at most `C Λ`. The constant `C` does
not depend on `u` or `Λ`. -/
def SchauderEstimate : Prop :=
  ∀ (m : ℕ) (a : Eu m → Fin m → Fin m → ℝ) (b : Eu m → Fin m → ℝ), ContDiff ℝ ∞ a → ContDiff ℝ ∞ b →
    (∀ y i j, a y i j = a y j i) →
    (∀ (y : Eu m) (ξ : Fin m → ℝ), ξ ≠ 0 → 0 < ∑ i, ∑ j, a y i j * ξ i * ξ j) →
    ∀ β : ℝ, 0 < β → β < 1 → ∀ (p : Eu m) (r R : ℝ), 0 < r → r < R →
      ∃ C : ℝ, ∀ u : Eu m → ℝ, ContDiff ℝ ∞ u → ∀ Λ : ℝ,
        (∀ y ∈ Metric.ball p R, |u y| ≤ Λ ∧ |ellipticOperator a b u y| ≤ Λ) →
        (∀ y ∈ Metric.ball p R, ∀ z ∈ Metric.ball p R,
          |ellipticOperator a b u y - ellipticOperator a b u z| ≤ Λ * dist y z ^ β) →
        (∀ y ∈ Metric.closedBall p r, ∀ i j,
          |partialDeriv i u y| ≤ C * Λ ∧ |partialDeriv i (partialDeriv j u) y| ≤ C * Λ) ∧
        ∀ y ∈ Metric.closedBall p r, ∀ z ∈ Metric.closedBall p r, ∀ i j,
          |partialDeriv i (partialDeriv j u) y - partialDeriv i (partialDeriv j u) z| ≤
            C * Λ * dist y z ^ β

end

section
/-!
# A published theorem that the proof of Theorem 1.1 uses: the structure of stationary networks

A stationary integral 1-varifold on a closed Riemannian manifold consists of finitely many geodesic segments with
integer multiplicities (W. K. Allard, F. J. Almgren, *The structure of stationary one dimensional varifolds with
positive density*, Invent. Math. 34 (1976), 83-97).

It is stated as a proposition about the real objects, and the theorems that use it have it as a hypothesis. The two
facts on elliptic equations are in `Inputs/Laplace`.
-/
open scoped Manifold ContDiff Topology NNReal
open MeasureTheory Set

section Networks

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Eu n) M] [IsManifold (𝓡 n) ∞ M]

/-- The value `k (γ', γ')` of a tensor on the velocity of a differentiable curve. -/
noncomputable def curveForm (k : SymTensor n M) (γ : ℝ → M) (t : ℝ) : ℝ :=
  k.1 (γ t) (mfderiv 𝓘(ℝ) (𝓡 n) γ t (1 : ℝ)) (mfderiv 𝓘(ℝ) (𝓡 n) γ t (1 : ℝ))

/-- `γ` is a **geodesic segment** on the unit interval: a smooth curve with constant positive speed whose energy
`∫_0^1 g (γ', γ')` is critical under all smooth variations with fixed end points. -/
structure IsGeodesicSegment (g : SymTensor n M) (γ : ℝ → M) : Prop where
  smooth : ContMDiff 𝓘(ℝ) (𝓡 n) ∞ γ
  speed : ∃ l : ℝ, 0 < l ∧ ∀ t, curveForm g γ t = l ^ 2
  critical : ∀ Ψ : ℝ × ℝ → M, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 n) ∞ Ψ → (∀ t, Ψ (0, t) = γ t) →
    (∀ s, Ψ (s, 0) = γ 0 ∧ Ψ (s, 1) = γ 1) →
    HasDerivAt (fun s => ∫ t in (0 : ℝ)..1, curveForm g (fun t => Ψ (s, t)) t) 0 0

/-- The varifold of a `C¹` curve on the unit interval. -/
noncomputable def curveVarifold (g : SymTensor n M) (γ : ℝ → M) : Measure (Plane n M) :=
  pieceVarifold g (fun y : Eu 1 => γ (y 0)) {y | y 0 ∈ Icc (0 : ℝ) 1}

end Networks

/-- **Structure of stationary integral 1-varifolds.** On a closed Riemannian manifold a stationary integral 1-varifold
is a finite sum of geodesic segments with positive integer multiplicities. -/
def StationaryNetworks : Prop :=
  ∀ (n : ℕ) (M : ClosedManifold n) (g : SymTensor n M), g ∈ Met n M →
    ∀ V : Measure (Plane n M), IsIntegralVarifold 1 g V → IsStationary g V →
      ∃ (r : ℕ) (q : Fin r → ℕ) (γ : Fin r → ℝ → M),
        (∀ e, 0 < q e ∧ IsGeodesicSegment g (γ e)) ∧ V = ∑ e, q e • curveVarifold g (γ e)

end

section
/-!
# A published theorem that Corollary 1.2 (e) uses: compactness of stationary integral 1-varifolds

W. K. Allard, *On the first variation of a varifold*, Ann. of Math. 95 (1972), Theorem 6.4, for one metric and
dimension `1`. It is stated as a proposition about the real objects, and the theorem that uses it has it as a
hypothesis.
-/
open MeasureTheory Set

/-- **Compactness of stationary integral 1-varifolds.** On a closed Riemannian manifold the stationary integral
1-varifolds of mass at most `I` form a compact set for the weak convergence of measures on the bundle of planes. -/
def AllardCompactness : Prop :=
  ∀ (n : ℕ) (M : ClosedManifold n) (g : SymTensor n M), g ∈ Met n M → ∀ I : ℝ,
    IsCompact {V : FiniteMeasure (Plane n M) | (V : Measure (Plane n M)).real univ ≤ I ∧
      IsIntegralVarifold 1 g (V : Measure (Plane n M)) ∧ IsStationary g (V : Measure (Plane n M))}

end

section
/-!
# Closed geodesics

The objects of Corollary 1.2 (c): closed geodesics, primitive ones, their lengths, and equality up to the choice of
the starting point and the orientation.
-/
open scoped Manifold ContDiff
open MeasureTheory Set

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Eu n) M] [IsManifold (𝓡 n) ∞ M]

/-- `γ : ℝ → M` is a **closed geodesic**, parametrized with period `1`: a smooth periodic curve of constant positive
speed whose energy `∫_0^1 g (γ', γ')` is critical under all smooth variations by curves of period `1`. -/
structure IsClosedGeodesic (g : SymTensor n M) (γ : ℝ → M) : Prop where
  smooth : ContMDiff 𝓘(ℝ) (𝓡 n) ∞ γ
  periodic : ∀ t, γ (t + 1) = γ t
  speed : ∃ l : ℝ, 0 < l ∧ ∀ t, curveForm g γ t = l ^ 2
  critical : ∀ Ψ : ℝ × ℝ → M, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 n) ∞ Ψ → (∀ t, Ψ (0, t) = γ t) →
    (∀ s t, Ψ (s, t + 1) = Ψ (s, t)) →
    HasDerivAt (fun s => ∫ t in (0 : ℝ)..1, curveForm g (fun t => Ψ (s, t)) t) 0 0

/-- A closed geodesic is **primitive** if it runs through its image only once: `1` is its smallest period. -/
structure IsPrimitiveGeodesic (g : SymTensor n M) (γ : ℝ → M) : Prop extends
    IsClosedGeodesic g γ where
  primitive : ∀ T : ℝ, 0 < T → T < 1 → ∃ t, γ (t + T) ≠ γ t

/-- Two curves of period `1` are the same **up to the starting point and the orientation**. -/
def SameUpToOrientation (γ δ : ℝ → M) : Prop :=
  ∃ t₀ : ℝ, (∀ t, δ t = γ (t₀ + t)) ∨ ∀ t, δ t = γ (t₀ - t)

/-- The length of a `C¹` curve on the unit interval. -/
noncomputable def curveLength (g : SymTensor n M) (γ : ℝ → M) : ℝ :=
  ∫ t in (0 : ℝ)..1, √(curveForm g γ t)

end

section
/-!
# Published theorems on widths and on minimal hypersurfaces with bounded index

1. K. Irie, F. C. Marques, A. Neves, *Density of minimal hypersurfaces for generic metrics*, Ann. of Math. 187 (2018),
   Proposition 2.2: the widths are sums of areas of minimal hypersurfaces with multiplicities and an index bound.
2. O. Chodosh, C. Mantoulidis, *The p-widths of a surface*, Publ. Math. IHES 137 (2023), Theorem 1.2: on surfaces the
   widths are sums of lengths of closed geodesics with multiplicities.
3. B. Sharp, *Compactness of minimal hypersurfaces with bounded index*, J. Differential Geom. 106 (2017), Theorem A.6
   in the version arXiv:1501.02703: compactness for converging metrics.
4. Y. Liokumovich, F. C. Marques, A. Neves, *Weyl law for the volume spectrum*, Ann. of Math. 187 (2018), Theorem 1.1.

They are stated as propositions about the real objects, and the theorems that use them have them as hypotheses. The
words "modulo 2 cycles" in the sources 2 and 4 mean boundaries here, that is, cycles in the path component of zero.
-/
open scoped Manifold ContDiff Topology ENNReal BoundedContinuousFunction
open MeasureTheory Set Filter

variable {n m : ℕ} {M : ClosedManifold n}

/-- The varifolds `V j` **converge** to `W`: the integrals of all bounded continuous functions on the space of planes
converge. The varifolds have finite mass wherever this is used. -/
def VarifoldTendsto (V : ℕ → Measure (Plane n M)) (W : Measure (Plane n M)) : Prop :=
  ∀ φ : Plane n M →ᵇ ℝ, Tendsto (fun j => ∫ P, φ P ∂V j) atTop (𝓝 (∫ P, φ P ∂W))

/-- `f : S → M` is an embedding of a connected closed manifold as a **connected closed embedded minimal submanifold**
of `(M, g)`. -/
structure IsEmbeddedMinimal (g : SymTensor n M) (S : ClosedManifold m) (f : S → M) : Prop where
  connected : ConnectedSpace S
  minimal : IsMinimalImmersion g S f
  injective : Function.Injective f

/-- The **Morse index** of the closed minimal immersion `f : S → M` is at least `k`: there is a smooth family `F a`,
`a ∈ ℝ^k`, of maps with `F 0 = f`, for which the second derivative of the area at `a = 0` is negative in every
direction `v ≠ 0`. The normal parts of the `k` first derivatives of such a family span a space of dimension `k` on
which the second variation of the area is negative definite, and every such space comes from a family. -/
def HasIndexAtLeast (g : SymTensor n M) (S : ClosedManifold m) (f : S → M) (k : ℕ) : Prop :=
  ∃ F : Eu k × S → M, ContMDiff ((𝓡 k).prod (𝓡 m)) (𝓡 n) ∞ F ∧ (∀ x, F (0, x) = f x) ∧
    ∀ v : Eu k, v ≠ 0 →
      iteratedDeriv 2 (fun s : ℝ => (areaMeasure g S fun x => F (s • v, x)).real univ) 0 < 0

/-- The **Morse index** of a closed minimal immersion. -/
noncomputable def morseIndex (g : SymTensor n M) (S : ClosedManifold m) (f : S → M) : ℕ∞ :=
  ⨆ (k : ℕ) (_ : HasIndexAtLeast g S f k), (k : ℕ∞)

/-- **The widths are realized by minimal hypersurfaces** (Irie, Marques, Neves, Proposition 2.2). Let `M` be a closed
connected manifold of dimension `3 ≤ n ≤ 7`. For every metric `g` and every `p ≥ 1` there are finitely many disjoint
connected closed embedded minimal hypersurfaces `Σ_1, ..., Σ_N`, `N ≥ 1`, and integers `q_a ≥ 1` such that
`ω_p(g) = ∑ q_a area (Σ_a)` and the sum of the indices of the `Σ_a` is at most `p`. In the source the `Σ_a` need not
be connected. Here they are replaced by their components, areas and indices add. There is at least one, because
`ω_p(g) > 0`. -/
def WidthsRealizedByHypersurfaces : Prop :=
  ∀ (n : ℕ) (M : ClosedManifold n), 3 ≤ n → n ≤ 7 → ConnectedSpace M → ∀ g ∈ Met n M,
    ∀ p : ℕ, 1 ≤ p → ∃ (N : ℕ) (S : Fin N → ClosedManifold (n - 1)) (f : ∀ a, S a → M)
      (q : Fin N → ℕ), 1 ≤ N ∧ (∀ a, IsEmbeddedMinimal g (S a) (f a) ∧ 1 ≤ q a) ∧
      (∀ a b, a ≠ b → Disjoint (range (f a)) (range (f b))) ∧
      width g p = ∑ a, q a * areaMeasure g (S a) (f a) univ ∧
      ∑ a, morseIndex g (S a) (f a) ≤ p

/-- **The widths of a surface are realized by closed geodesics** (Chodosh, Mantoulidis, Theorem 1.2). Let `M` be a
closed connected surface. For every metric `g` and every `p ≥ 1` there are finitely many primitive closed geodesics
`σ_1, ..., σ_N`, `N ≥ 1`, no two of them the same up to the starting point and the orientation, and integers `q_a ≥ 1`
such that `ω_p(g) = ∑ q_a length (σ_a)`. There is at least one, because `ω_p(g) > 0`. -/
def WidthsRealizedByGeodesics : Prop :=
  ∀ M : ClosedManifold 2, ConnectedSpace M → ∀ g ∈ Met 2 M, ∀ p : ℕ, 1 ≤ p →
    ∃ (N : ℕ) (σ : Fin N → ℝ → M) (q : Fin N → ℕ), 1 ≤ N ∧
      (∀ a, IsPrimitiveGeodesic g (σ a) ∧ 1 ≤ q a) ∧
      (∀ a b, a ≠ b → ¬ SameUpToOrientation (σ a) (σ b)) ∧
      width g p = ∑ a, q a * ENNReal.ofReal (curveLength g (σ a))

/-- **Compactness of minimal hypersurfaces with bounded area and index** (Sharp, Theorem A.6). Let `M` be a closed
connected manifold of dimension `3 ≤ n ≤ 7`, and let the metrics `g_j` converge smoothly to the metric `g`. Connected
closed embedded minimal hypersurfaces `Σ_j` of `(M, g_j)` with area at most `Λ` and index at most `I` have a
subsequence that converges as varifolds to a connected closed embedded minimal hypersurface `Σ` of `(M, g)` with a
multiplicity `q ≥ 1`, and the index of `Σ` is at most `I`. The multiplicity is the constant number of leaves in the
source. The areas are measured there with a fixed metric, which is the same up to a constant factor, since the metrics
converge. -/
def CompactnessBoundedIndex : Prop :=
  ∀ (n : ℕ) (M : ClosedManifold n), 3 ≤ n → n ≤ 7 → ConnectedSpace M →
    ∀ (s : ℕ → SymTensor n M) (g : SymTensor n M), (∀ j, s j ∈ Met n M) → g ∈ Met n M →
    Tendsto s atTop (𝓝 g) →
    ∀ (S : ℕ → ClosedManifold (n - 1)) (f : ∀ j, S j → M) (Λ : ℝ) (I : ℕ),
    (∀ j, IsEmbeddedMinimal (s j) (S j) (f j) ∧
      (areaMeasure (s j) (S j) (f j)).real univ ≤ Λ ∧ morseIndex (s j) (S j) (f j) ≤ I) →
    ∃ (φ : ℕ → ℕ) (T : ClosedManifold (n - 1)) (h : T → M) (q : ℕ), StrictMono φ ∧ 1 ≤ q ∧
      IsEmbeddedMinimal g T h ∧ morseIndex g T h ≤ I ∧
      VarifoldTendsto (fun j => immersedVarifold (s (φ j)) (S (φ j)) (f (φ j)))
        (q • immersedVarifold g T h)

/-- The volume of `M` for the metric `g`. -/
noncomputable def totalVolume (g : SymTensor n M) : ℝ := (areaMeasure g M id).real univ

/-- **The Weyl law for the widths** (Liokumovich, Marques, Neves, Theorem 1.1), for closed connected manifolds: for
every dimension `n ≥ 2` there is a constant `a > 0` such that `ω_p(g) p^(-1/n) → a vol_g(M)^((n-1)/n)` as `p → ∞`, for
every closed connected Riemannian manifold `(M, g)` of dimension `n`. -/
def WeylLaw : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∃ a : ℝ, 0 < a ∧ ∀ M : ClosedManifold n, ConnectedSpace M → ∀ g ∈ Met n M,
    Tendsto (fun p : ℕ => (width g p).toReal * (p : ℝ) ^ (-(1 / n : ℝ))) atTop
      (𝓝 (a * totalVolume g ^ ((n - 1 : ℝ) / n)))

end

section
/-!
# The statements of Theorem 1.1, of the main sentence of the abstract, and the sets in Corollary 1.2

For a closed connected manifold of dimension at least two: the assertion of Theorem 1.1, independence of the areas of
embedded minimal submanifolds, and the space of geodesic nets of bounded length.
-/
open scoped Manifold ContDiff Topology
open MeasureTheory Set

/-- **The assertion of Theorem 1.1** for a closed connected manifold `M` of dimension `n ≥ 2`. The set `U` of all
metrics with the property (1) is residual in `Met(M)`, and its complement in `Met(M)` is shy. For every metric `g₀`
the set of all smooth functions `u` with `e^{2u} g₀ ∈ U` is residual, and its complement is shy. -/
def TheoremMain : Prop :=
  ∀ (n : ℕ) (M : ClosedManifold n), 2 ≤ n → ConnectedSpace M →
    {g : Met n M | HasIndependentMasses g.1} ∈ residual (Met n M) ∧
    IsShy {g : SymTensor n M | g ∈ Met n M ∧ ¬ HasIndependentMasses g} ∧
    ∀ g₀ ∈ Met n M,
      {u : SmoothFun n M | HasIndependentMasses (conformal u g₀)} ∈ residual (SmoothFun n M) ∧
      IsShy {u : SmoothFun n M | ¬ HasIndependentMasses (conformal u g₀)}

/-- **The areas of the connected closed embedded minimal submanifolds** of `(M, g)`, of all dimensions from `1` to
`n - 1` together, are linearly independent over the rational numbers. A family of submanifolds `Σ_a` is given by
injective minimal immersions `f a` of connected closed manifolds `S a` of dimension `m a`, whose images `Σ_a` are
different subsets of `M`. -/
def HasIndependentAreas {n : ℕ} {M : ClosedManifold n} (g : SymTensor n M) : Prop :=
  ∀ (ι : Type) (m : ι → ℕ) (S : ∀ a, ClosedManifold (m a)) (f : ∀ a, S a → M),
    (∀ a, 1 ≤ m a ∧ m a ≤ n - 1 ∧ ConnectedSpace (S a) ∧ IsMinimalImmersion g (S a) (f a) ∧
      Function.Injective (f a)) →
    (Function.Injective fun a => range (f a)) →
    LinearIndependent ℚ fun a => (areaMeasure g (S a) (f a)).real univ

/-- The geodesic nets of length at most `I`, together with `V = 0`, with the topology of weak convergence of measures
on the bundle of planes. Here `I ≥ 0`. For `I < 0` the set is empty. -/
def netsUpTo {n : ℕ} {M : ClosedManifold n} (g : SymTensor n M) (I : ℝ) :
    Set (FiniteMeasure (Plane n M)) :=
  {V | (V : Measure (Plane n M)).real univ ≤ I ∧
    ((V : Measure (Plane n M)) = 0 ∨ (V : Measure (Plane n M)) ∈ stationaryClass g 1)}

/-- **The main sentence of the abstract:** for almost every metric on a closed connected manifold of dimension `n ≥ 2`
the areas of the connected closed embedded minimal submanifolds, of all positive dimensions and codimensions together,
are linearly independent over the rational numbers, and the same is true for a residual set of metrics. -/
def AbstractClaim : Prop :=
  ∀ (n : ℕ) (M : ClosedManifold n), 2 ≤ n → ConnectedSpace M →
    {g : Met n M | HasIndependentAreas g.1} ∈ residual (Met n M) ∧
    InShyBorel {g : SymTensor n M | g ∈ Met n M ∧ ¬ HasIndependentAreas g}

end

section
/-!
# The statement of Theorem 1.4 in codimension one

It is stated for closed connected manifolds of dimension `2 ≤ n ≤ 7` and cycles of dimension `n - 1`: hypersurfaces
for `3 ≤ n ≤ 7` and curves on surfaces for `n = 2`.
-/
open scoped Manifold ContDiff Topology ENNReal
open MeasureTheory Set Filter Bundle

variable {n : ℕ} {M : ClosedManifold n}

/-- The varifolds that realize the widths `ω_{P 0}(g), ω_{P 1}(g), ...` are **equidistributed on average**: for every
continuous symmetric 2-tensor `k` the quotient of `∑_{i < q} ∫ tr_S k dV_i` and `∑_{i < q} ω_{P i}(g)` tends to
`(m / n) (1 / vol M) ∫ tr_g k dvol` with `m = n - 1`. Here `V_i` is any element of `S_{n-1}(g)` with the mass
`ω_{P i}(g)`. The first condition says that there is such an element for every `i`. If `g` has the property (1) and
`n ≥ 2`, there is at most one, by Corollary 1.2 (a). -/
def IsEquidistributed (g : SymTensor n M) (P : ℕ → ℕ) : Prop :=
  (∀ i, ∃ V ∈ stationaryClass g (n - 1), V univ = width g (P i)) ∧
  ∀ V : ℕ → Measure (Plane n M),
    (∀ i, V i ∈ stationaryClass g (n - 1) ∧ V i univ = width g (P i)) →
    ∀ k : ContinuousTensor M,
      Tendsto (fun q : ℕ => (∑ i ∈ Finset.range q, ∫ S, k.trace g S ∂V i) /
        ∑ i ∈ Finset.range q, (width g (P i)).toReal) atTop
        (𝓝 ((n - 1 : ℝ) / n * ((1 / totalVolume g) *
          ∫ x, k.trace g ⟨x, ⊤⟩ ∂(areaMeasure g M id))))

/-- **Theorem 1.4** in codimension one. There is a residual set `U'` of metrics with the property (1) whose complement
in the set of metrics is shy, such that for every `g ∈ U'` there are integers `p_i → ∞` for which the varifolds that
realize the widths `ω_{p_i}(g)` are equidistributed on average. -/
def TheoremEquidistribution : Prop :=
  ∀ (n : ℕ) (M : ClosedManifold n), 2 ≤ n → n ≤ 7 → ConnectedSpace M →
    ∃ U' : Set (SymTensor n M), U' ⊆ {g | g ∈ Met n M ∧ HasIndependentMasses g} ∧
      {g : Met n M | g.1 ∈ U'} ∈ residual (Met n M) ∧
      IsShy {g : SymTensor n M | g ∈ Met n M ∧ g ∉ U'} ∧
      ∀ g ∈ U', ∃ P : ℕ → ℕ, (∀ i, 1 ≤ P i) ∧ Tendsto P atTop atTop ∧ IsEquidistributed g P

end

/-! ## The theorems of the paper -/

open scoped Manifold ContDiff
open MeasureTheory Set

/-- **Theorem 1.1.** Let `M` be a closed connected manifold of dimension `n ≥ 2`. The set of all metrics with the
property (1) is residual, and its complement in the set of metrics is shy. The same holds in every conformal class:
for every metric `g₀` the set of all smooth functions `u` for which `e^{2u} g₀` has the property is residual, and its
complement is shy. Three published theorems are used: the solvability of the Laplace equation on closed manifolds, the
interior Schauder estimate, and the structure of stationary integral 1-varifolds. -/
theorem theorem_1_1 (hL : LaplaceSolvability) (hE : SchauderEstimate) (hN : StationaryNetworks) :
    TheoremMain := by
  sorry

/-- **The main sentence of the abstract.** For almost every metric on a closed connected manifold of dimension
`n ≥ 2`, and for a residual set of metrics, the areas of the connected closed embedded minimal submanifolds, of all
dimensions from `1` to `n - 1` together, are linearly independent over the rational numbers. The same three published
theorems are used. -/
theorem abstract_main_sentence (hL : LaplaceSolvability) (hE : SchauderEstimate)
    (hN : StationaryNetworks) : AbstractClaim := by
  sorry

/-- **Corollary 1.2 (a).** Let the metric `g` have the property (1). Two different elements of
`S_1(g) ∪ ... ∪ S_{n-1}(g)` have different masses. -/
theorem corollary_1_2_a {n : ℕ} {M : ClosedManifold n} {g : SymTensor n M} (_hgM : g ∈ Met n M)
    (hg : HasIndependentMasses g) {V W : Measure (Plane n M)}
    (hV : ∃ m, 1 ≤ m ∧ m ≤ n - 1 ∧ V ∈ stationaryClass g m)
    (hW : ∃ m, 1 ≤ m ∧ m ≤ n - 1 ∧ W ∈ stationaryClass g m) (hne : V ≠ W) : V univ ≠ W univ := by
  sorry

/-- **Corollary 1.2 (b).** Let the metric `g` have the property (1). The areas of all connected closed embedded
minimal submanifolds, of all dimensions from `1` to `n - 1` together, are linearly independent over the rational
numbers. -/
theorem corollary_1_2_b {n : ℕ} {M : ClosedManifold n} {g : SymTensor n M} (hgM : g ∈ Met n M)
    (hg : HasIndependentMasses g) : HasIndependentAreas g := by
  sorry

/-- **Corollary 1.2 (c).** Let the metric `g` have the property (1), `n ≥ 2`. The lengths of primitive closed
geodesics, no two of which are the same up to the starting point and the orientation, are linearly independent over
the rational numbers. -/
theorem corollary_1_2_c {n : ℕ} {M : ClosedManifold n} {g : SymTensor n M} (hn : 2 ≤ n)
    (hgM : g ∈ Met n M) (hg : HasIndependentMasses g) {ι : Type} (γ : ι → ℝ → M)
    (hγ : ∀ a, IsPrimitiveGeodesic g (γ a))
    (hne : ∀ a b, a ≠ b → ¬ SameUpToOrientation (γ a) (γ b)) :
    LinearIndependent ℚ fun a => curveLength g (γ a) := by
  sorry

/-- **Corollary 1.2 (d).** Let the metric `g` have the property (1), and let `f_τ`, `0 ≤ τ ≤ 1`, be a smooth family of
closed minimal immersions of a manifold of dimension `1 ≤ m ≤ n - 1`. Then the varifold of `f_τ` does not depend on
`τ`. -/
theorem corollary_1_2_d {n m : ℕ} {M : ClosedManifold n} {g : SymTensor n M} (hgM : g ∈ Met n M)
    (hg : HasIndependentMasses g) (h1 : 1 ≤ m) (hmn : m ≤ n - 1) {S : ClosedManifold m}
    {f : ℝ × S → M} (hf : ContMDiffOn (𝓘(ℝ).prod (𝓡 m)) (𝓡 n) ∞ f (Icc 0 1 ×ˢ univ))
    (hmin : ∀ τ ∈ Icc (0 : ℝ) 1, IsMinimalImmersion g S fun x => f (τ, x)) :
    ∀ τ ∈ Icc (0 : ℝ) 1, ∀ τ' ∈ Icc (0 : ℝ) 1,
      immersedVarifold g S (fun x => f (τ, x)) = immersedVarifold g S fun x => f (τ', x) := by
  sorry

/-- **Corollary 1.2 (e).** Let the metric `g` have the property (1), `n ≥ 2`. For every `I ≥ 0` the geodesic nets of
length at most `I`, together with `V = 0`, form a compact set that is homeomorphic to a compact subset of `ℝ` of
measure zero. For `I < 0` the set is empty. Two published theorems are used: the compactness theorem of Allard and the
structure of stationary integral 1-varifolds. -/
theorem corollary_1_2_e (hA : AllardCompactness) (hN : StationaryNetworks) {n : ℕ}
    {M : ClosedManifold n} {g : SymTensor n M} (hn : 2 ≤ n) (hgM : g ∈ Met n M)
    (hg : HasIndependentMasses g) (I : ℝ) :
    IsCompact (netsUpTo g I) ∧
      ∃ C : Set ℝ, IsCompact C ∧ volume C = 0 ∧ Nonempty (netsUpTo g I ≃ₜ C) := by
  sorry

/-- **Theorem 1.3 (a)** in codimension one. Let `M` be a closed connected manifold of dimension `2 ≤ n ≤ 7`, let the
metric `g` have the property (1), and let `p ≥ 1`. There is exactly one element of `S_{n-1}(g)` with the mass
`ω_p(g)`. Two published theorems are used: the widths are realized by minimal hypersurfaces for `n ≥ 3`, and by closed
geodesics for `n = 2`. -/
theorem theorem_1_3_a (hR : WidthsRealizedByHypersurfaces) (hG : WidthsRealizedByGeodesics)
    {n : ℕ} {M : ClosedManifold n} (h2 : 2 ≤ n) (h7 : n ≤ 7) (hM : ConnectedSpace M)
    {g : SymTensor n M} (hgM : g ∈ Met n M) (hg : HasIndependentMasses g) {p : ℕ} (hp : 1 ≤ p) :
    ∃! V : Measure (Plane n M), V ∈ stationaryClass g (n - 1) ∧ V univ = width g p := by
  sorry

/-- **Theorem 1.3 (b)** in codimension one. Let `M` be a closed connected manifold of dimension `2 ≤ n ≤ 7`, let the
metric `g` have the property (1), and let `p ≥ 1`. Let `γ` be a smooth path of tensors with `γ 0 = g` and the time
derivative `γ'`, and let `V` be the element of `S_{n-1}(g)` with the mass `ω_p(g)`. Then `ω_p(γ t)` is differentiable
at `t = 0` with the derivative `D_k(V)`, where `k = γ' 0`. Six published theorems are used: the three of Theorem 1.1,
the two of part (a), and the compactness of minimal hypersurfaces with bounded area and index. -/
theorem theorem_1_3_b (hL : LaplaceSolvability) (hE : SchauderEstimate) (hN : StationaryNetworks)
    (hR : WidthsRealizedByHypersurfaces) (hG : WidthsRealizedByGeodesics)
    (hC : CompactnessBoundedIndex) {n : ℕ} {M : ClosedManifold n} (h2 : 2 ≤ n) (h7 : n ≤ 7)
    (hM : ConnectedSpace M) {g : SymTensor n M} (hgM : g ∈ Met n M) (hg : HasIndependentMasses g)
    {p : ℕ} (hp : 1 ≤ p) {γ γ' : ℝ → SymTensor n M} (hγ : HasPathDeriv γ γ') (h0 : γ 0 = g)
    {V : Measure (Plane n M)} (hV : V ∈ stationaryClass g (n - 1)) (hVm : V univ = width g p) :
    HasDerivAt (fun t => (width (γ t) p).toReal) (massDerivative g (γ' 0) V) 0 := by
  sorry

/-- **Theorem 1.4** in codimension one. Let `M` be a closed connected manifold of dimension `2 ≤ n ≤ 7`. There is a
residual set of metrics with the property (1), whose complement in the set of metrics is shy, such that for each of
these metrics there are integers `p_i → ∞` for which the varifolds that realize the widths `ω_{p_i}` are
equidistributed on average. Seven published theorems are used: the six of Theorem 1.3 (b) and the Weyl law for the
widths. -/
theorem theorem_1_4 (hL : LaplaceSolvability) (hE : SchauderEstimate) (hN : StationaryNetworks)
    (hR : WidthsRealizedByHypersurfaces) (hG : WidthsRealizedByGeodesics)
    (hC : CompactnessBoundedIndex) (hW : WeylLaw) : TheoremEquidistribution := by
  sorry

end DistinctAreas
