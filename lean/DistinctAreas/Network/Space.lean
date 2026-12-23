/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Network.Primitive

/-!
# The Hilbert space of nets of a given combinatorial type

A net of a given type consists of the positions of the vertices, a number for every edge (the
logarithm of its length), and a square integrable velocity for every edge, such that each edge runs
from its first to its second vertex. The curves and the logarithms of the lengths depend on the net
through a compact linear map.
-/

@[expose] public section

open scoped Topology BoundedContinuousFunction ENNReal
open MeasureTheory Set ContinuousLinearMap

set_option linter.unusedSectionVars false

namespace DistinctAreas

/-- The combinatorial type of a net: a finite graph with oriented edges. -/
structure NetType where
  /-- The number of edges. -/
  r : ℕ
  /-- The number of vertices. -/
  k : ℕ
  /-- The first vertex of an edge. -/
  src : Fin r → Fin k
  /-- The second vertex of an edge. -/
  tgt : Fin r → Fin k

instance : Countable NetType := by
  let f : NetType → Σ r : ℕ, Σ k : ℕ, (Fin r → Fin k) × (Fin r → Fin k) :=
    fun T => ⟨T.r, T.k, T.src, T.tgt⟩
  let h : (Σ r : ℕ, Σ k : ℕ, (Fin r → Fin k) × (Fin r → Fin k)) → NetType :=
    fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩
  exact (Function.LeftInverse.injective (g := h) (f := f) fun T => rfl).countable

section Space

variable (T : NetType) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- The finitely many parameters of a net: the positions of the vertices and one number for every
edge. -/
def NetPar : Type := WithLp 2 (PiLp 2 (fun _ : Fin T.k => V) × EuclideanSpace ℝ (Fin T.r))

noncomputable instance : NormedAddCommGroup (NetPar T V) :=
  inferInstanceAs (NormedAddCommGroup
    (WithLp 2 (PiLp 2 (fun _ : Fin T.k => V) × EuclideanSpace ℝ (Fin T.r))))

noncomputable instance : InnerProductSpace ℝ (NetPar T V) :=
  inferInstanceAs (InnerProductSpace ℝ
    (WithLp 2 (PiLp 2 (fun _ : Fin T.k => V) × EuclideanSpace ℝ (Fin T.r))))

instance : FiniteDimensional ℝ (NetPar T V) :=
  inferInstanceAs (FiniteDimensional ℝ
    (WithLp 2 (PiLp 2 (fun _ : Fin T.k => V) × EuclideanSpace ℝ (Fin T.r))))

variable {T V}

/-- The position of a vertex. -/
noncomputable def NetPar.vertex (j : Fin T.k) : NetPar T V →L[ℝ] V :=
  (PiLp.proj 2 (fun _ : Fin T.k => V) j) ∘L
    (WithLp.fstL 2 ℝ (PiLp 2 (fun _ : Fin T.k => V)) (EuclideanSpace ℝ (Fin T.r)))

/-- The number that belongs to an edge. -/
noncomputable def NetPar.logLen (e : Fin T.r) : NetPar T V →L[ℝ] ℝ :=
  (EuclideanSpace.proj e) ∘L
    (WithLp.sndL 2 ℝ (PiLp 2 (fun _ : Fin T.k => V)) (EuclideanSpace ℝ (Fin T.r)))

/-- A parameter from its components. -/
noncomputable def NetPar.mk (y : Fin T.k → V) (a : Fin T.r → ℝ) : NetPar T V :=
  WithLp.toLp 2 (WithLp.toLp 2 y, WithLp.toLp 2 a)

@[simp] theorem NetPar.vertex_mk (y : Fin T.k → V) (a : Fin T.r → ℝ) (j : Fin T.k) :
    NetPar.vertex j (NetPar.mk y a) = y j := rfl

@[simp] theorem NetPar.logLen_mk (y : Fin T.k → V) (a : Fin T.r → ℝ) (e : Fin T.r) :
    NetPar.logLen e (NetPar.mk y a) = a e := rfl

variable (T V)

/-- The product of the space of parameters and the space of velocities. -/
def NetAmbient : Type := WithLp 2 (NetPar T V × Velocity (edgeMeasure T.r) V)

noncomputable instance : NormedAddCommGroup (NetAmbient T V) :=
  inferInstanceAs (NormedAddCommGroup (WithLp 2 (NetPar T V × Velocity (edgeMeasure T.r) V)))

noncomputable instance : InnerProductSpace ℝ (NetAmbient T V) :=
  inferInstanceAs (InnerProductSpace ℝ (WithLp 2 (NetPar T V × Velocity (edgeMeasure T.r) V)))

instance : CompleteSpace (NetAmbient T V) := by
  have : CompleteSpace (NetPar T V) := FiniteDimensional.complete ℝ _
  exact inferInstanceAs (CompleteSpace (WithLp 2 (NetPar T V × Velocity (edgeMeasure T.r) V)))

variable {T V}

/-- The parameters of an element of the product space. -/
noncomputable def NetAmbient.par : NetAmbient T V →L[ℝ] NetPar T V :=
  WithLp.fstL 2 ℝ (NetPar T V) (Velocity (edgeMeasure T.r) V)

/-- The velocity of an element of the product space. -/
noncomputable def NetAmbient.vel : NetAmbient T V →L[ℝ] Velocity (edgeMeasure T.r) V :=
  WithLp.sndL 2 ℝ (NetPar T V) (Velocity (edgeMeasure T.r) V)

/-- The integration operator. -/
noncomputable def primitive (r : ℕ) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] : Velocity (edgeMeasure r) V →L[ℝ] (Edges r →ᵇ V) :=
  (exists_primitive r V).choose

/-- The value of the integration operator is the integral of the velocity up to the time `τ`. -/
theorem primitive_apply {r : ℕ} (v : Velocity (edgeMeasure r) V) (e : Fin r) (τ : unitInterval) :
    primitive r V v (e, τ) = ∫ σ in Iic τ, v.fn (e, σ) :=
  (exists_primitive r V).choose_spec.1 v e τ

/-- The integration operator is compact. -/
theorem isCompactOperator_primitive (r : ℕ) : IsCompactOperator (primitive r V) :=
  (exists_primitive r V).choose_spec.2

/-- The gap between the end of an edge and its second vertex. -/
noncomputable def netGap (e : Fin T.r) : NetAmbient T V →L[ℝ] V :=
  (NetPar.vertex (T.src e) : NetPar T V →L[ℝ] V) ∘L (NetAmbient.par (T := T) (V := V)) +
    (BoundedContinuousFunction.evalCLM ℝ ((e, 1) : Edges T.r)) ∘L (primitive T.r V) ∘L
      (NetAmbient.vel (T := T) (V := V)) -
    (NetPar.vertex (T.tgt e) : NetPar T V →L[ℝ] V) ∘L (NetAmbient.par (T := T) (V := V))

variable (T V)

/-- The Hilbert space of nets of the type `T`: the edges run from vertex to vertex. -/
def NetSpace : Type := (⨅ e : Fin T.r, (netGap (V := V) e).ker : Submodule ℝ (NetAmbient T V))

noncomputable instance : NormedAddCommGroup (NetSpace T V) :=
  inferInstanceAs (NormedAddCommGroup
    (⨅ e : Fin T.r, (netGap (V := V) e).ker : Submodule ℝ (NetAmbient T V)))

noncomputable instance : InnerProductSpace ℝ (NetSpace T V) :=
  inferInstanceAs (InnerProductSpace ℝ
    (⨅ e : Fin T.r, (netGap (V := V) e).ker : Submodule ℝ (NetAmbient T V)))

instance : CompleteSpace (NetSpace T V) := by
  have h1 : IsClosed ((⨅ e : Fin T.r, (netGap (V := V) e).ker : Submodule ℝ (NetAmbient T V)) :
      Set (NetAmbient T V)) := by
    rw [Submodule.coe_iInf]
    exact isClosed_iInter fun e => (netGap e).isClosed_ker
  exact h1.completeSpace_coe

variable {T V}

/-- The inclusion of the space of nets into the product space. -/
noncomputable def NetSpace.incl : NetSpace T V →L[ℝ] NetAmbient T V :=
  (⨅ e : Fin T.r, (netGap (V := V) e).ker : Submodule ℝ (NetAmbient T V)).subtypeL

theorem NetSpace.norm_incl (u : NetSpace T V) : ‖NetSpace.incl u‖ = ‖u‖ := rfl

/-- The parameters of a net. -/
noncomputable def NetSpace.par : NetSpace T V →L[ℝ] NetPar T V := NetAmbient.par ∘L NetSpace.incl

/-- The velocity of a net. -/
noncomputable def NetSpace.vel : NetSpace T V →L[ℝ] Velocity (edgeMeasure T.r) V :=
  NetAmbient.vel ∘L NetSpace.incl

/-- The square of the norm of a net is the sum for the parameters and the velocity. -/
theorem NetSpace.norm_sq (u : NetSpace T V) :
    ‖u‖ ^ 2 = ‖NetSpace.par u‖ ^ 2 + ‖NetSpace.vel u‖ ^ 2 := by
  rw [← NetSpace.norm_incl]
  exact WithLp.prod_norm_sq_eq_of_L2 (α := NetPar T V) (β := Velocity (edgeMeasure T.r) V)
    (NetSpace.incl u)

/-- The function on the edges that is given by the first vertices and the numbers of the edges. -/
noncomputable def parFun : NetPar T V →L[ℝ] (Edges T.r →ᵇ V × ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => BoundedContinuousFunction.mkOfCompact
        ⟨fun z => (NetPar.vertex (T.src z.1) p, NetPar.logLen z.1 p),
          (continuous_of_discreteTopology (f := fun e : Fin T.r =>
            (NetPar.vertex (T.src e) p, NetPar.logLen e p))).comp continuous_fst⟩
      map_add' := fun p q => by ext z <;> simp
      map_smul' := fun c p => by ext z <;> simp }

theorem parFun_apply (p : NetPar T V) (z : Edges T.r) :
    parFun p z = (NetPar.vertex (T.src z.1) p, NetPar.logLen z.1 p) := rfl

/-- Pointwise inclusion of a function with values in `V` into `V × ℝ`. -/
noncomputable def inclFun (r : ℕ) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    (Edges r →ᵇ V) →L[ℝ] (Edges r →ᵇ V × ℝ) :=
  (ContinuousLinearMap.inl ℝ V ℝ).compLeftContinuousBounded (Edges r)

theorem inclFun_apply {r : ℕ} (h : Edges r →ᵇ V) (z : Edges r) : inclFun r V h z = (h z, 0) := rfl

/-- The curves of a net and the numbers of its edges, as a continuous function on the edges. -/
noncomputable def NetSpace.base : NetSpace T V →L[ℝ] (Edges T.r →ᵇ V × ℝ) :=
  (parFun (T := T) (V := V)) ∘L (NetSpace.par (T := T) (V := V)) +
    (inclFun T.r V) ∘L (primitive T.r V) ∘L (NetSpace.vel (T := T) (V := V))

/-- The curves and the numbers of the edges depend on the net through a compact map. -/
theorem NetSpace.isCompactOperator_base :
    IsCompactOperator (NetSpace.base : NetSpace T V →L[ℝ] (Edges T.r →ᵇ V × ℝ)) := by
  have h0 : ProperSpace (NetPar T V) := FiniteDimensional.proper ℝ _
  have h1 : IsCompactOperator (parFun (T := T) (V := V)) :=
    isCompactOperator_of_locallyCompactSpace_rng _
  have h2 : IsCompactOperator ((inclFun T.r V) ∘L (primitive T.r V)) :=
    (isCompactOperator_primitive T.r).clm_comp (inclFun T.r V)
  exact (h1.comp_clm NetSpace.par).add (h2.comp_clm NetSpace.vel)

/-- The curve of a net: the edge `e` at the time `τ`. -/
noncomputable def NetSpace.pos (u : NetSpace T V) (z : Edges T.r) : V := (NetSpace.base u z).1

/-- The number of the edge `e` of a net. -/
noncomputable def NetSpace.len (u : NetSpace T V) (e : Fin T.r) : ℝ :=
  NetPar.logLen e (NetSpace.par u)

theorem NetSpace.base_apply (u : NetSpace T V) (z : Edges T.r) :
    NetSpace.base u z = (u.pos z, u.len z.1) := by
  refine Prod.ext rfl ?_
  change NetPar.logLen z.1 (NetSpace.par u) + 0 = _
  rw [add_zero]; rfl

/-- The curve of an edge is the first vertex plus the integral of the velocity. -/
theorem NetSpace.pos_eq (u : NetSpace T V) (e : Fin T.r) (τ : unitInterval) :
    u.pos (e, τ) = NetPar.vertex (T.src e) (NetSpace.par u) +
      ∫ σ in Iic τ, (NetSpace.vel u).fn (e, σ) := by
  rw [← primitive_apply]; rfl

/-- The edges of a net end in their second vertices. -/
theorem NetSpace.pos_one (u : NetSpace T V) (e : Fin T.r) :
    u.pos (e, 1) = NetPar.vertex (T.tgt e) (NetSpace.par u) := by
  have h1 : NetSpace.incl u ∈ (netGap (V := V) e).ker :=
    (Submodule.mem_iInf _).1 (Subtype.property (p := fun x => x ∈
      (⨅ e : Fin T.r, (netGap (V := V) e).ker : Submodule ℝ (NetAmbient T V))) u) e
  have h2 : netGap e (NetSpace.incl u) = 0 := h1
  have h3 : u.pos (e, 1) - NetPar.vertex (T.tgt e) (NetSpace.par u) = 0 := h2
  exact sub_eq_zero.1 h3

/-- A net from its parameters and velocities. -/
theorem NetSpace.exists_of (p : NetPar T V) (v : Velocity (edgeMeasure T.r) V)
    (h : ∀ e, NetPar.vertex (T.src e) p + ∫ σ, v.fn (e, σ) = NetPar.vertex (T.tgt e) p) :
    ∃ u : NetSpace T V, NetSpace.par u = p ∧ NetSpace.vel u = v := by
  let x : NetAmbient T V := WithLp.toLp 2 (p, v)
  have hx : x ∈ (⨅ e : Fin T.r, (netGap (V := V) e).ker : Submodule ℝ (NetAmbient T V)) := by
    rw [Submodule.mem_iInf]
    intro e
    have h1 : netGap e x = NetPar.vertex (T.src e) p + primitive T.r V v (e, 1) -
      NetPar.vertex (T.tgt e) p := rfl
    have h2 : (Iic (1 : unitInterval)) = univ := by
      ext τ; simp [unitInterval.le_one']
    rw [LinearMap.mem_ker]
    change netGap e x = 0
    rw [h1, primitive_apply, h2, Measure.restrict_univ, h e, sub_self]
  exact ⟨⟨x, hx⟩, rfl, rfl⟩

instance : SecondCountableTopology (NetSpace T V) := by
  have h0 : ProperSpace V := FiniteDimensional.proper ℝ V
  have h0' : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
  have h0'' : IsSeparable (edgeMeasure T.r) := isSeparable_of_sigmaFinite _
  have h1 : SecondCountableTopology (Velocity (edgeMeasure T.r) V) :=
    inferInstanceAs (SecondCountableTopology (Lp V 2 (edgeMeasure T.r)))
  have h2 : SecondCountableTopology (NetPar T V) :=
    have : ProperSpace (NetPar T V) := FiniteDimensional.proper ℝ _
    inferInstance
  have h3 : Topology.IsInducing fun u : NetSpace T V => (NetSpace.par u, NetSpace.vel u) := by
    have h4 : Topology.IsInducing (NetSpace.incl (T := T) (V := V)) :=
      Topology.IsInducing.subtypeVal
    exact (WithLp.prodContinuousLinearEquiv 2 ℝ (NetPar T V)
      (Velocity (edgeMeasure T.r) V)).toHomeomorph.isInducing.comp h4
  exact h3.secondCountableTopology

end Space

end DistinctAreas
