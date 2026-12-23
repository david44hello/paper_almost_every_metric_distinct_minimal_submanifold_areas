/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Network.Space
public import DistinctAreas.Network.Gradient

/-!
# The energy of a net

For a field `K` of bilinear forms on a Euclidean space `V` and a net `u` with the curves `c_e`, the
velocities `v_e` and the numbers `a_e` we study
`netEnergy K u = ∑_e (1/2) (exp (-a_e) ∫ K (c_e) (v_e, v_e) + exp a_e)`.
At a critical point the edges have constant speed `exp a_e`, and the energy is the length of the
net. For a smooth path of fields the energy is a smooth function of the time and the net, and its
gradient is a Fredholm map.
-/

@[expose] public section

open scoped Topology BoundedContinuousFunction ENNReal ContDiff
open MeasureTheory Set ContinuousLinearMap Metric

set_option linter.unusedSectionVars false

namespace DistinctAreas

variable {T : NetType} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- The part of the energy of a net that depends on the field of bilinear forms. -/
noncomputable def netForm (K : V → BForm V) (u : NetSpace T V) : ℝ :=
  ∫ z, (Real.exp (-u.len z.1) / 2) *
    BForm.bil (K (u.pos z)) ((NetSpace.vel u).fn z) ((NetSpace.vel u).fn z) ∂(edgeMeasure T.r)

/-- The part of the energy of a net that depends on the numbers of the edges only. -/
noncomputable def netLength (u : NetSpace T V) : ℝ :=
  ∫ z, Real.exp (u.len z.1) / 2 ∂(edgeMeasure T.r)

/-- The energy of a net. -/
noncomputable def netEnergy (K : V → BForm V) (u : NetSpace T V) : ℝ := netForm K u + netLength u

/-- The gradient of the energy of a net. -/
noncomputable def netGrad (K : V → BForm V) (u : NetSpace T V) : NetSpace T V →L[ℝ] ℝ :=
  fderiv ℝ (netEnergy K) u

/-! ### The energy for a smooth path of fields -/

section Path

/-- The coefficient of the quadratic part, as a function of the time, the position and the number of
the edge. -/
noncomputable def coeffForm (Γ : ℝ × V → BForm V) (x : ℝ × V × ℝ) : BForm V :=
  (Real.exp (-x.2.2) / 2) • Γ (x.1, x.2.1)

/-- The density of the part that depends on the numbers of the edges. -/
noncomputable def coeffLength (x : ℝ × V × ℝ) : ℝ := Real.exp x.2.2 / 2

theorem contDiff_coeffForm {Γ : ℝ × V → BForm V} (hΓ : ContDiff ℝ ∞ Γ) :
    ContDiff ℝ ∞ (coeffForm Γ) := by
  unfold coeffForm
  have h1 : ContDiff ℝ ∞ fun x : ℝ × V × ℝ => (x.1, x.2.1) := by fun_prop
  have h2 : ContDiff ℝ ∞ fun x : ℝ × V × ℝ => Real.exp (-x.2.2) / 2 := by fun_prop
  exact h2.smul (hΓ.comp h1)

theorem contDiff_coeffLength : ContDiff ℝ ∞ (coeffLength (V := V)) := by
  unfold coeffLength; fun_prop

variable (V) in
/-- The time and a function on the edges as one function on the edges. -/
noncomputable def withTime (r : ℕ) : ℝ × (Edges r →ᵇ V × ℝ) →L[ℝ] (Edges r →ᵇ ℝ × V × ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun p => BoundedContinuousFunction.ofNormedAddCommGroup (fun z => (p.1, p.2 z))
        (continuous_const.prodMk p.2.continuous) ‖p‖ fun z =>
          max_le (norm_fst_le p) ((p.2.norm_coe_le_norm z).trans (norm_snd_le p))
      map_add' := fun p q => by ext z <;> simp
      map_smul' := fun c p => by ext z <;> simp } 1 fun p => by
    rw [one_mul]
    refine (BoundedContinuousFunction.norm_le (norm_nonneg p)).2 fun z => ?_
    exact max_le (norm_fst_le p) ((p.2.norm_coe_le_norm z).trans (norm_snd_le p))

theorem withTime_apply {r : ℕ} (p : ℝ × (Edges r →ᵇ V × ℝ)) (z : Edges r) :
    withTime V r p z = (p.1, p.2 z) := rfl

variable (T) in
/-- The coefficient of the quadratic part as a function on the edges. -/
noncomputable def formField {Γ : ℝ × V → BForm V} (hΓ : ContDiff ℝ ∞ Γ)
    (x : ℝ × (Edges T.r →ᵇ V × ℝ)) : Edges T.r →ᵇ BForm V :=
  superpose (contDiff_coeffForm hΓ).continuous (withTime V T.r x)

variable (T V) in
/-- The part of the energy that depends on the numbers of the edges, as a function on the space of
continuous functions. -/
noncomputable def lengthField (x : ℝ × (Edges T.r →ᵇ V × ℝ)) : ℝ :=
  integralMap (edgeMeasure T.r) (superpose (contDiff_coeffLength (V := V)).continuous
    (withTime V T.r x))

variable {Γ : ℝ × V → BForm V} (hΓ : ContDiff ℝ ∞ Γ)

theorem contDiff_formField : ContDiff ℝ ∞ (formField T hΓ) :=
  (contDiff_superpose (contDiff_coeffForm hΓ)).comp (withTime V T.r).contDiff

theorem contDiff_lengthField : ContDiff ℝ ∞ (lengthField T V) := by
  have h1 : ContDiff ℝ ∞ (integralMap (edgeMeasure T.r)) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := Edges T.r →ᵇ ℝ) (F := ℝ) _
  exact h1.comp ((contDiff_superpose contDiff_coeffLength).comp (withTime V T.r).contDiff)

theorem mapsTo_withTime (r : ℕ) (R : ℝ) :
    MapsTo (withTime V r) (closedBall 0 R) (closedBall 0 (‖withTime V r‖ * R)) := fun p hp => by
  have hp' : ‖p‖ ≤ R := by simpa using hp
  simpa using (withTime V r).le_opNorm_of_le hp'

theorem c1lip_formField (R : ℝ) : C1Lip (formField T hΓ) (closedBall 0 R) :=
  (c1lip_superpose (contDiff_coeffForm hΓ) _).comp (c1lip_clm (withTime V T.r) isBounded_closedBall)
    (mapsTo_withTime T.r R)

theorem c1lip_lengthField (R : ℝ) : C1Lip (lengthField T V) (closedBall 0 R) := by
  have h1 := (c1lip_superpose (Z := Edges T.r) (contDiff_coeffLength (V := V))
    (‖withTime V T.r‖ * R)).comp (c1lip_clm (withTime V T.r) isBounded_closedBall)
    (mapsTo_withTime T.r R)
  obtain ⟨C, -, h2, -⟩ := h1.1
  exact (c1lip_clm (integralMap (edgeMeasure T.r)) (isBounded_closedBall (x := 0) (r := C))).comp h1
    fun x hx => by simpa using h2 x hx

variable (T) in
/-- The energy of a net along a path of fields. -/
noncomputable def pathNetEnergy (p : ℝ × NetSpace T V) : ℝ :=
  pathEnergy (quadForm (edgeMeasure T.r)) NetSpace.base NetSpace.vel (formField T hΓ)
    (lengthField T V) p

/-- The quadratic part of the energy as a quadratic form on the velocities. -/
theorem quadForm_formField (p : ℝ × NetSpace T V) :
    quadForm (edgeMeasure T.r) (formField T hΓ (p.1, NetSpace.base p.2)) (NetSpace.vel p.2)
      (NetSpace.vel p.2) = netForm (fun c => Γ (p.1, c)) p.2 := by
  rw [quadForm_apply, netForm]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  have h1 : formField T hΓ (p.1, NetSpace.base p.2) z =
      (Real.exp (-p.2.len z.1) / 2) • Γ (p.1, p.2.pos z) := by
    change coeffForm Γ (p.1, NetSpace.base p.2 z) = _
    rw [NetSpace.base_apply]; rfl
  simp only [h1, map_smul, smul_apply, smul_eq_mul]

/-- The energy along a path of fields at the time `t` is the energy for the field at this time. -/
theorem pathNetEnergy_eq (p : ℝ × NetSpace T V) :
    pathNetEnergy T hΓ p = netEnergy (fun c => Γ (p.1, c)) p.2 := by
  change quadForm (edgeMeasure T.r) (formField T hΓ (p.1, NetSpace.base p.2)) (NetSpace.vel p.2)
    (NetSpace.vel p.2) + lengthField T V (p.1, NetSpace.base p.2) = _
  rw [quadForm_formField, netEnergy]
  congr 1
  rw [lengthField, integralMap_apply, netLength]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  change coeffLength (p.1, NetSpace.base p.2 z) = _
  rw [NetSpace.base_apply]; rfl

/-- The energy is a smooth function of the time and the net. -/
theorem contDiff_pathNetEnergy : ContDiff ℝ ∞ (pathNetEnergy T hΓ) :=
  contDiff_pathEnergy _ _ _ (contDiff_formField hΓ) contDiff_lengthField

/-- The energy is bounded and Lipschitz on balls, together with its derivative. -/
theorem c1lip_pathNetEnergy (R : ℝ) : C1Lip (pathNetEnergy T hΓ) (closedBall 0 R) :=
  c1lip_pathEnergy _ _ _ (c1lip_formField hΓ) c1lip_lengthField R

/-- The gradient along a path of fields at the time `t` is the gradient for the field at this
time. -/
theorem uGrad_pathNetEnergy (p : ℝ × NetSpace T V) :
    uGrad (pathNetEnergy T hΓ) p = netGrad (fun c => Γ (p.1, c)) p.2 := by
  rw [show p = (p.1, p.2) from rfl, uGrad_eq (contDiff_pathNetEnergy hΓ), netGrad]
  congr 1
  funext w
  exact pathNetEnergy_eq hΓ (p.1, w)

/-- The time derivative of the energy. -/
theorem fderiv_pathNetEnergy_time {Γ' : ℝ × V → BForm V}
    (hd : ∀ (t : ℝ) (c : V), HasDerivAt (fun s => Γ (s, c)) (Γ' (t, c)) t) (p : ℝ × NetSpace T V) :
    fderiv ℝ (pathNetEnergy T hΓ) p (1, 0) = netForm (fun c => Γ' (p.1, c)) p.2 := by
  have hdiff : ∀ x, DifferentiableAt ℝ (pathNetEnergy T hΓ) x :=
    (contDiff_pathNetEnergy hΓ).differentiable (by simp)
  have h1 : HasDerivAt (fun s => pathNetEnergy T hΓ (s, p.2))
      (fderiv ℝ (pathNetEnergy T hΓ) p (1, 0)) p.1 := by
    have h2 : HasFDerivAt (fun s : ℝ => pathNetEnergy T hΓ (s, p.2))
        (fderiv ℝ (pathNetEnergy T hΓ) p ∘L inl ℝ ℝ (NetSpace T V)) p.1 :=
      (hdiff (p.1, p.2)).hasFDerivAt.comp p.1 (hasFDerivAt_prodMk_left p.1 p.2)
    exact h2.hasDerivAt
  let X := Edges T.r →ᵇ V × ℝ
  let D : Edges T.r →ᵇ BForm V := fderiv ℝ (formField T hΓ) (p.1, NetSpace.base p.2) (1, 0)
  have hD : ∀ z, D z = (Real.exp (-p.2.len z.1) / 2) • Γ' (p.1, p.2.pos z) := by
    intro z
    have h3 : HasFDerivAt (fun s : ℝ => formField T hΓ (s, NetSpace.base p.2))
        (fderiv ℝ (formField T hΓ) (p.1, NetSpace.base p.2) ∘L inl ℝ ℝ X) p.1 :=
      ((contDiff_formField hΓ).differentiable (by simp) _).hasFDerivAt.comp p.1
        (hasFDerivAt_prodMk_left p.1 (NetSpace.base p.2))
    have h4 := ((BoundedContinuousFunction.evalCLM ℝ z).hasFDerivAt.comp p.1 h3).hasDerivAt
    have h5 : HasDerivAt (fun s : ℝ => (Real.exp (-p.2.len z.1) / 2) • Γ (s, p.2.pos z))
        ((Real.exp (-p.2.len z.1) / 2) • Γ' (p.1, p.2.pos z)) p.1 :=
      (hd p.1 _).fun_const_smul _
    refine h4.unique (h5.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_))
    change coeffForm Γ (s, NetSpace.base p.2 z) = _
    rw [NetSpace.base_apply]; rfl
  have h6 : HasDerivAt (fun s => pathNetEnergy T hΓ (s, p.2))
      (quadForm (edgeMeasure T.r) D (NetSpace.vel p.2) (NetSpace.vel p.2)) p.1 := by
    have h3 : HasFDerivAt (fun s : ℝ => formField T hΓ (s, NetSpace.base p.2))
        (fderiv ℝ (formField T hΓ) (p.1, NetSpace.base p.2) ∘L inl ℝ ℝ X) p.1 :=
      ((contDiff_formField hΓ).differentiable (by simp) _).hasFDerivAt.comp p.1
        (hasFDerivAt_prodMk_left p.1 (NetSpace.base p.2))
    let ev : (Edges T.r →ᵇ BForm V) →L[ℝ] ℝ :=
      evalQuad (quadForm (edgeMeasure T.r)) (NetSpace.vel p.2)
    have h9 := ((ev.hasFDerivAt.comp p.1 h3).hasDerivAt).add_const
      (lengthField T V (p.1, NetSpace.base p.2))
    refine h9.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
    change ev (formField T hΓ (s, NetSpace.base p.2)) + lengthField T V (s, NetSpace.base p.2) = _
    congr 1
  rw [h1.unique h6, quadForm_apply, netForm]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp only [hD, map_smul, smul_apply, smul_eq_mul]

/-- **The gradient of the energy is a Fredholm map** at all nets, for a smooth path of fields of
symmetric bilinear forms that is uniformly positive at the given time. -/
theorem isFredholm_netGrad (p : ℝ × NetSpace T V)
    (hsymm : ∀ x a b, BForm.bil (Γ x) a b = BForm.bil (Γ x) b a) {c : ℝ} (hc : 0 < c)
    (hpos : ∀ x a, c * ‖a‖ ^ 2 ≤ BForm.bil (Γ (p.1, x)) a a) :
    (fderiv ℝ (uGrad (pathNetEnergy T hΓ)) p ∘L inr ℝ ℝ (NetSpace T V)).IsFredholm := by
  obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ e, p.2.len e ≤ R := by
    obtain ⟨R, hR⟩ := (finite_range fun e => p.2.len e).bddAbove
    exact ⟨R, fun e => hR (mem_range_self e)⟩
  let d : ℝ := c * Real.exp (-R)
  have hd : 0 < d := by positivity
  refine isFredholm_pathEnergy _ _ _ (contDiff_formField hΓ) contDiff_lengthField ?_
    NetSpace.isCompactOperator_base NetSpace.par p (lt_min hd one_pos) fun u => ?_
  · intro x a b
    refine quadForm_symm _ (fun z a b => ?_) a b
    change BForm.bil (coeffForm Γ _) a b = BForm.bil (coeffForm Γ _) b a
    simp only [coeffForm, map_smul, smul_apply]
    rw [hsymm]
  · have h1 : d / 2 * ‖NetSpace.vel u‖ ^ 2 ≤ quadForm (edgeMeasure T.r)
        (formField T hΓ (p.1, NetSpace.base p.2)) (NetSpace.vel u) (NetSpace.vel u) := by
      refine quadForm_lower _ (fun z a => ?_) _
      have h2 : BForm.bil (formField T hΓ (p.1, NetSpace.base p.2) z) a a =
          (Real.exp (-p.2.len z.1) / 2) * BForm.bil (Γ (p.1, p.2.pos z)) a a := by
        change BForm.bil (coeffForm Γ (p.1, NetSpace.base p.2 z)) a a = _
        rw [NetSpace.base_apply]
        simp [coeffForm]
      rw [h2]
      have h3 : Real.exp (-R) ≤ Real.exp (-p.2.len z.1) := Real.exp_le_exp.2 (by linarith [hR z.1])
      calc d / 2 * ‖a‖ ^ 2 = (Real.exp (-R) / 2) * (c * ‖a‖ ^ 2) := by ring
        _ ≤ (Real.exp (-p.2.len z.1) / 2) * BForm.bil (Γ (p.1, p.2.pos z)) a a := by
          gcongr
          exact hpos _ _
    have h4 := NetSpace.norm_sq u
    have h5 : min d 1 * ‖NetSpace.vel u‖ ^ 2 ≤ d * ‖NetSpace.vel u‖ ^ 2 := by
      gcongr; exact min_le_left _ _
    have h6 : min d 1 * ‖NetSpace.par u‖ ^ 2 ≤ 1 * ‖NetSpace.par u‖ ^ 2 := by
      gcongr; exact min_le_right _ _
    rw [h4, mul_add]
    linarith

end Path

end DistinctAreas
