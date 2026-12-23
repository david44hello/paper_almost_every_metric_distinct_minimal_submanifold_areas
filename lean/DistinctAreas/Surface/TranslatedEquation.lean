/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Surface.Translation
public import DistinctAreas.Surface.LagrangianGrad
import all DistinctAreas.Surface.LagrangianGrad

/-!
# The translated Euler-Lagrange equation

The gradient of a functional with a smooth Lagrangian is a smooth function `b` of the point and the
second jet. So for the translations `κ_s` of `S` there is a smooth map `H (s, v)` with
`H (0, v) = G v` for the gradient `G`, and `G u = 0` gives `H (s, u ∘ κ_s) = 0` for small `s`. We
also prove that `u ∘ κ_s` is an element of the space of jets, and that it converges to `u` for
`s → 0`.
-/

@[expose] public section

open scoped Manifold ContDiff Topology BoundedContinuousFunction
open MeasureTheory Set Filter Metric

namespace DistinctAreas

section Superposition

variable {X : Type} [MetricSpace X] {β : ℝ} {P A C V E : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Superposition with a vector as parameter.** For a smooth function `Θ (s, z, ξ)`, a fixed
Hölder function `κ` and a bounded operator `J` into a Hölder space, the map
`(s, v) ↦ Θ (s, κ (·), J v (·))` is smooth. -/
theorem exists_superpose_vector (hβ : 0 < β) (κ : Holder X β C) (J : E →L[ℝ] Holder X β A)
    {Θ : P × (C × A) → V} (hΘ : ContDiff ℝ ∞ Θ) :
    ∃ H : P × E → Holder X β V, ContDiff ℝ ∞ H ∧
      ∀ s v x, (H (s, v)).1.1 x = Θ (s, (κ.1.1 x, (J v).1.1 x)) := by
  let T : P × E →ₗ[ℝ] X → P × (C × A) :=
    { toFun := fun p x => (p.1, (0, (J p.2).1.1 x))
      map_add' := fun p q => by
        funext x
        refine Prod.ext rfl (Prod.ext (add_zero (0 : C)).symm ?_)
        change (J (p.2 + q.2)).1.1 x = (J p.2).1.1 x + (J q.2).1.1 x
        rw [map_add]
        rfl
      map_smul' := fun c p => by
        funext x
        refine Prod.ext rfl (Prod.ext (smul_zero c).symm ?_)
        change (J (c • p.2)).1.1 x = c • (J p.2).1.1 x
        rw [map_smul]
        rfl }
  have hT : ∀ p, HBd β ((1 + ‖J‖) * ‖p‖) (T p) univ := by
    intro p
    have h1 : 0 ≤ ‖J‖ * ‖p‖ := by positivity
    have h2 : 0 ≤ ‖p‖ := norm_nonneg p
    have h3 : HBd β ((1 + ‖J‖) * ‖p‖) (fun _ : X => p.1) univ := by
      refine ⟨fun x _ => ?_, fun x _ y _ => ?_⟩
      · linarith [norm_fst_le p]
      · rw [sub_self, norm_zero]
        have := Real.rpow_nonneg (dist_nonneg (x := x) (y := y)) β
        positivity
    have h4 : HBd β ((1 + ‖J‖) * ‖p‖) (fun _ : X => (0 : C)) univ :=
      hbd_zero.mono (by positivity)
    have h5 : HBd β ((1 + ‖J‖) * ‖p‖) (fun x => (J p.2).1.1 x) univ := by
      refine (Holder.hbd (J p.2) univ).mono ((J.le_opNorm _).trans ?_)
      have := mul_le_mul_of_nonneg_left (norm_snd_le p) (norm_nonneg J)
      linarith
    exact h3.prodMk (h4.prodMk h5)
  obtain ⟨L, hL⟩ := exists_clm_holder hβ T (by positivity) hT
  obtain ⟨c, hc⟩ := exists_holder_of_hbd hβ ((Holder.hbd κ univ).clm
    (ContinuousLinearMap.inr ℝ P (C × A) ∘L ContinuousLinearMap.inl ℝ C A))
  obtain ⟨H, hH, hHv⟩ := exists_contDiff_holder_superpose (X := X) (β := β) hΘ
  refine ⟨fun p => H (L p + c), hH.comp (L.contDiff.add contDiff_const), fun s v x => ?_⟩
  rw [hHv]
  have h1 : (L (s, v) + c).1.1 x = (L (s, v)).1.1 x + c.1.1 x := rfl
  rw [h1, hL, hc]
  congr 1
  change ((s, (0, (J v).1.1 x)) : P × (C × A)) + (0, (κ.1.1 x, 0)) = _
  simp

end Superposition

namespace Ambient

variable {m N : ℕ} {S : ClosedManifold m} (B : Ambient S)

/-- The embedding as an element of the Hölder space. -/
theorem exists_hol_e : ∃ κ : B.Hol (Eu B.N), ∀ x : B.Pt, κ.1.1 x = B.e.1 x :=
  B.exists_hol ⟨B.e.1, B.e.2.1⟩

/-- A smooth function of a parameter and the second jet gives a smooth map into the Hölder space. -/
theorem exists_superpose_jet {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {Θ : Eu B.N × (Eu B.N × Jet2 B.N (Eu N)) → V} (hΘ : ContDiff ℝ ∞ Θ) :
    ∃ H : Eu B.N × B.JetSpace (Eu N) → B.Hol V, ContDiff ℝ ∞ H ∧
      ∀ s v (x : B.Pt), (H (s, v)).1.1 x = Θ (s, (B.e.1 x, B.jetAt v x)) := by
  obtain ⟨κ, hκ⟩ := B.exists_hol_e
  obtain ⟨H, hH, hHv⟩ := exists_superpose_vector holderExp_pos κ (B.jetIncl (Eu N)) hΘ
  refine ⟨H, hH, fun s v x => ?_⟩
  rw [hHv, hκ]
  rfl

/-- A smooth function of a parameter and a point gives a smooth family of Hölder functions. -/
theorem exists_superpose_point {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {Θ : Eu B.N × Eu B.N → V} (hΘ : ContDiff ℝ ∞ Θ) :
    ∃ H : Eu B.N → B.Hol V, ContDiff ℝ ∞ H ∧ ∀ s (x : B.Pt), (H s).1.1 x = Θ (s, B.e.1 x) := by
  obtain ⟨κ, hκ⟩ := B.exists_hol_e
  obtain ⟨H, hH, hHv⟩ := exists_superpose_vector (P := Eu B.N) (A := ℝ) (E := ℝ) holderExp_pos κ 0
    (Θ := fun p => Θ (p.1, p.2.1)) (hΘ.comp (contDiff_fst.prodMk contDiff_snd.fst))
  refine ⟨fun s => H (s, 0), hH.comp (contDiff_id.prodMk contDiff_const), fun s x => ?_⟩
  rw [hHv, hκ]

/-! ### The translated jets -/

variable {B}

/-- The two linear maps between the jets of `u` and of `u ∘ κ_s` are inverse to each other on
jets. -/
theorem IsShift.shiftJetInv_shiftJet {s : Eu B.N} (hs : B.IsShift s) (u : B.JetSpace (Eu N))
    (x : S) : B.shiftJetInv (Eu N) (s, B.e.1 x) (B.shiftJet (Eu N) (s, B.e.1 x)
      (B.jetAt u (B.ρ (B.e.1 x + s)))) = B.jetAt u (B.ρ (B.e.1 x + s)) := by
  refine (B.denseRange_toJet (W := Eu N)).induction_on (p := fun u =>
    B.shiftJetInv (Eu N) (s, B.e.1 x) (B.shiftJet (Eu N) (s, B.e.1 x)
      (B.jetAt u (B.ρ (B.e.1 x + s)))) = B.jetAt u (B.ρ (B.e.1 x + s))) u ?_ fun φ => ?_
  · have h1 := B.continuous_jetAt_left (W := Eu N) (B.ρ (B.e.1 x + s))
    exact isClosed_eq ((ContinuousLinearMap.continuous _).comp
      ((ContinuousLinearMap.continuous _).comp h1)) h1
  · obtain ⟨ψ, hψ⟩ := B.exists_shift hs φ
    obtain ⟨h1, h2⟩ := hs.jet2_eq hψ x
    rw [B.jetAt_toJet φ (B.ρ (B.e.1 x + s)), ← h1, ← h2]

variable (B)

theorem isShift_zero : B.IsShift 0 := B.eventually_isShift.self_of_nhds

/-- For `s = 0` both linear maps are the identity on jets. -/
theorem shiftJet_zero (u : B.JetSpace (Eu N)) (x : S) :
    B.shiftJet (Eu N) (0, B.e.1 x) (B.jetAt u x) = B.jetAt u x ∧
      B.shiftJetInv (Eu N) (0, B.e.1 x) (B.jetAt u x) = B.jetAt u x := by
  have h1 := B.continuous_jetAt_left (W := Eu N) x
  refine (B.denseRange_toJet (W := Eu N)).induction_on (p := fun u =>
    B.shiftJet (Eu N) (0, B.e.1 x) (B.jetAt u x) = B.jetAt u x ∧
      B.shiftJetInv (Eu N) (0, B.e.1 x) (B.jetAt u x) = B.jetAt u x) u ?_ fun φ => ?_
  · exact (isClosed_eq ((ContinuousLinearMap.continuous _).comp h1) h1).inter
      (isClosed_eq ((ContinuousLinearMap.continuous _).comp h1) h1)
  · have h2 := B.isShift_zero.jet2_eq (φ := φ) (ψ := φ)
      (fun x => by rw [add_zero, B.retract]) x
    rw [add_zero, B.retract] at h2
    rw [B.jetAt_toJet φ x]
    exact ⟨h2.1.symm, h2.2.symm⟩

/-- The points `κ_s x` have a common Lipschitz constant. -/
theorem exists_shift_lip : ∃ C : ℝ, 0 ≤ C ∧ ∀ s, B.IsShift s → ∀ x y : B.Pt,
    @dist B.Pt _ (B.ρ (B.e.1 x + s)) (B.ρ (B.e.1 y + s)) ≤ C * dist x y := by
  have h1 : HasCompactSupport B.foot := B.cutoff_compact.smul_right
  obtain ⟨C, hC⟩ := B.contDiff_foot.lipschitzWith_of_hasCompactSupport h1 (by simp)
  refine ⟨C, C.2, fun s hs x y => ?_⟩
  have h2 := hC.dist_le_mul (B.e.1 x + s) (B.e.1 y + s)
  rw [B.foot_of_mem (hs x).1, B.foot_of_mem (hs y).1, dist_add_right] at h2
  exact h2

/-- **The operators `u ↦ u ∘ κ_s`** on the space of jets are uniformly bounded for small `s`. -/
theorem exists_shiftOp : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s in 𝓝 (0 : Eu B.N), B.IsShift s ∧
    ∃ T : B.JetSpace (Eu N) →L[ℝ] B.JetSpace (Eu N), (∀ u, ‖T u‖ ≤ C * ‖u‖) ∧
      ∀ (u : B.JetSpace (Eu N)) (x : S), B.jetAt (T u) x =
        B.shiftJet (Eu N) (s, B.e.1 x) (B.jetAt u (B.ρ (B.e.1 x + s))) := by
  obtain ⟨C₁, hC₁, hlip⟩ := B.exists_shift_lip
  obtain ⟨H, hH, hHv⟩ := B.exists_superpose_point (B.contDiff_shiftJet (W := Eu N))
  set C₂ := ‖H 0‖ + 1 with hC₂
  set C₃ := 1 + C₁ ^ holderExp with hC₃
  have hC₃0 : 0 ≤ C₁ ^ holderExp := Real.rpow_nonneg hC₁ _
  let I := ContinuousLinearMap.id ℝ (Jet2 B.N (Eu N) →L[ℝ] Jet2 B.N (Eu N))
  set C := 2 * (‖I‖ * C₂ * C₃) with hC
  have hC0 : 0 ≤ C := by positivity
  have h1 : ∀ᶠ s in 𝓝 (0 : Eu B.N), ‖H s‖ < C₂ :=
    hH.continuous.norm.continuousAt.eventually (gt_mem_nhds (lt_add_one _))
  refine ⟨C, hC0, (B.eventually_isShift.and h1).mono fun s hs => ⟨hs.1, ?_⟩⟩
  obtain ⟨hs, hs2⟩ := hs
  let T : B.JetSpace (Eu N) →ₗ[ℝ] B.Pt → Jet2 B.N (Eu N) :=
    { toFun := fun u x => B.shiftJet (Eu N) (s, B.e.1 x) (B.jetAt u (B.ρ (B.e.1 x + s)))
      map_add' := fun u v => by
        funext x
        exact map_add (B.shiftJet (Eu N) (s, B.e.1 x)) _ _
      map_smul' := fun c u => by
        funext x
        exact map_smul (B.shiftJet (Eu N) (s, B.e.1 x)) _ _ }
  have hT : ∀ u, HBd holderExp (C * ‖u‖) (T u) univ := by
    intro u
    have h2 : HBd holderExp C₂ (fun x : B.Pt => B.shiftJet (Eu N) (s, B.e.1 x)) univ :=
      ((Holder.hbd (H s) univ).mono hs2.le).congr fun x _ => (hHv s x).symm
    have h3 : HBd holderExp (C₃ * ‖u‖)
        (fun x : B.Pt => B.jetAt u (B.ρ (B.e.1 x + s))) univ := by
      have hu := B.jetAt_hbd u
      have hu0 := norm_nonneg u
      refine ⟨fun x _ => (hu.1 _ (mem_univ _)).trans ?_, fun x _ y _ =>
        (hu.2 _ (mem_univ _) _ (mem_univ _)).trans ?_⟩
      · have := mul_nonneg hC₃0 hu0
        linarith [show C₃ * ‖u‖ = ‖u‖ + C₁ ^ holderExp * ‖u‖ by rw [hC₃]; ring]
      · have h4 : @dist B.Pt _ (B.ρ (B.e.1 x + s)) (B.ρ (B.e.1 y + s)) ^ holderExp ≤
            C₁ ^ holderExp * dist x y ^ holderExp := by
          rw [← Real.mul_rpow hC₁ dist_nonneg]
          exact Real.rpow_le_rpow dist_nonneg (hlip s hs x y) holderExp_pos.le
        have h5 : 0 ≤ dist x y ^ holderExp := Real.rpow_nonneg dist_nonneg _
        calc _ ≤ ‖u‖ * (C₁ ^ holderExp * dist x y ^ holderExp) := by gcongr
          _ ≤ ‖u‖ * (C₁ ^ holderExp * dist x y ^ holderExp) + ‖u‖ * dist x y ^ holderExp :=
            le_add_of_nonneg_right (by positivity)
          _ = _ := by rw [hC₃]; ring
    have h6 := HBd.bilinear I h2 h3
    refine HBd.mono h6 (le_of_eq ?_)
    rw [hC]
    ring
  obtain ⟨L, hL⟩ := exists_clm_holder holderExp_pos T hC0 hT
  have hcl : IsClosed (B.jetSubmodule (Eu N) : Set (B.Hol (Jet2 B.N (Eu N)))) :=
    Submodule.isClosed_topologicalClosure _
  have hmem : ∀ u, L u ∈ B.jetSubmodule (Eu N) := by
    intro u
    refine (B.denseRange_toJet (W := Eu N)).induction_on
      (p := fun u => L u ∈ B.jetSubmodule (Eu N)) u (hcl.preimage L.continuous) fun φ => ?_
    obtain ⟨ψ, hψ⟩ := B.exists_shift hs φ
    refine Submodule.le_topologicalClosure _ ⟨ψ, B.hol_ext fun x => ?_⟩
    rw [hL]
    refine (B.hol_apply (B.jetS (W := Eu N) ψ) x).trans ((hs.jet2_eq hψ x).1.trans ?_)
    exact congrArg (B.shiftJet (Eu N) (s, B.e.1 x)) (B.jetAt_toJet φ _).symm
  refine ⟨L.codRestrict (B.jetSubmodule (Eu N)) hmem, fun u => ?_, fun u x => hL u x⟩
  exact Holder.norm_le (h := L u) (mul_nonneg hC0 (norm_nonneg u))
    ((hT u).congr fun x _ => hL u x)

/-- **The translated functions `u ∘ κ_s`** are elements of the space of jets, and they converge to
`u` for `s → 0`. -/
theorem exists_shift_family (u : B.JetSpace (Eu N)) :
    ∃ v : Eu B.N → B.JetSpace (Eu N), v 0 = u ∧ ContinuousAt v 0 ∧
      ∀ᶠ s in 𝓝 (0 : Eu B.N), B.IsShift s ∧ ∀ x : S, B.jetAt (v s) x =
        B.shiftJet (Eu N) (s, B.e.1 x) (B.jetAt u (B.ρ (B.e.1 x + s))) := by
  obtain ⟨C, hC, hev⟩ := B.exists_shiftOp (N := N)
  have h1 : ∀ s, ∃ T : B.JetSpace (Eu N) →L[ℝ] B.JetSpace (Eu N),
      (B.IsShift s ∧ ∃ T : B.JetSpace (Eu N) →L[ℝ] B.JetSpace (Eu N), (∀ u, ‖T u‖ ≤ C * ‖u‖) ∧
        ∀ (u : B.JetSpace (Eu N)) (x : S), B.jetAt (T u) x =
          B.shiftJet (Eu N) (s, B.e.1 x) (B.jetAt u (B.ρ (B.e.1 x + s)))) →
      B.IsShift s ∧ (∀ u, ‖T u‖ ≤ C * ‖u‖) ∧
        ∀ (u : B.JetSpace (Eu N)) (x : S), B.jetAt (T u) x =
          B.shiftJet (Eu N) (s, B.e.1 x) (B.jetAt u (B.ρ (B.e.1 x + s))) := by
    intro s
    by_cases h : B.IsShift s ∧ ∃ T : B.JetSpace (Eu N) →L[ℝ] B.JetSpace (Eu N),
        (∀ u, ‖T u‖ ≤ C * ‖u‖) ∧ ∀ (u : B.JetSpace (Eu N)) (x : S), B.jetAt (T u) x =
          B.shiftJet (Eu N) (s, B.e.1 x) (B.jetAt u (B.ρ (B.e.1 x + s)))
    · obtain ⟨hs, T, hT⟩ := h
      exact ⟨T, fun _ => ⟨hs, hT⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose T hT using h1
  have hev' := hev.mono fun s hs => hT s hs
  have hT0 : ∀ u, T 0 u = u := by
    intro u
    have h3 : ∀ x : S, B.jetAt (T 0 u) x = B.jetAt u x := by
      intro x
      have h2 := hev'.self_of_nhds.2.2 u x
      rwa [add_zero, B.retract, (B.shiftJet_zero u x).1] at h2
    exact Subtype.ext (B.hol_ext h3)
  refine ⟨fun s => T s u, hT0 u, ?_, hev'.mono fun s hs => ⟨hs.1, hs.2.2 u⟩⟩
  -- the convergence for smooth functions
  have hsm : ∀ φ : Smth S (Eu N), Tendsto (fun s => T s (B.toJet (Eu N) φ)) (𝓝 0)
      (𝓝 (B.toJet (Eu N) φ)) := by
    intro φ
    let Θ : Eu B.N × Eu B.N → Jet2 B.N (Eu N) := fun p =>
      B.shiftJet (Eu N) p (B.ext (B.jetS (W := Eu N) φ) (p.2 + p.1))
    have hΘ : ContDiff ℝ ∞ Θ := B.contDiff_shiftJet.clm_apply
      ((B.contDiff_ext (B.jetS (W := Eu N) φ).contMDiff).comp (contDiff_snd.add contDiff_fst))
    obtain ⟨H, hH, hHv⟩ := B.exists_superpose_point hΘ
    have h2 : ∀ᶠ s in 𝓝 (0 : Eu B.N), B.jetIncl (Eu N) (T s (B.toJet (Eu N) φ)) = H s := by
      filter_upwards [hev'] with s hs
      refine B.hol_ext fun x => ?_
      rw [hHv]
      refine (hs.2.2 _ x).trans ?_
      rw [B.jetAt_toJet φ (B.ρ (B.e.1 x + s))]
      change _ = B.shiftJet (Eu N) (s, B.e.1 x) (B.ext _ (B.e.1 x + s))
      rw [B.ext_of_mem _ (hs.1 x).1]
      rfl
    have h3 := h2.self_of_nhds
    rw [hT0] at h3
    refine tendsto_subtype_rng.2 ?_
    change Tendsto (fun s => B.jetIncl (Eu N) (T s (B.toJet (Eu N) φ))) (𝓝 0)
      (𝓝 (B.jetIncl (Eu N) (B.toJet (Eu N) φ)))
    rw [h3]
    exact (hH.continuous.tendsto 0).congr' (h2.mono fun s hs => hs.symm)
  change Tendsto (fun s => T s u) (𝓝 0) (𝓝 (T 0 u))
  rw [hT0, Metric.tendsto_nhds]
  intro ε hε
  have hδ : 0 < ε / (2 * (C + 1)) := by positivity
  obtain ⟨φ, hφ⟩ := (B.denseRange_toJet (W := Eu N)).exists_dist_lt u hδ
  filter_upwards [hev', Metric.tendsto_nhds.1 (hsm φ) (ε / 2) (half_pos hε)] with s hs hs2
  have h4 : dist (T s u) (T s (B.toJet (Eu N) φ)) ≤ C * dist u (B.toJet (Eu N) φ) := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact hs.2.1 _
  calc dist (T s u) u ≤ dist (T s u) (T s (B.toJet (Eu N) φ)) +
        dist (T s (B.toJet (Eu N) φ)) (B.toJet (Eu N) φ) + dist (B.toJet (Eu N) φ) u :=
        dist_triangle4 _ _ _ _
    _ ≤ (C + 1) * dist u (B.toJet (Eu N) φ) +
        dist (T s (B.toJet (Eu N) φ)) (B.toJet (Eu N) φ) := by
        rw [dist_comm (B.toJet (Eu N) φ) u]
        linarith
    _ < (C + 1) * (ε / (2 * (C + 1))) + ε / 2 := by gcongr
    _ = ε := by field_simp; ring

/-! ### The equation -/

/-- **The gradient of a functional with a smooth Lagrangian is a smooth function of the second
jet.** -/
theorem exists_lagGrad_pointwise (μ : Measure B.Pt) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    {d : Smth S (Fin B.N → ℝ)} (hd : B.IsDivergence μ d) {ℓ : Eu B.N × Jet1 B.N (Eu N) → ℝ}
    (hℓ : ContDiff ℝ ∞ ℓ) : ∃ b : Eu B.N × Jet2 B.N (Eu N) → Eu N, ContDiff ℝ ∞ b ∧
      ∀ G : B.JetSpace (Eu N) → B.GradSpace (Eu N),
        (∀ u v, fderiv ℝ (B.lagEnergy μ ℓ) u v = B.pairing μ (G u) v) →
        ∀ u x, B.gradAt (G u) x = b (B.e.1 x, B.jetAt u x) := by
  let ℓ' : ℝ × Eu B.N × Jet1 B.N (Eu N) → ℝ := fun p => ℓ p.2
  have hℓ' : ContDiff ℝ ∞ ℓ' := hℓ.comp contDiff_snd
  have hb := contDiff_lagGradExpression B d hℓ'
  obtain ⟨H, hH, -, hHv⟩ := exists_lagGrad_of_jet_expression B hb
  obtain ⟨H', hH', -, hspec⟩ := B.exists_lagGrad μ hd hℓ'
  have h1 : ∀ φ : Smth S (Eu N), H' (0, B.toJet (Eu N) φ) = H (0, B.toJet (Eu N) φ) := by
    intro φ
    refine B.gradient_unique μ fun ψ => ?_
    rw [← hspec 0, fderiv_lagEnergy_toJet B μ hℓ', integral_lagGrad B μ hd hℓ', B.pairing_apply]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change inner ℝ (lagGradExpression B d ℓ' (0, B.e.1 x, B.jet2 φ x)) (ψ x) =
      inner ℝ (B.gradAt (H (0, B.toJet (Eu N) φ)) x) (B.jet1At (B.toJet (Eu N) ψ) x).1
    rw [hHv, B.jetAt_toJet φ x, B.jet1At_toJet ψ x]
    rfl
  have h2 : ∀ u, H' (0, u) = H (0, u) := fun u =>
    congrFun ((B.denseRange_toJet (W := Eu N)).equalizer
      (hH'.continuous.comp (continuous_const.prodMk continuous_id))
      (hH.continuous.comp (continuous_const.prodMk continuous_id)) (funext h1)) u
  refine ⟨fun p => lagGradExpression B d ℓ' (0, p), hb.comp (contDiff_const.prodMk contDiff_id),
    fun G hG u x => ?_⟩
  have h3 : G u = H (0, u) := by
    rw [← h2]
    exact B.gradient_unique μ fun ψ => (hG u _).symm.trans (hspec 0 u _)
  rw [h3, hHv]

/-- **The translated equation.** For a smooth function `b` of the point and the second jet there is
a smooth map `H (s, v)` into the space of gradients. Its value at `x` is the value of `b` at the
point `κ_s x` and at the jet that `shiftJetInv` computes from the jet of `v` at `x`. -/
theorem exists_shifted_equation {b : Eu B.N × Jet2 B.N (Eu N) → Eu N} (hb : ContDiff ℝ ∞ b) :
    ∃ H : Eu B.N × B.JetSpace (Eu N) → B.GradSpace (Eu N), ContDiff ℝ ∞ H ∧
      ∀ s v (x : S), B.gradAt (H (s, v)) x =
        b (B.foot (B.e.1 x + s), B.shiftJetInv (Eu N) (s, B.e.1 x) (B.jetAt v x)) := by
  let Θ : Eu B.N × (Eu B.N × Jet2 B.N (Eu N)) → Eu N := fun p =>
    b (B.foot (p.2.1 + p.1), B.shiftJetInv (Eu N) (p.1, p.2.1) p.2.2)
  have hΘ : ContDiff ℝ ∞ Θ := hb.comp ((B.contDiff_foot.comp (contDiff_snd.fst.add
    contDiff_fst)).prodMk (((B.contDiff_shiftJetInv (W := Eu N)).comp (contDiff_fst.prodMk
      contDiff_snd.fst)).clm_apply contDiff_snd.snd))
  obtain ⟨H, hH, hHv⟩ := B.exists_superpose_jet hΘ
  have hcl : IsClosed (B.gradSubmodule (Eu N) : Set (B.Hol (Eu N))) :=
    Submodule.isClosed_topologicalClosure _
  have hmem : ∀ p, H p ∈ B.gradSubmodule (Eu N) := by
    rintro ⟨s, v⟩
    refine (B.denseRange_toJet (W := Eu N)).induction_on
      (p := fun v => H (s, v) ∈ B.gradSubmodule (Eu N)) v
      (hcl.preimage (hH.continuous.comp (continuous_const.prodMk continuous_id))) fun φ => ?_
    let ψ : Smth S (Eu N) := ⟨fun x => Θ (s, (B.e.1 x, B.jetS (W := Eu N) φ x)),
      hΘ.contMDiff.comp (contMDiff_const.prodMk_space
        (B.e.2.1.prodMk_space (B.jetS (W := Eu N) φ).contMDiff))⟩
    refine Submodule.le_topologicalClosure _ ⟨ψ, B.hol_ext fun x => ?_⟩
    rw [hHv, B.jetAt_toJet φ x]
    exact B.hol_apply ψ x
  refine ⟨fun p => ⟨H p, hmem p⟩, ?_, fun s v x => hHv s v x⟩
  exact contDiff_of_isometry (S := B.GradSpace (Eu N)) (B.gradSubmodule (Eu N)).subtypeₗᵢ hH

end Ambient

end DistinctAreas
