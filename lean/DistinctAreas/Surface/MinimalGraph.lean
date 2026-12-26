/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Surface.AdaptedForm
public import DistinctAreas.Surface.Reparam

/-!
# The immersion of a normal critical point is minimal

Let the graph of a small normal critical point `φ` be an immersion `f` into `M`. Every variation of
`f` is, after a change of the parameter, the graph of `φ + w s` with small normal functions `w s`.
The area of the variation is the value of the functional at `φ + w s`. The first derivative of the
functional vanishes at `φ`, and `w s` has order `s`, so the derivative of the area is zero.
-/

@[expose] public section

open scoped Manifold ContDiff Topology BoundedContinuousFunction
open MeasureTheory Set Filter

namespace DistinctAreas

namespace Ambient

variable {m N : ℕ} {S : ClosedManifold m} (B : Ambient S)

/-- A smooth family of functions that vanishes at the time `0` is bounded by a multiple of the time,
uniformly on `S`. -/
theorem exists_linear_bound {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {ε : ℝ} (hε : 0 < ε)
    {Φ : ℝ × S → W} (hΦ : ContMDiffOn (𝓘(ℝ).prod (𝓡 m)) 𝓘(ℝ, W) ∞ Φ (Ioo (-ε) ε ×ˢ univ))
    (h0 : ∀ x, Φ (0, x) = 0) : ∃ C : ℝ, ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x, ‖Φ (s, x)‖ ≤ C * |s| := by
  obtain ⟨B⟩ := nonempty_ambient S
  have he : Continuous B.e.1 := B.e.2.1.continuous
  have key : ∀ᶠ z : ℝ × ℝ in 𝓝 (0, 0), ∀ x ∈ (univ : Set S), |z.1| * ‖Φ (z.2, x)‖ ≤ |z.2| := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun x _ => ?_
    have h1 : ContDiffAt ℝ ∞ (fun q : ℝ × Eu B.N => Φ (q.1, B.ρ q.2)) (0, B.e.1 x) :=
      (B.contDiffOn_family hΦ).contDiffAt
        ((isOpen_Ioo.prod B.isOpen).mem_nhds ⟨by simp [hε], B.mem_O x⟩)
    obtain ⟨K, U, hU, hK⟩ := (h1.of_le (m := 1) (by simp)).exists_lipschitzOnWith
    have h2 : ∀ᶠ z : (ℝ × ℝ) × S in 𝓝 ((0, 0), x), (z.1.2, B.e.1 z.2) ∈ U := by
      have : Continuous fun z : (ℝ × ℝ) × S => (z.1.2, B.e.1 z.2) := by fun_prop
      exact this.continuousAt.eventually hU
    have h3 : ∀ᶠ z : (ℝ × ℝ) × S in 𝓝 ((0, 0), x), ((0 : ℝ), B.e.1 z.2) ∈ U := by
      have : Continuous fun z : (ℝ × ℝ) × S => ((0 : ℝ), B.e.1 z.2) := by fun_prop
      exact this.continuousAt.eventually hU
    have h4 : ∀ᶠ z : (ℝ × ℝ) × S in 𝓝 ((0, 0), x), |z.1.1| * (K : ℝ) < 1 := by
      have : Continuous fun z : (ℝ × ℝ) × S => |z.1.1| * (K : ℝ) := by fun_prop
      exact this.continuousAt.eventually_lt continuousAt_const (by simp)
    filter_upwards [h2, h3, h4] with z hz2 hz3 hz4
    have h5 := hK.dist_le_mul _ hz2 _ hz3
    simp only [B.retract, h0, dist_zero_right] at h5
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq, sub_zero] at h5
    calc |z.1.1| * ‖Φ (z.1.2, z.2)‖ ≤ |z.1.1| * (K * |z.1.2|) := by gcongr
      _ = |z.1.1| * K * |z.1.2| := by ring
      _ ≤ 1 * |z.1.2| := by gcongr
      _ = |z.1.2| := one_mul _
  obtain ⟨η, hη, hb⟩ := Metric.eventually_nhds_iff.1 key
  refine ⟨(η / 2)⁻¹, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hη] with s hs x
  have h1 : |η / 2| * ‖Φ (s, x)‖ ≤ |s| := by
    refine hb (y := (η / 2, s)) ?_ x (mem_univ x)
    rw [Prod.dist_eq]
    refine max_lt ?_ (Metric.mem_ball.1 hs)
    change dist (η / 2) 0 < η
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hη)]
    linarith
  rw [abs_of_pos (half_pos hη)] at h1
  rw [inv_mul_eq_div, le_div_iff₀ (half_pos hη), mul_comm]
  exact h1

/-- **The derivative of the functional along a family through a critical point is zero**, if the
first jets of the family have the order of the time. -/
theorem hasDerivAt_lagEnergy_zero (μ : Measure B.Pt) [IsFiniteMeasure μ]
    {ℓ : Eu B.N × Jet1 B.N (Eu N) → ℝ} (hℓ : ContDiff ℝ ∞ ℓ) {u : B.JetSpace (Eu N)}
    (hcrit : ∀ ψ : Smth S (Eu N), fderiv ℝ (B.lagEnergy μ ℓ) u (B.toJet (Eu N) ψ) = 0)
    {w : ℝ → Smth S (Eu N)} {C : ℝ}
    (hw : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x, ‖B.jet1 (w s) x‖ ≤ C * |s|) :
    HasDerivAt (fun s => B.lagEnergy μ ℓ (u + B.toJet (Eu N) (w s))) 0 0 := by
  have he : Continuous fun x : B.Pt => B.e.1 x :=
    (Isometry.of_dist_eq fun x y => (B.dist_pt x y).symm).continuous
  have hj : ∀ v : B.JetSpace (Eu N), Continuous fun x : B.Pt => B.jet1At v x := by
    intro v
    have h1 : Continuous fun x : B.Pt => B.jetAt v x := (B.holFun _ (B.jetIncl _ v)).continuous
    exact h1.fst.prodMk h1.snd.fst
  -- the functional as a function of the first jet, a bounded continuous function
  let κ : B.JetSpace (Eu N) → B.Pt →ᵇ Eu B.N × Jet1 B.N (Eu N) := fun v =>
    BoundedContinuousFunction.mkOfCompact ⟨fun x => (B.e.1 x, B.jet1At v x), he.prodMk (hj v)⟩
  let L : (B.Pt →ᵇ Eu B.N × Jet1 B.N (Eu N)) → ℝ := fun h =>
    integralMap μ (superpose hℓ.continuous h)
  have hL : ∀ v, L (κ v) = B.lagEnergy μ ℓ v := fun v => rfl
  have h1 : ContDiff ℝ 1 ℓ := hℓ.of_le (by simp)
  let D : (B.Pt →ᵇ Eu B.N × Jet1 B.N (Eu N)) →L[ℝ] ℝ := (integralMap μ) ∘L
    applyBounded B.Pt (Eu B.N × Jet1 B.N (Eu N)) ℝ
      (superpose (h1.continuous_fderiv one_ne_zero) (κ u))
  have hD : HasFDerivAt L D (κ u) :=
    (integralMap μ).hasFDerivAt.comp (κ u) (hasFDerivAt_superpose h1 (κ u))
  have hadd : ∀ (ψ : Smth S (Eu N)) (x : S),
      B.jet1At (u + B.toJet (Eu N) ψ) x = B.jet1At u x + B.jet1 ψ x := by
    intro ψ x
    have h2 := B.jet1At_add_smul u (B.toJet (Eu N) ψ) 1 x
    rw [one_smul, one_smul, B.jet1At_toJet] at h2
    exact h2
  have hκ : ∀ (ψ : Smth S (Eu N)) (x : S),
      (κ (u + B.toJet (Eu N) ψ) - κ u) x = (0, B.jet1 ψ x) := by
    intro ψ x
    change (B.e.1 x, B.jet1At (u + B.toJet (Eu N) ψ) x) - (B.e.1 x, B.jet1At u x) = _
    rw [hadd, Prod.mk_sub_mk, sub_self, add_sub_cancel_left]
  have hz : ∀ ψ : Smth S (Eu N), D (κ (u + B.toJet (Eu N) ψ) - κ u) = 0 := by
    intro ψ
    rw [← hcrit ψ, B.fderiv_lagEnergy_apply μ hℓ]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    exact congrArg (fderiv ℝ ℓ (B.e.1 x, B.jet1At u x)) (hκ ψ x)
  have hbound : ∀ᶠ s in 𝓝 (0 : ℝ), ‖κ (u + B.toJet (Eu N) (w s)) - κ u‖ ≤ C * |s| := by
    filter_upwards [hw] with s hs
    obtain ⟨x₀⟩ := S.nonempty
    refine (BoundedContinuousFunction.norm_le ((norm_nonneg _).trans (hs x₀))).2 fun x => ?_
    rw [hκ (w s) x, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
    exact hs x
  have h0 : κ (u + B.toJet (Eu N) (w 0)) = κ u := by
    have h2 := hbound.self_of_nhds
    rw [abs_zero, mul_zero] at h2
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h2)
  have hlim : Tendsto (fun s => κ (u + B.toJet (Eu N) (w s))) (𝓝 0) (𝓝 (κ u)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun s => norm_nonneg _) hbound ?_
    have h2 : Continuous fun s : ℝ => C * |s| := by fun_prop
    simpa using h2.tendsto 0
  have h2 := (hasFDerivAt_iff_isLittleO.1 hD).comp_tendsto hlim
  have h3 : (fun s => κ (u + B.toJet (Eu N) (w s)) - κ u) =O[𝓝 0] fun s : ℝ => s :=
    Asymptotics.IsBigO.of_bound C hbound
  rw [hasDerivAt_iff_isLittleO]
  refine (h2.trans_isBigO h3).congr (fun s => ?_) fun s => (sub_zero s).symm
  change L (κ (u + B.toJet (Eu N) (w s))) - L (κ u) -
    D (κ (u + B.toJet (Eu N) (w s)) - κ u) = _
  rw [hz, sub_zero, smul_zero, sub_zero, ← hL, ← hL, h0]

end Ambient

namespace Base

variable {m n : ℕ} {M : ClosedManifold n} {S : ClosedManifold m} (𝓑 : Base M S)

/-- The derivative of the graph of a normal function. -/
theorem mfderiv_graph {φ : Smth S (Eu 𝓑.A.N)} (hφ : ∀ x, 𝓑.P x (φ x) = φ x) (x : S) (v : Eu m) :
    mfderiv (𝓡 m) (𝓡 𝓑.A.N) (𝓑.graph φ) x v = AreaAux.dS 𝓑.F₀ x v + AreaAux.dS φ x v := by
  have h1 : 𝓑.graph φ = ⇑𝓑.F₀ + ⇑φ := by
    funext x
    change 𝓑.F₀ x + 𝓑.P x (φ x) = 𝓑.F₀ x + φ x
    rw [hφ]
  have h2 := ((𝓑.F₀.contMDiff.mdifferentiableAt (x := x) (by simp)).hasMFDerivAt.add
    (φ.contMDiff.mdifferentiableAt (x := x) (by simp)).hasMFDerivAt).mfderiv
  rw [h1]
  exact DFunLike.congr_fun h2 v

/-- **The immersion of a small normal critical point is minimal.** For `g` near `g₀` let `φ` be a
small smooth normal function at which the derivative of the functional vanishes in the direction of
all smooth functions. If the graph of `φ` is a smooth immersion `f` into `M`, then `f` is a minimal
immersion for `g`. -/
theorem exists_minimal_region : ∃ U ∈ 𝓝 𝓑.g₀, ∃ r > (0 : ℝ), ∀ g ∈ U, ∀ φ : Smth S (Eu 𝓑.A.N),
    ‖𝓑.B.toJet (Eu 𝓑.A.N) φ‖ ≤ r → (∀ x, 𝓑.P x (φ x) = φ x) →
    (∀ ψ : Smth S (Eu 𝓑.A.N), fderiv ℝ (𝓑.B.lagEnergy (𝓑.B.vol 𝓑.pull) (𝓑.lag g))
      (𝓑.B.toJet (Eu 𝓑.A.N) φ) (𝓑.B.toJet (Eu 𝓑.A.N) ψ) = 0) →
    ∀ f : S → M, ContMDiff (𝓡 m) (𝓡 n) ∞ f →
      (∀ x, Function.Injective (mfderiv (𝓡 m) (𝓡 n) f x)) → 𝓑.graph φ = 𝓑.A.e.1 ∘ f →
      IsMinimalImmersion g S f := by
  have : IsFiniteMeasure (𝓑.B.vol 𝓑.pull) := isFiniteMeasure_area 𝓑.pull
  obtain ⟨U, hU, r₁, hr₁, hreg⟩ := 𝓑.exists_region
  obtain ⟨r₂, hr₂, hada⟩ := 𝓑.exists_adapted_form
  have hr : 0 < min r₁ r₂ := lt_min hr₁ hr₂
  refine ⟨U, hU, min r₁ r₂ / 2, half_pos hr,
    fun g hg φ hφr hφ hcrit f hf hi hgr => ⟨hf, hi, fun F hF hF0 => ?_⟩⟩
  have hφ₁ : ‖𝓑.B.toJet (Eu 𝓑.A.N) φ‖ ≤ r₁ / 2 :=
    hφr.trans (by linarith [min_le_left r₁ r₂])
  obtain ⟨A', hA', hsymm, hpos, hnorm⟩ := hada φ (by linarith [min_le_right r₁ r₂])
  -- the variation as a family of maps into the Euclidean space
  let E : ℝ × S → Eu 𝓑.A.N := fun p => 𝓑.A.e.1 (F p)
  have hE : ContMDiff (𝓘(ℝ).prod (𝓡 m)) (𝓡 𝓑.A.N) ∞ E := 𝓑.A.e.2.1.comp hF
  have hE0 : (fun y => E (0, y)) = 𝓑.graph φ := by
    rw [hgr]
    funext y
    change 𝓑.A.e.1 (F (0, y)) = 𝓑.A.e.1 (f y)
    rw [hF0]
  have hinj : ∀ x, Function.Injective (mfderiv (𝓡 m) (𝓡 𝓑.A.N) (fun y => E (0, y)) x) := by
    intro x
    rw [hE0, hgr, mfderiv_comp x (I' := 𝓡 n) ((𝓑.A.e.2.1.mdifferentiable (by simp)) (f x))
      ((hf.mdifferentiable (by simp)) x)]
    exact (𝓑.A.e.2.2.2 (f x)).comp (hi x)
  obtain ⟨ε, hε, Ψ, hΨ, hΨ0, hdiff, horth⟩ := exists_normal_graph S E hE hinj A' hA' hsymm hpos
  let Φ : ℝ × S → Eu 𝓑.A.N := fun p => E (p.1, Ψ p) - E (0, p.2)
  have hΦ : ContMDiffOn (𝓘(ℝ).prod (𝓡 m)) 𝓘(ℝ, Eu 𝓑.A.N) ∞ Φ (Ioo (-ε) ε ×ˢ univ) := by
    have h1 : ContMDiffOn (𝓘(ℝ).prod (𝓡 m)) (𝓡 𝓑.A.N) ∞ (fun p : ℝ × S => E (p.1, Ψ p))
        (Ioo (-ε) ε ×ˢ univ) := hE.comp_contMDiffOn (contMDiffOn_fst.prodMk hΨ)
    have h2 : ContMDiffOn (𝓘(ℝ).prod (𝓡 m)) (𝓡 𝓑.A.N) ∞ (fun p : ℝ × S => E (0, p.2))
        (Ioo (-ε) ε ×ˢ univ) := hE.comp_contMDiffOn (contMDiffOn_const.prodMk contMDiffOn_snd)
    exact h1.sub h2
  have hΦ0 : ∀ x, Φ (0, x) = 0 := fun x => by simp [Φ, hΨ0]
  have hwex : ∀ s, ∃ w : Smth S (Eu 𝓑.A.N), s ∈ Ioo (-ε) ε → ∀ x, w x = Φ (s, x) := by
    intro s
    by_cases hs : s ∈ Ioo (-ε) ε
    · have h1 : ContMDiff (𝓡 m) 𝓘(ℝ, Eu 𝓑.A.N) ∞ fun x : S => Φ (s, x) := by
        rw [← contMDiffOn_univ]
        exact hΦ.comp (contMDiffOn_const.prodMk contMDiffOn_id) fun x _ => ⟨hs, mem_univ _⟩
      exact ⟨⟨_, h1⟩, fun _ x => rfl⟩
    · exact ⟨0, fun h => absurd h hs⟩
  choose w hw using hwex
  have hwP : ∀ s ∈ Ioo (-ε) ε, ∀ x, 𝓑.P x (w s x) = w s x := by
    intro s hs x
    refine hnorm x _ fun v => ?_
    have h1 := horth s hs x v
    have h2 : mfderiv (𝓡 m) (𝓡 𝓑.A.N) (fun y => E (0, y)) x v =
        AreaAux.dS 𝓑.F₀ x v + AreaAux.dS φ x v := by
      rw [hE0]
      exact 𝓑.mfderiv_graph hφ x v
    rw [hw s hs, ← h2]
    exact h1
  -- the first jets of the family have the order of the time
  have hJ : ContMDiffOn (𝓘(ℝ).prod (𝓡 m)) 𝓘(ℝ, 𝓑.J1) ∞
      (fun p : ℝ × S => (Φ p, 𝓑.B.famD Φ p)) (Ioo (-ε) ε ×ˢ univ) :=
    hΦ.prodMk_space (𝓑.B.contMDiffOn_famD hΦ)
  have hJ0 : ∀ x : S, ((Φ (0, x), 𝓑.B.famD Φ (0, x)) : 𝓑.J1) = 0 := by
    intro x
    refine Prod.ext (hΦ0 x) (funext fun a => ?_)
    have h1 : (fun x => Φ (0, x)) ∘ 𝓑.B.ρ = fun _ => (0 : Eu 𝓑.A.N) := funext fun z => hΦ0 _
    change fderiv ℝ ((fun x => Φ (0, x)) ∘ 𝓑.B.ρ) (𝓑.B.e.1 x) _ = 0
    rw [h1]
    simp
  obtain ⟨C, hC⟩ := Ambient.exists_linear_bound hε hJ hJ0
  have hmem : ∀ᶠ s in 𝓝 (0 : ℝ), s ∈ Ioo (-ε) ε :=
    isOpen_Ioo.mem_nhds ⟨by linarith, hε⟩
  have hbound : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x, ‖𝓑.B.jet1 (w s) x‖ ≤ C * |s| := by
    filter_upwards [hmem, hC] with s hs h x
    have h2 : ⇑(w s) = fun x => Φ (s, x) := funext (hw s hs)
    rw [h2]
    exact h x
  have hsmall : ∀ᶠ s in 𝓝 (0 : ℝ), C * |s| < r₁ / 2 := by
    have h1 : Continuous fun s : ℝ => C * |s| := by fun_prop
    exact h1.continuousAt.eventually_lt continuousAt_const (by simpa using hr₁)
  have hinjF : ∀ y, Function.Injective (mfderiv (𝓡 m) (𝓡 n) (fun y => F (0, y)) y) := by
    rw [show (fun y => F (0, y)) = f from funext hF0]
    exact hi
  refine (𝓑.B.hasDerivAt_lagEnergy_zero (𝓑.B.vol 𝓑.pull) (𝓑.contDiff_lag_const g) hcrit
    hbound).congr_of_eventuallyEq ?_
  filter_upwards [hmem, hbound, hsmall, eventually_immersion hF hinjF] with s hs h1 h2 h3
  obtain ⟨ψ, hψ⟩ := hdiff s hs
  have hFs : ContMDiff (𝓡 m) (𝓡 n) ∞ fun y => F (s, y) :=
    hF.comp (contMDiff_const.prodMk contMDiff_id)
  have h4 : (areaMeasure g S fun x => F (s, x)).real univ =
      (areaMeasure g S ((fun y => F (s, y)) ∘ ψ)).real univ := by
    simp only [Measure.real]
    rw [areaMeasure_comp_univ g hFs (fun y => h3 y (mem_univ y)) ψ]
  have hP : ∀ x, 𝓑.P x ((φ + w s : Smth S (Eu 𝓑.A.N)) x) = (φ + w s : Smth S (Eu 𝓑.A.N)) x := by
    intro x
    change 𝓑.P x (φ x + w s x) = φ x + w s x
    rw [map_add, hφ, hwP s hs]
  have h5 : 𝓑.graph (φ + w s) = 𝓑.A.e.1 ∘ ((fun y => F (s, y)) ∘ ψ) := by
    funext x
    have h6 : 𝓑.F₀ x + φ x = E (0, x) := by
      have h7 := congrFun hE0 x
      change E (0, x) = 𝓑.F₀ x + 𝓑.P x (φ x) at h7
      rw [h7, hφ]
    change 𝓑.F₀ x + 𝓑.P x ((φ + w s : Smth S (Eu 𝓑.A.N)) x) = E (s, ψ x)
    rw [hP, hψ]
    change 𝓑.F₀ x + (φ x + w s x) = E (s, Ψ (s, x))
    rw [hw s hs, ← add_assoc, h6]
    exact add_sub_cancel _ _
  have h7 : ∀ x, 1 / 2 < 𝓑.quot g x (𝓑.B.jet1 (φ + w s : Smth S (Eu 𝓑.A.N)) x) := by
    intro x
    refine (hreg g hg x _ ?_).2
    have h8 := 𝓑.B.jet1_add_smul φ (w s) 1 x
    rw [one_smul, one_smul] at h8
    rw [h8]
    calc _ ≤ ‖𝓑.B.jet1 φ x‖ + ‖𝓑.B.jet1 (w s) x‖ := norm_add_le _ _
      _ < r₁ := by linarith [(𝓑.B.norm_jet1_le φ x).trans hφ₁, h1 x]
  rw [h4, 𝓑.area_eq_lagEnergy hP h7 (hFs.comp ψ.contMDiff) h5, map_add]

end Base

end DistinctAreas
