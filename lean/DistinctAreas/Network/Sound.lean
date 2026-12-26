/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Main.Borel
public import DistinctAreas.Network.HasModels
public import DistinctAreas.Network.NetVarifold

/-!
# Sound local models for stationary integral 1-varifolds

The local models of critical nets, restricted to the nets with edges in the image of `M`, are sound:
every zero is a stationary integral 1-varifold, or the varifold zero.
-/

@[expose] public section

open scoped Manifold ContDiff Topology
open MeasureTheory Set Filter Metric

namespace DistinctAreas

variable {n : ℕ} {M : ClosedManifold n}

/-- The part of a local model on a closed set of unknowns. -/
def Model.restrictClosed (𝓜 : Model M) (Z : Set 𝓜.U) (hZ : IsClosed Z) : Model M where
  U := 𝓜.U
  domain := 𝓜.domain
  domain_closed := 𝓜.domain_closed
  zeros := fun g => 𝓜.zeros g ∩ Z
  value := 𝓜.value
  deriv := 𝓜.deriv
  compact := by
    intro s g hs hsd hg u hu
    obtain ⟨φ, v, hφ, hv, hvz, h1, h2⟩ := 𝓜.compact s g hs hsd hg u fun j => (hu j).1
    exact ⟨φ, v, hφ, hv, ⟨hvz, hZ.mem_of_tendsto hv (Eventually.of_forall fun j => (hu _).2)⟩,
      h1, h2⟩
  chart := by
    intro γ γ' hγ t₀ ht₀ u hu
    obtain ⟨C, hC⟩ := 𝓜.chart γ γ' hγ t₀ ht₀ u hu.1
    exact ⟨C, hC.mono fun p hp h1 h2 => hp h1 h2.1⟩

section Nets

variable (A : Ambient M) {T : NetType}

variable (T) in
/-- The nets with edges in the image of `M`. -/
def netsInManifold : Set (Nets A T) := {u | ∀ z, u.pos z ∈ range A.e.1}

/-- The nets with edges in the image of `M` form a closed set. -/
theorem isClosed_netsInManifold : IsClosed (netsInManifold A T) := by
  have h1 : netsInManifold A T = ⋂ z, {u : Nets A T | u.pos z ∈ range A.e.1} := by
    ext u
    simp only [netsInManifold, mem_iInter, mem_ofPred_eq]
  rw [h1]
  refine isClosed_iInter fun z => ?_
  have h2 : Continuous fun u : Nets A T => u.pos z :=
    continuous_fst.comp (((BoundedContinuousFunction.evalCLM ℝ z).continuous).comp
      (NetSpace.base (T := T) (V := Eu A.N)).continuous)
  exact (isCompact_range A.e.2.1.continuous).isClosed.preimage h2

/-- A model whose zeros are critical nets in `M` is sound. -/
theorem isSound_netModel (B : Set (SymTensor n M)) (hB : IsClosed B) (u₀ : Nets A T) (r : ℝ)
    (h : ∀ g ∈ B, ∀ s : ℕ → SymTensor n M, (∀ j, s j ∈ B) →
      Tendsto s atTop (𝓝 g) → ∀ u : ℕ → Nets A T, (∀ j, u j ∈ closedBall u₀ r) →
      (∀ j, metricGrad A (s j) (u j) = 0) →
      ∃ (φ : ℕ → ℕ) (v : Nets A T), StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 v) ∧
        v ∈ closedBall u₀ r ∧ metricGrad A g v = 0) :
    ((netModel A B hB u₀ r h).restrictClosed (netsInManifold A T)
      (isClosed_netsInManifold A)).IsSound 1 :=
  fun _ hg _ _ hu => exists_varifold_of_critical hg hu.1.2 hu.2

/-- **Countably many sound models contain all critical nets in `M` of all metrics.** -/
theorem exists_sound_net_models (T : NetType) :
    ∃ 𝓜 : ℕ → Model M, (∀ j, (𝓜 j).IsSound 1) ∧ ∀ g ∈ Met n M, ∀ u ∈ netsInManifold A T,
      metricGrad A g u = 0 →
      ∃ j, (𝓜 j).Realizes g (netEnergy (A.metric g) u) fun k => netForm (A.tensor k) u := by
  classical
  have h0 : ∀ p : Met n M × Nets A T, ∃ B, B ∈ 𝓝 (p.1 : SymTensor n M) ∧ ∃ r, 0 < r ∧
      ∃ 𝓜 : Model M, 𝓜.IsSound 1 ∧ ∀ g ∈ B ∩ Met n M, ∀ u ∈ closedBall p.2 r,
        u ∈ netsInManifold A T → metricGrad A g u = 0 →
        𝓜.Realizes g (netEnergy (A.metric g) u) fun k => netForm (A.tensor k) u := by
    intro p
    obtain ⟨B₀, hB₀, r, hr, h⟩ := exists_net_proper A p.1.2 p.2
    obtain ⟨B, hB, hBc, hBB⟩ := exists_mem_nhds_isClosed_subset hB₀
    exact ⟨B, hB, r, hr, _, isSound_netModel A B hBc p.2 r fun g hg s hs =>
      h g (hBB hg) s fun j => hBB (hs j),
      fun g hg u hu hZ hz => ⟨hg, u, ⟨⟨hu, hz⟩, hZ⟩, rfl, fun k => rfl⟩⟩
  choose B hB r hr 𝓜 h𝓜s h𝓜 using h0
  obtain ⟨S, hS, hcov⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun p : Met n M × Nets A T => interior (B p) ×ˢ ball p.2 (r p))
    fun p => isOpen_interior.prod isOpen_ball
  rcases (Met n M).eq_empty_or_nonempty with hZ | ⟨g₀, hg₀⟩
  · refine ⟨fun _ => _, fun _ => isSound_netModel A ∅ isClosed_empty (0 : Nets A T) 0
      fun g hg => hg.elim, fun g hg => ?_⟩
    rw [hZ] at hg
    exact hg.elim
  · obtain ⟨f, hf⟩ := (hS.insert (⟨g₀, hg₀⟩, 0)).exists_eq_range (insert_nonempty _ _)
    refine ⟨fun j => 𝓜 (f j), fun j => h𝓜s (f j), fun g hg u huZ hu => ?_⟩
    have h1 : ((g, u) : SymTensor n M × Nets A T) ∈
        ⋃ p ∈ S, interior (B p) ×ˢ ball p.2 (r p) := by
      rw [hcov]
      exact mem_iUnion.2 ⟨(⟨g, hg⟩, u), mem_interior_iff_mem_nhds.2 (hB (⟨g, hg⟩, u)),
        mem_ball_self (hr (⟨g, hg⟩, u))⟩
    obtain ⟨p, hpS, hp⟩ := mem_iUnion₂.1 h1
    have h2 : p ∈ range f := hf ▸ mem_insert_of_mem _ hpS
    obtain ⟨j, rfl⟩ := h2
    exact ⟨j, h𝓜 (f j) g ⟨interior_subset hp.1, hg⟩ u (ball_subset_closedBall hp.2) huZ hu⟩

/-- Every stationary integral 1-varifold is given by a critical net with edges in the image of
`M`. -/
theorem exists_critical_net_in_manifold (hnet : StationaryNetworks) {g : SymTensor n M}
    (hg : g ∈ Met n M) {V : Measure (Plane n M)} (hV : V ∈ stationaryClass g 1) :
    ∃ (T : NetType) (u : Nets A T), u ∈ netsInManifold A T ∧ metricGrad A g u = 0 ∧
      V.real univ = netEnergy (A.metric g) u ∧
      ∀ k, massDerivative g k V = netForm (A.tensor k) u := by
  rw [stationaryClass, ite_eq_left rfl] at hV
  obtain ⟨-, hint, hstat⟩ := hV
  obtain ⟨r, γ, hγ, rfl⟩ := exists_geodesics hnet hg hint hstat
  choose l hl hspeed using fun e => (hγ e).speed
  obtain ⟨k, pt, src, tgt, hpt, hsrc, htgt⟩ := exists_graph (fun e => γ e 0) fun e => γ e 1
  let T : NetType := ⟨r, k, src, tgt⟩
  obtain ⟨u, hu⟩ := NetSpace.exists_isCurve (T := T) (fun e t => A.e.1 (γ e t))
    (fun e => (A.contDiff_embedding_comp (hγ e).smooth).of_le (by simp))
    (fun j => A.e.1 (pt j)) (fun e => congrArg A.e.1 (hsrc e).symm)
    (fun e => congrArg A.e.1 (htgt e).symm) fun e => Real.log (l e)
  have hmass := mass_eq_netEnergy (T := T) hg (fun e => (hγ e).smooth) hl
    (fun e t _ => hspeed e t) hu
  refine ⟨T, u, fun z => ?_, metricGrad_eq_zero (T := T) hg hγ hl hspeed hstat hpt hsrc htgt hu,
    hmass⟩
  rw [show z = (z.1, z.2) from rfl, hu.pos]
  exact mem_range_self _

end Nets

/-- **The elements of `S_1(g)` are realized by countably many sound local models.** The hypothesis
`StationaryNetworks` is the published theorem on stationary integral 1-varifolds. -/
theorem hasSoundModels_one (hnet : StationaryNetworks) : HasSoundModels M 1 := by
  obtain ⟨A⟩ := nonempty_ambient M
  choose 𝓜 h𝓜s h𝓜 using fun T => exists_sound_net_models A T
  obtain ⟨f, hf⟩ := exists_surjective_nat (NetType × ℕ)
  refine ⟨fun j => 𝓜 (f j).1 (f j).2, fun j => h𝓜s _ _, fun g hg V hV => ?_⟩
  obtain ⟨T, u, huZ, h0, hv, hd⟩ := exists_critical_net_in_manifold A hnet hg hV
  obtain ⟨j, hj⟩ := h𝓜 T g hg u huZ h0
  obtain ⟨i, hi⟩ := hf (T, j)
  refine ⟨1, fun _ => i, fun _ => netEnergy (A.metric g) u, fun _ k => netForm (A.tensor k) u,
    fun _ => ?_, by simpa using hv, fun k => by simpa using hd k⟩
  beta_reduce
  rw [hi]
  exact hj

end DistinctAreas
