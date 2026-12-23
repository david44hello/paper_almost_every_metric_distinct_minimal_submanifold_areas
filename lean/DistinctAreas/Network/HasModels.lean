/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Network.Realize

/-!
# Local models for stationary integral 1-varifolds

The elements of `S_1(g)`, for all metrics `g`, are realized by countably many local models. There
are countably many combinatorial types of nets, for each type countably many models contain all
critical nets, and by the structure theorem for stationary integral 1-varifolds every element of
`S_1(g)` is given by a critical net.
-/

@[expose] public section

open scoped Manifold ContDiff Topology
open MeasureTheory Set Filter

namespace DistinctAreas

variable {n : ℕ} {M : ClosedManifold n}

instance : Nonempty NetType := ⟨⟨0, 0, Fin.elim0, Fin.elim0⟩⟩

/-- **The elements of `S_1(g)` are realized by countably many local models.** The published theorem
`StationaryNetworks` on the structure of stationary integral 1-varifolds is a hypothesis. -/
theorem hasModels_one (hnet : StationaryNetworks) : HasModels M 1 := by
  obtain ⟨A⟩ := nonempty_ambient M
  choose 𝓜 h𝓜 using fun T => exists_net_models A T
  obtain ⟨f, hf⟩ := exists_surjective_nat (NetType × ℕ)
  refine ⟨fun j => 𝓜 (f j).1 (f j).2, fun g hg V hV => ?_⟩
  obtain ⟨T, u, h0, hv, hd⟩ := exists_critical_net hnet A hg hV
  obtain ⟨j, hj⟩ := h𝓜 T g hg u h0
  obtain ⟨i, hi⟩ := hf (T, j)
  refine ⟨1, fun _ => i, fun _ => netEnergy (A.metric g) u, fun _ k => netForm (A.tensor k) u,
    fun _ => ?_, by simpa using hv, fun k => by simpa using hd k⟩
  beta_reduce
  rw [hi]
  exact hj

end DistinctAreas
