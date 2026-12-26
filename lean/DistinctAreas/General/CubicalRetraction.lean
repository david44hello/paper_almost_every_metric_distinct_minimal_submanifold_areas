/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import MinimalEquidistribution.Defs.CubicalCohomology
public import MinimalEquidistribution.Proofs.CubicalSubdivision

/-!
# Open neighborhood retraction onto a cubical subcomplex

Every subcomplex `A` of a finite cubical complex `X` in `[0, 1]^N` admits an open neighborhood
`U ⊆ |X|` containing `|A|` and a continuous map `r : U → |A|` such that the inclusion `U → |X|`
is homotopic in `|X|` to the composition `U → |A| → |X|` (constructed by removing maximal cells
of `X \ A` one at a time via radial projection from each cell's center).
-/

@[expose] public section

open scoped Topology
open Set

namespace DistinctAreas

open MinimalEquidistribution

private def cellDim {N L : ℕ} (α : Fin N → Fin (2 * L + 1)) : ℕ :=
  (Finset.univ.filter fun i : Fin N => (α i).1 % 2 = 1).card

private theorem cellDim_lt_of_isCubeFace_ne {N L : ℕ} {β α : Fin N → Fin (2 * L + 1)}
    (hface : IsCubeFace β α) (hne : β ≠ α) : cellDim β < cellDim α := by
  refine Finset.card_lt_card ?_
  rw [Finset.ssubset_iff_subset_ne]
  constructor
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rcases hface i with hEq | ⟨hodd, _⟩
    · rwa [← hEq]
    · exact hodd
  · intro hEq
    apply hne
    funext i
    rcases hface i with h | ⟨hodd, hleft | hright⟩
    · exact h
    · have hi : i ∈ Finset.univ.filter fun j : Fin N => (α j).1 % 2 = 1 := by
        simp [hodd]
      rw [← hEq] at hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      omega
    · have hi : i ∈ Finset.univ.filter fun j : Fin N => (α j).1 % 2 = 1 := by
        simp [hodd]
      rw [← hEq] at hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      omega

private noncomputable def cellCenter {N L : ℕ} (α : Fin N → Fin (2 * L + 1)) : Fin N → ℝ :=
  fun i =>
    if (α i).1 % 2 = 0 then (((α i).1 / 2 : ℕ) : ℝ) / (L : ℝ)
    else ((((α i).1 / 2 : ℕ) : ℝ) + 1 / 2) / (L : ℝ)

private theorem isCubeFace_of_interior_mem_cubeCell {N L : ℕ} (hL : 1 ≤ L)
    {α β : Fin N → Fin (2 * L + 1)} {x : Fin N → ℝ}
    (hxα : ∀ i,
      ((α i).1 % 2 = 0 → x i = (((α i).1 / 2 : ℕ) : ℝ) / (L : ℝ)) ∧
      ((α i).1 % 2 = 1 →
        (((α i).1 / 2 : ℕ) : ℝ) / (L : ℝ) < x i ∧
        x i < (((α i).1 / 2 + 1 : ℕ) : ℝ) / (L : ℝ)))
    (hxβ : x ∈ cubeCell β) : IsCubeFace α β := by
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  intro i
  have hβi := hxβ i
  by_cases hα : (α i).1 % 2 = 0
  · have hxi : x i = (((α i).1 / 2 : ℕ) : ℝ) / (L : ℝ) := (hxα i).1 hα
    by_cases hβ : (β i).1 % 2 = 0
    · simp only [coordCell, hβ, ↓reduceIte, mem_singleton_iff] at hβi
      rw [hxi] at hβi
      have hdiv : ((α i).1 / 2 : ℕ) = ((β i).1 / 2 : ℕ) := by
        exact_mod_cast (div_left_inj' hLpos.ne').1 hβi
      left; exact Fin.ext (by omega)
    · have hβodd : (β i).1 % 2 = 1 := by omega
      simp only [coordCell, hβ, ↓reduceIte, mem_Icc] at hβi
      rw [hxi] at hβi
      have hle1 : ((β i).1 / 2 : ℕ) ≤ (α i).1 / 2 := by
        exact_mod_cast (div_le_div_iff_of_pos_right hLpos).1 hβi.1
      have hle2 : (α i).1 / 2 ≤ (β i).1 / 2 + 1 := by
        exact_mod_cast (div_le_div_iff_of_pos_right hLpos).1 hβi.2
      right
      refine ⟨hβodd, ?_⟩
      omega
  · have hαodd : (α i).1 % 2 = 1 := by omega
    obtain ⟨hlt1, hlt2⟩ := (hxα i).2 hαodd
    by_cases hβ : (β i).1 % 2 = 0
    · simp only [coordCell, hβ, ↓reduceIte, mem_singleton_iff] at hβi
      rw [hβi] at hlt1 hlt2
      have h1 : (α i).1 / 2 < (β i).1 / 2 := by
        exact_mod_cast (div_lt_div_iff_of_pos_right hLpos).1 hlt1
      have h2 : (β i).1 / 2 < (α i).1 / 2 + 1 := by
        exact_mod_cast (div_lt_div_iff_of_pos_right hLpos).1 hlt2
      omega
    · have hβodd : (β i).1 % 2 = 1 := by omega
      simp only [coordCell, hβ, ↓reduceIte, mem_Icc] at hβi
      have h1 : (α i).1 / 2 < (β i).1 / 2 + 1 := by
        exact_mod_cast (div_lt_div_iff_of_pos_right hLpos).1 (hlt1.trans_le hβi.2)
      have h2 : (β i).1 / 2 < (α i).1 / 2 + 1 := by
        exact_mod_cast (div_lt_div_iff_of_pos_right hLpos).1 (hβi.1.trans_lt hlt2)
      left; exact Fin.ext (by omega)

private theorem cellCenter_not_mem_other {N L : ℕ} (hL : 1 ≤ L)
    {α β : Fin N → Fin (2 * L + 1)} (hmax : IsCubeFace α β → β = α) (hne : β ≠ α) :
    cellCenter α ∉ cubeCell β := by
  intro hmem
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hface : IsCubeFace α β := isCubeFace_of_interior_mem_cubeCell hL (fun i => by
    constructor
    · intro h0; simp [cellCenter, h0]
    · intro h1
      have hne0 : (α i).1 % 2 ≠ 0 := by omega
      simp only [cellCenter, hne0, ↓reduceIte]
      constructor
      · exact div_lt_div_of_pos_right (by linarith) hLpos
      · refine div_lt_div_of_pos_right ?_ hLpos
        push_cast; linarith) hmem
  exact hne (hmax hface)

private theorem continuous_of_closed_cover {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {A B : Set X} (hA : IsClosed A) (hB : IsClosed B) (hcov : A ∪ B = univ)
    {f : X → Y} (hfA : ContinuousOn f A) (hfB : ContinuousOn f B) : Continuous f :=
  continuousOn_univ.mp (hcov ▸ hfA.union_of_isClosed hfB hA hB)

private theorem exists_one_step_retract {N L : ℕ}
    (X : CubicalComplex N L) {α : Fin N → Fin (2 * L + 1)} (hα : α ∈ X.cells)
    (hmax : ∀ β ∈ X.cells, IsCubeFace α β → β = α) :
    let B : CubicalComplex N L :=
      ⟨X.pos, X.cells.erase α, fun {γ δ} hγ hface => by
        rw [Finset.mem_erase] at hγ ⊢
        refine ⟨?_, X.face_closed hγ.2 hface⟩
        intro hδα; subst hδα
        exact hγ.1 (hmax γ hγ.2 hface)⟩
    have hcar : B.carrier ⊆ X.carrier := fun _ hx =>
      let ⟨β, hβ, hxβ⟩ := mem_iUnion₂.1 hx
      mem_iUnion₂.2 ⟨β, Finset.mem_of_mem_erase hβ, hxβ⟩
    ∃ (V : Set X.carrier), IsOpen V ∧
      (∀ x : B.carrier, (⟨x.1, hcar x.2⟩ : X.carrier) ∈ V) ∧
      ∃ (ρ : C(V, B.carrier)) (H : C(unitInterval × V, V)),
        (∀ u : V, H (0, u) = u) ∧
        (∀ u : V, (H (1, u)).1 = ⟨(ρ u).1, hcar (ρ u).2⟩) ∧
        (∀ x : B.carrier, ∀ hx : (⟨x.1, hcar x.2⟩ : X.carrier) ∈ V,
          ρ ⟨⟨x.1, hcar x.2⟩, hx⟩ = x) ∧
        (∀ (s : unitInterval) (u : V), ρ (H (s, u)) = ρ u) := by
  classical
  intro B hcar
  have hL : 1 ≤ L := X.pos
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  set c : Fin N → ℝ := cellCenter α
  have hc_notB : c ∉ B.carrier := by
    intro hcB
    obtain ⟨β, hβ, hmem⟩ := mem_iUnion₂.1 hcB
    rw [Finset.mem_erase] at hβ
    exact cellCenter_not_mem_other hL (fun hf => hmax β hβ.2 hf) hβ.1 hmem
  let V : Set X.carrier := {u | u.1 ≠ c}
  have hV_open : IsOpen V := isClosed_singleton.isOpen_compl.preimage continuous_subtype_val
  have hBV : ∀ x : B.carrier, (⟨x.1, hcar x.2⟩ : X.carrier) ∈ V :=
    fun x hEq => hc_notB (hEq ▸ x.2)
  set act : Finset (Fin N) := Finset.univ.filter fun i => (α i).1 % 2 = 1
  by_cases hact : act.Nonempty
  · -- Active coordinates exist (`cellDim α ≥ 1`): radial projection from `c`.
    let tMax : (Fin N → ℝ) → ℝ := fun x => (act.sup' hact fun i => |x i - c i|) * (2 * (L : ℝ))
    have htMax_cont : Continuous tMax := by
      have hsup : ∀ (s : Finset (Fin N)) (hs : s.Nonempty),
          Continuous fun x : Fin N → ℝ => s.sup' hs fun i => |x i - c i| := by
        intro s
        induction s using Finset.induction with
        | empty => intro hs; exact False.elim (Finset.not_nonempty_empty hs)
        | @insert i s hi ih =>
          intro _
          by_cases hs : s.Nonempty
          · have hEq : (fun x : Fin N → ℝ => (insert i s).sup' (Finset.insert_nonempty i s)
                fun j => |x j - c j|) =
                fun x => max |x i - c i| (s.sup' hs fun j => |x j - c j|) := by
              funext x; rw [Finset.sup'_insert]
            rw [hEq]
            exact (((continuous_apply i).sub continuous_const).abs).max (ih hs)
          · rw [Finset.not_nonempty_iff_eq_empty] at hs
            subst hs
            simpa using ((continuous_apply i).sub continuous_const).abs
      exact (hsup act hact).mul continuous_const
    have htMax_pos : ∀ x ∈ cubeCell α, x ≠ c → 0 < tMax x := by
      intro x hx hne
      have hex : ∃ i ∈ act, x i ≠ c i := by
        by_contra hall
        push Not at hall
        apply hne; funext i
        by_cases hi : (α i).1 % 2 = 1
        · exact hall i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)
        · have h0 : (α i).1 % 2 = 0 := by omega
          have hxi := hx i
          simp only [coordCell, h0, ↓reduceIte, mem_singleton_iff] at hxi
          simp [c, cellCenter, h0, hxi]
      obtain ⟨i, hi, hxi⟩ := hex
      have hpos : 0 < |x i - c i| := abs_pos.2 (sub_ne_zero.2 hxi)
      have hle : |x i - c i| ≤ act.sup' hact fun j => |x j - c j| :=
        Finset.le_sup' (f := fun j => |x j - c j|) hi
      exact mul_pos (hpos.trans_le hle) (by positivity)
    have htMax_le_one : ∀ x ∈ cubeCell α, tMax x ≤ 1 := by
      intro x hx
      have hle : (act.sup' hact fun i => |x i - c i|) ≤ 1 / (2 * (L : ℝ)) := by
        refine Finset.sup'_le hact _ fun i hi => ?_
        have hodd : (α i).1 % 2 = 1 := (Finset.mem_filter.1 hi).2
        have hne0 : (α i).1 % 2 ≠ 0 := by omega
        have hxi := hx i
        simp only [coordCell, hne0, ↓reduceIte, mem_Icc] at hxi
        have hci : c i = ((((α i).1 / 2 : ℕ) : ℝ) + 1 / 2) / (L : ℝ) := by
          simp [c, cellCenter, hne0]
        rw [hci, abs_le]
        have h1 : (((α i).1 / 2 : ℕ) : ℝ) / (L : ℝ) ≤ x i := hxi.1
        have h2 : x i ≤ (((α i).1 / 2 + 1 : ℕ) : ℝ) / (L : ℝ) := hxi.2
        push_cast at h2
        constructor
        · have : - (1 / (2 * (L : ℝ))) = ((((α i).1 / 2 : ℕ) : ℝ) / (L : ℝ)) -
              ((((α i).1 / 2 : ℕ) : ℝ) + 1 / 2) / (L : ℝ) := by field_simp; ring
          linarith
        · have : 1 / (2 * (L : ℝ)) = ((((α i).1 / 2 : ℕ) : ℝ) + 1) / (L : ℝ) -
              ((((α i).1 / 2 : ℕ) : ℝ) + 1 / 2) / (L : ℝ) := by field_simp; ring
          linarith
      calc tMax x = (act.sup' hact fun i => |x i - c i|) * (2 * (L : ℝ)) := rfl
        _ ≤ (1 / (2 * (L : ℝ))) * (2 * (L : ℝ)) :=
            mul_le_mul_of_nonneg_right hle (by positivity)
        _ = 1 := by field_simp
    have htMax_eq_one_of_B : ∀ x ∈ cubeCell α, x ∈ B.carrier → tMax x = 1 := by
      intro x hxα hxB
      refine le_antisymm (htMax_le_one x hxα) ?_
      by_contra hlt
      push Not at hlt
      obtain ⟨β, hβ, hxβ⟩ := mem_iUnion₂.1 hxB
      rw [Finset.mem_erase] at hβ
      have hface : IsCubeFace α β := isCubeFace_of_interior_mem_cubeCell hL (fun i => by
        constructor
        · intro h0
          have hxi := hxα i
          simpa [coordCell, h0] using hxi
        · intro h1
          have hi : i ∈ act := Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩
          have hne0 : (α i).1 % 2 ≠ 0 := by omega
          have hle : |x i - c i| * (2 * (L : ℝ)) < 1 :=
            (mul_le_mul_of_nonneg_right (Finset.le_sup' (f := fun j => |x j - c j|) hi)
              (by positivity)).trans_lt hlt
          have hci : c i = ((((α i).1 / 2 : ℕ) : ℝ) + 1 / 2) / (L : ℝ) := by
            simp [c, cellCenter, hne0]
          rw [hci] at hle
          have habs : |x i - ((((α i).1 / 2 : ℕ) : ℝ) + 1 / 2) / (L : ℝ)| < 1 / (2 * (L : ℝ)) := by
            rwa [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (L : ℝ))]
          rw [abs_lt] at habs
          constructor
          · have : ((((α i).1 / 2 : ℕ) : ℝ) + 1 / 2) / (L : ℝ) - 1 / (2 * (L : ℝ)) =
                (((α i).1 / 2 : ℕ) : ℝ) / (L : ℝ) := by field_simp; ring
            linarith [habs.1]
          · push_cast
            have : ((((α i).1 / 2 : ℕ) : ℝ) + 1 / 2) / (L : ℝ) + 1 / (2 * (L : ℝ)) =
                ((((α i).1 / 2 : ℕ) : ℝ) + 1) / (L : ℝ) := by field_simp; ring
            linarith [habs.2]) hxβ
      exact hβ.1 (hmax β hβ.2 hface)
    let proj : (Fin N → ℝ) → (Fin N → ℝ) := fun x i => c i + (1 / tMax x) * (x i - c i)
    have hproj_mem_α : ∀ x ∈ cubeCell α, x ≠ c → proj x ∈ cubeCell α := by
      intro x hx hne i
      have htp : 0 < tMax x := htMax_pos x hx hne
      by_cases h0 : (α i).1 % 2 = 0
      · have hxi := hx i
        simp only [coordCell, h0, ↓reduceIte, mem_singleton_iff] at hxi ⊢
        have hci : c i = (((α i).1 / 2 : ℕ) : ℝ) / (L : ℝ) := by simp [c, cellCenter, h0]
        simp [proj, hxi, hci]
      · have h1 : (α i).1 % 2 = 1 := by omega
        have hi : i ∈ act := Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩
        have hci : c i = ((((α i).1 / 2 : ℕ) : ℝ) + 1 / 2) / (L : ℝ) := by
          simp [c, cellCenter, h0]
        have hbound : |x i - c i| / tMax x ≤ 1 / (2 * (L : ℝ)) := by
          rw [div_le_iff₀ htp]
          have hsup := Finset.le_sup' (f := fun j => |x j - c j|) hi
          change |x i - c i| ≤ 1 / (2 * (L : ℝ)) * ((act.sup' hact fun j => |x j - c j|) * (2 * (L : ℝ)))
          have hEq : 1 / (2 * (L : ℝ)) * ((act.sup' hact fun j => |x j - c j|) * (2 * (L : ℝ))) =
              act.sup' hact fun j => |x j - c j| := by field_simp
          rw [hEq]; exact hsup
        have habs : |proj x i - c i| ≤ 1 / (2 * (L : ℝ)) := by
          have hEq : proj x i - c i = (x i - c i) / tMax x := by simp [proj]; ring
          rw [hEq, abs_div, abs_of_pos htp]
          exact hbound
        rw [abs_le, hci] at habs
        simp only [coordCell, h0, ↓reduceIte, mem_Icc]
        constructor
        · have : ((((α i).1 / 2 : ℕ) : ℝ) + 1 / 2) / (L : ℝ) - 1 / (2 * (L : ℝ)) =
              (((α i).1 / 2 : ℕ) : ℝ) / (L : ℝ) := by field_simp; ring
          linarith [habs.1]
        · push_cast
          have : ((((α i).1 / 2 : ℕ) : ℝ) + 1 / 2) / (L : ℝ) + 1 / (2 * (L : ℝ)) =
              ((((α i).1 / 2 : ℕ) : ℝ) + 1) / (L : ℝ) := by field_simp; ring
          linarith [habs.2]
    have hproj_mem_B : ∀ x ∈ cubeCell α, x ≠ c → proj x ∈ B.carrier := by
      intro x hx hne
      have htp : 0 < tMax x := htMax_pos x hx hne
      have hpα : proj x ∈ cubeCell α := hproj_mem_α x hx hne
      obtain ⟨i₀, hi₀, hsup_eq⟩ := Finset.exists_mem_eq_sup' hact (fun i => |x i - c i|)
      have hodd : (α i₀).1 % 2 = 1 := (Finset.mem_filter.1 hi₀).2
      have hne0 : (α i₀).1 % 2 ≠ 0 := by omega
      have hci₀ : c i₀ = ((((α i₀).1 / 2 : ℕ) : ℝ) + 1 / 2) / (L : ℝ) := by
        simp [c, cellCenter, hne0]
      have htEq : tMax x = |x i₀ - c i₀| * (2 * (L : ℝ)) := by
        simp only [tMax, hsup_eq]
      have habs_pos : 0 < |x i₀ - c i₀| := by
        by_contra h0
        have hzero : |x i₀ - c i₀| = 0 := le_antisymm (not_lt.1 h0) (abs_nonneg _)
        rw [hzero, zero_mul] at htEq
        exact htp.ne' htEq
      have hproj_i₀ : |proj x i₀ - c i₀| = 1 / (2 * (L : ℝ)) := by
        have hEq : proj x i₀ - c i₀ = (x i₀ - c i₀) / tMax x := by simp [proj]; ring
        rw [hEq, abs_div, abs_of_pos htp, htEq]
        field_simp [habs_pos.ne']
      rcases eq_or_eq_neg_of_abs_eq hproj_i₀ with hpos | hneg
      · -- Upper endpoint: `(α i₀).1 + 1`
        have hlt : (α i₀).1 + 1 < 2 * L + 1 := by
          have := (α i₀).2; omega
        let β : Fin N → Fin (2 * L + 1) := Function.update α i₀ ⟨(α i₀).1 + 1, hlt⟩
        have hface : IsCubeFace β α := by
          intro i
          by_cases hi : i = i₀
          · subst hi; right; exact ⟨hodd, Or.inr (by simp [β])⟩
          · left; simp [β, hi]
        have hne_α : β ≠ α := by
          intro hEq
          have := congrArg (fun f => (f i₀).1) hEq
          simp [β] at this
        have hβB : β ∈ B.cells := Finset.mem_erase.2 ⟨hne_α, X.face_closed hα hface⟩
        refine mem_iUnion₂.2 ⟨β, hβB, fun i => ?_⟩
        by_cases hi : i = i₀
        · subst hi
          have heven : (β i).1 % 2 = 0 := by simp [β]; omega
          have hdiv : (β i).1 / 2 = (α i).1 / 2 + 1 := by simp [β]; omega
          simp only [coordCell, heven, ↓reduceIte, mem_singleton_iff, hdiv]
          push_cast
          have : ((((α i).1 / 2 : ℕ) : ℝ) + 1 / 2) / (L : ℝ) + 1 / (2 * (L : ℝ)) =
              ((((α i).1 / 2 : ℕ) : ℝ) + 1) / (L : ℝ) := by field_simp; ring
          linarith [hpos, hci₀]
        · simpa [β, hi] using hpα i
      · -- Lower endpoint: `(α i₀).1 - 1`
        have hlt : (α i₀).1 - 1 < 2 * L + 1 := by
          have := (α i₀).2; omega
        let β : Fin N → Fin (2 * L + 1) := Function.update α i₀ ⟨(α i₀).1 - 1, hlt⟩
        have hface : IsCubeFace β α := by
          intro i
          by_cases hi : i = i₀
          · subst hi; right; exact ⟨hodd, Or.inl (by simp [β])⟩
          · left; simp [β, hi]
        have hne_α : β ≠ α := by
          intro hEq
          have := congrArg (fun f => (f i₀).1) hEq
          simp [β] at this; omega
        have hβB : β ∈ B.cells := Finset.mem_erase.2 ⟨hne_α, X.face_closed hα hface⟩
        refine mem_iUnion₂.2 ⟨β, hβB, fun i => ?_⟩
        by_cases hi : i = i₀
        · subst hi
          have heven : (β i).1 % 2 = 0 := by simp [β]; omega
          have hdiv : (β i).1 / 2 = (α i).1 / 2 := by simp [β]; omega
          simp only [coordCell, heven, ↓reduceIte, mem_singleton_iff, hdiv]
          have : ((((α i).1 / 2 : ℕ) : ℝ) + 1 / 2) / (L : ℝ) - 1 / (2 * (L : ℝ)) =
              (((α i).1 / 2 : ℕ) : ℝ) / (L : ℝ) := by field_simp; ring
          linarith [hneg, hci₀]
        · simpa [β, hi] using hpα i
    have hX_split : ∀ u : X.carrier, u.1 ∈ B.carrier ∨ u.1 ∈ cubeCell α := by
      intro u
      obtain ⟨β, hβ, huβ⟩ := mem_iUnion₂.1 u.2
      by_cases hβα : β = α
      · exact Or.inr (hβα ▸ huβ)
      · exact Or.inl (mem_iUnion₂.2 ⟨β, Finset.mem_erase.2 ⟨hβα, hβ⟩, huβ⟩)
    let ρFun : V → Fin N → ℝ := fun u => if u.1.1 ∈ B.carrier then u.1.1 else proj u.1.1
    have hρ_eq_proj : ∀ u : V, u.1.1 ∈ cubeCell α → ρFun u = proj u.1.1 := by
      intro u huα
      simp only [ρFun]
      split_ifs with huB
      · funext i
        simp [proj, htMax_eq_one_of_B u.1.1 huα huB]
      · rfl
    have hρ_mem : ∀ u : V, ρFun u ∈ B.carrier := by
      intro u
      simp only [ρFun]
      split_ifs with huB
      · exact huB
      · rcases hX_split u.1 with h | h
        · exact absurd h huB
        · exact hproj_mem_B u.1.1 h u.2
    have hρ_cont : Continuous ρFun := by
      let S₁ : Set V := {u | u.1.1 ∈ B.carrier}
      let S₂ : Set V := {u | u.1.1 ∈ cubeCell α}
      have hS₁ : IsClosed S₁ :=
        (CubicalComplex.isCompact_carrier B).isClosed.preimage (continuous_subtype_val.comp continuous_subtype_val)
      have hS₂ : IsClosed S₂ :=
        (CubicalComplex.isCompact_cubeCell α).isClosed.preimage (continuous_subtype_val.comp continuous_subtype_val)
      have hcov : S₁ ∪ S₂ = univ := by
        ext u; simp only [mem_union, mem_univ, iff_true]; exact hX_split u.1
      refine continuous_of_closed_cover hS₁ hS₂ hcov ?_ ?_
      · refine (continuous_subtype_val.comp continuous_subtype_val).continuousOn.congr fun u hu => ?_
        have huB : u.1.1 ∈ B.carrier := hu
        simp [ρFun, huB]
      · have hproj_cont : ContinuousOn (fun u : V => proj u.1.1) S₂ := by
          refine continuousOn_pi.2 fun i => ?_
          have ht_ne : ∀ u ∈ S₂, tMax u.1.1 ≠ 0 := fun u hu => (htMax_pos u.1.1 hu u.2).ne'
          refine continuousOn_const.add ((continuousOn_const.div
            (htMax_cont.comp (continuous_subtype_val.comp continuous_subtype_val)).continuousOn
            ht_ne).mul (((continuous_apply i).comp
            (continuous_subtype_val.comp continuous_subtype_val)).sub continuous_const).continuousOn)
        exact hproj_cont.congr fun u hu => hρ_eq_proj u hu
    let ρ : C(V, B.carrier) := ⟨fun u => ⟨ρFun u, hρ_mem u⟩, hρ_cont.subtype_mk _⟩
    -- Straight-line homotopy `H(s, u) = (1 - s) u + s ρ(u)` inside `V`.
    let HFun : unitInterval × V → Fin N → ℝ :=
      fun p i => (1 - (p.1 : ℝ)) * p.2.1.1 i + (p.1 : ℝ) * ρFun p.2 i
    have hH_mem_X : ∀ p : unitInterval × V, HFun p ∈ X.carrier := by
      rintro ⟨s, u⟩
      by_cases huB : u.1.1 ∈ B.carrier
      · have hEq : HFun (s, u) = u.1.1 := by
          funext i; simp [HFun, ρFun, huB]; ring
        rw [hEq]; exact u.1.2
      · have huα : u.1.1 ∈ cubeCell α := (hX_split u.1).resolve_left huB
        have hEqρ : ρFun u = proj u.1.1 := hρ_eq_proj u huα
        have hpα : proj u.1.1 ∈ cubeCell α := hproj_mem_α u.1.1 huα u.2
        refine mem_iUnion₂.2 ⟨α, hα, fun i => ?_⟩
        have hs0 : 0 ≤ (s : ℝ) := s.2.1
        have hs1 : (s : ℝ) ≤ 1 := s.2.2
        have hxi := huα i
        have hpi := hpα i
        simp only [HFun, hEqρ]
        by_cases h0 : (α i).1 % 2 = 0
        · simp only [coordCell, h0, ↓reduceIte, mem_singleton_iff] at hxi hpi ⊢
          rw [hxi, hpi]; ring
        · simp only [coordCell, h0, ↓reduceIte, mem_Icc] at hxi hpi ⊢
          constructor <;> nlinarith
    have hH_ne_c : ∀ p : unitInterval × V, HFun p ≠ c := by
      rintro ⟨s, u⟩
      by_cases huB : u.1.1 ∈ B.carrier
      · have hEq : HFun (s, u) = u.1.1 := by
          funext i; simp [HFun, ρFun, huB]; ring
        rw [hEq]; exact u.2
      · have huα : u.1.1 ∈ cubeCell α := (hX_split u.1).resolve_left huB
        have hEqρ : ρFun u = proj u.1.1 := hρ_eq_proj u huα
        have htp : 0 < tMax u.1.1 := htMax_pos u.1.1 huα u.2
        have htle : tMax u.1.1 ≤ 1 := htMax_le_one u.1.1 huα
        set lam : ℝ := (1 - (s : ℝ)) + (s : ℝ) / tMax u.1.1
        have hlam_ge : 1 ≤ lam := by
          have hs0 : 0 ≤ (s : ℝ) := s.2.1
          have h1 : (s : ℝ) ≤ (s : ℝ) / tMax u.1.1 := by
            rw [le_div_iff₀ htp]; nlinarith
          linarith
        have hdiff : ∀ i, HFun (s, u) i - c i = lam * (u.1.1 i - c i) := fun i => by
          simp only [HFun, hEqρ, proj, lam]; ring
        intro hEq
        apply u.2; funext i
        have h0 : HFun (s, u) i - c i = 0 := by rw [hEq, sub_self]
        rw [hdiff i] at h0
        have : u.1.1 i - c i = 0 := (mul_eq_zero.1 h0).resolve_left (by linarith)
        linarith
    have hH_cont : Continuous HFun := by
      refine continuous_pi fun i => ?_
      have h1 : Continuous fun p : unitInterval × V => (1 - (p.1 : ℝ)) * p.2.1.1 i :=
        (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
          ((continuous_apply i).comp
            (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)))
      have h2 : Continuous fun p : unitInterval × V => (p.1 : ℝ) * ρFun p.2 i :=
        (continuous_subtype_val.comp continuous_fst).mul
          ((continuous_apply i).comp (hρ_cont.comp continuous_snd))
      exact h1.add h2
    let H : C(unitInterval × V, V) :=
      ⟨fun p => ⟨⟨HFun p, hH_mem_X p⟩, hH_ne_c p⟩, (hH_cont.subtype_mk _).subtype_mk _⟩
    refine ⟨V, hV_open, hBV, ρ, H, ?_, ?_, ?_, ?_⟩
    · intro u
      apply Subtype.ext; apply Subtype.ext; funext i
      simp [H, HFun]
    · intro u
      apply Subtype.ext; funext i
      simp [H, HFun, ρ]
    · intro x hx
      apply Subtype.ext; simp [ρ, ρFun, x.2]
    · intro s u
      by_cases huB : u.1.1 ∈ B.carrier
      · have hEq : H (s, u) = u := by
          apply Subtype.ext; apply Subtype.ext; funext i
          simp [H, HFun, ρFun, huB]; ring
        rw [hEq]
      · have huα : u.1.1 ∈ cubeCell α := (hX_split u.1).resolve_left huB
        have hEqρ : ρFun u = proj u.1.1 := hρ_eq_proj u huα
        have htp : 0 < tMax u.1.1 := htMax_pos u.1.1 huα u.2
        have htle : tMax u.1.1 ≤ 1 := htMax_le_one u.1.1 huα
        set lam : ℝ := (1 - (s : ℝ)) + (s : ℝ) / tMax u.1.1
        have hlam_pos : 0 < lam := by
          have hs0 : 0 ≤ (s : ℝ) := s.2.1
          have h1 : (s : ℝ) ≤ (s : ℝ) / tMax u.1.1 := by
            rw [le_div_iff₀ htp]; nlinarith
          linarith
        have hdiff : ∀ i, HFun (s, u) i - c i = lam * (u.1.1 i - c i) := fun i => by
          simp only [HFun, hEqρ, proj, lam]; ring
        have hHα : HFun (s, u) ∈ cubeCell α := by
          have hpα : proj u.1.1 ∈ cubeCell α := hproj_mem_α u.1.1 huα u.2
          intro i
          have hs0 : 0 ≤ (s : ℝ) := s.2.1
          have hs1 : (s : ℝ) ≤ 1 := s.2.2
          have hxi := huα i
          have hpi := hpα i
          simp only [HFun, hEqρ]
          by_cases h0 : (α i).1 % 2 = 0
          · simp only [coordCell, h0, ↓reduceIte, mem_singleton_iff] at hxi hpi ⊢
            rw [hxi, hpi]; ring
          · simp only [coordCell, h0, ↓reduceIte, mem_Icc] at hxi hpi ⊢
            constructor <;> nlinarith
        have htH : tMax (HFun (s, u)) = lam * tMax u.1.1 := by
          simp only [tMax]
          have hsup : (act.sup' hact fun i => |HFun (s, u) i - c i|) =
              lam * (act.sup' hact fun i => |u.1.1 i - c i|) := by
            refine le_antisymm ?_ ?_
            · refine Finset.sup'_le hact _ fun i hi => ?_
              rw [hdiff i, abs_mul, abs_of_pos hlam_pos]
              exact mul_le_mul_of_nonneg_left
                (Finset.le_sup' (f := fun j => |u.1.1 j - c j|) hi) hlam_pos.le
            · obtain ⟨i₀, hi₀, hsup_eq⟩ := Finset.exists_mem_eq_sup' hact (fun i => |u.1.1 i - c i|)
              calc lam * (act.sup' hact fun i => |u.1.1 i - c i|)
                  = lam * |u.1.1 i₀ - c i₀| := by rw [hsup_eq]
                _ = |HFun (s, u) i₀ - c i₀| := by rw [hdiff i₀, abs_mul, abs_of_pos hlam_pos]
                _ ≤ act.sup' hact fun j => |HFun (s, u) j - c j| :=
                    Finset.le_sup' (f := fun j => |HFun (s, u) j - c j|) hi₀
          rw [hsup]; ring
        apply Subtype.ext
        change ρFun (H (s, u)) = ρFun u
        rw [hρ_eq_proj (H (s, u)) hHα, hEqρ]
        funext i
        change c i + (1 / tMax (HFun (s, u))) * (HFun (s, u) i - c i) =
            c i + (1 / tMax u.1.1) * (u.1.1 i - c i)
        rw [htH, hdiff i]
        field_simp [hlam_pos.ne', htp.ne']
  · -- `cellDim α = 0`: `cubeCell α = {c}` is an isolated point!
    have hcube_eq : cubeCell α = {c} := by
      ext x; simp only [mem_singleton_iff]
      constructor
      · intro hx; funext i
        have h0 : (α i).1 % 2 = 0 := by
          by_contra hne0
          exact hact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩⟩
        have hxi := hx i
        simp only [coordCell, h0, ↓reduceIte, mem_singleton_iff] at hxi
        simp [c, cellCenter, h0, hxi]
      · rintro rfl i
        have h0 : (α i).1 % 2 = 0 := by
          by_contra hne0
          exact hact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩⟩
        simp [coordCell, c, cellCenter, h0]
    have hV_sub_B : ∀ u : V, u.1.1 ∈ B.carrier := by
      intro u
      obtain ⟨β, hβ, huβ⟩ := mem_iUnion₂.1 u.1.2
      have hβα : β ≠ α := by
        rintro rfl
        rw [hcube_eq, mem_singleton_iff] at huβ
        exact u.2 huβ
      exact mem_iUnion₂.2 ⟨β, Finset.mem_erase.2 ⟨hβα, hβ⟩, huβ⟩
    let ρ : C(V, B.carrier) :=
      ⟨fun u => ⟨u.1.1, hV_sub_B u⟩, (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
    let H : C(unitInterval × V, V) := ⟨fun p => p.2, continuous_snd⟩
    exact ⟨V, hV_open, hBV, ρ, H, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- Strong induction version of open-neighborhood deformation retraction onto a cubical subcomplex. -/
private theorem exists_open_strong_retract_aux {N L : ℕ} :
    ∀ (k : ℕ) (X A : CubicalComplex N L) (hsub : A.cells ⊆ X.cells),
      (X.cells \ A.cells).card = k →
      have hcar : A.carrier ⊆ X.carrier :=
        fun _ hx => let ⟨α, hα, hxα⟩ := mem_iUnion₂.1 hx; mem_iUnion₂.2 ⟨α, hsub hα, hxα⟩
      ∃ (U : Set X.carrier), IsOpen U ∧
        (∀ x : A.carrier, (⟨x.1, hcar x.2⟩ : X.carrier) ∈ U) ∧
        ∃ (r : C(U, A.carrier)) (H : C(unitInterval × U, U)),
          (∀ u : U, H (0, u) = u) ∧
          (∀ u : U, (H (1, u)).1 = ⟨(r u).1, hcar (r u).2⟩) := by
  intro k
  induction k with
  | zero =>
    intro X A hsub hcard hcar
    have hEq : A.cells = X.cells := by
      rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at hcard
      exact Finset.Subset.antisymm hsub hcard
    have hcar_eq : X.carrier = A.carrier := by simp [CubicalComplex.carrier, hEq]
    refine ⟨univ, isOpen_univ, fun _ => trivial,
      ⟨fun u => ⟨u.1.1, hcar_eq ▸ u.1.2⟩,
        (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩,
      ⟨fun p => p.2, continuous_snd⟩, fun _ => rfl, fun _ => rfl⟩
  | succ k ih =>
    intro X A hsub hcard hcar
    have hne : (X.cells \ A.cells).Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨α, hα_sdiff, hα_max⟩ := Finset.exists_max_image (X.cells \ A.cells) cellDim hne
    have hαX : α ∈ X.cells := (Finset.mem_sdiff.1 hα_sdiff).1
    have hαnotA : α ∉ A.cells := (Finset.mem_sdiff.1 hα_sdiff).2
    have hmax : ∀ β ∈ X.cells, IsCubeFace α β → β = α := by
      intro β hβ hface
      by_contra hβα
      have hlt : cellDim α < cellDim β := cellDim_lt_of_isCubeFace_ne hface (Ne.symm hβα)
      have hβnotA : β ∉ A.cells := fun hβA => hαnotA (A.face_closed hβA hface)
      exact not_lt.2 (hα_max β (Finset.mem_sdiff.2 ⟨hβ, hβnotA⟩)) hlt
    obtain ⟨V, hV_open, hBV, ρ, H₁, hH₁0, hH₁1, hρB, hρH₁⟩ :=
      exists_one_step_retract X hαX hmax
    let B : CubicalComplex N L :=
      ⟨X.pos, X.cells.erase α, fun {γ δ} hγ hface => by
        rw [Finset.mem_erase] at hγ ⊢
        refine ⟨?_, X.face_closed hγ.2 hface⟩
        intro hδα; subst hδα
        exact hγ.1 (hmax γ hγ.2 hface)⟩
    have hAB : A.cells ⊆ B.cells := fun β hβ =>
      Finset.mem_erase.2 ⟨fun hEq => hαnotA (hEq ▸ hβ), hsub hβ⟩
    have hcardB : (B.cells \ A.cells).card = k := by
      have hEq : B.cells \ A.cells = (X.cells \ A.cells).erase α := by
        ext β; simp [B, Finset.mem_sdiff, Finset.mem_erase]; tauto
      rw [hEq, Finset.card_erase_of_mem hα_sdiff, hcard]; omega
    obtain ⟨U', hU'_open, hAU', r', H₂, hH₂0, hH₂1⟩ := ih B A hAB hcardB
    have hcarB : B.carrier ⊆ X.carrier := fun _ hx =>
      let ⟨β, hβ, hxβ⟩ := mem_iUnion₂.1 hx
      mem_iUnion₂.2 ⟨β, Finset.mem_of_mem_erase hβ, hxβ⟩
    have hcarAB : A.carrier ⊆ B.carrier := fun _ hx =>
      let ⟨β, hβ, hxβ⟩ := mem_iUnion₂.1 hx
      mem_iUnion₂.2 ⟨β, hAB hβ, hxβ⟩
    -- Pull back `U'` along `ρ : V → B.carrier`.
    let U : Set X.carrier := {u | ∃ hu : u ∈ V, ρ ⟨u, hu⟩ ∈ U'}
    have hU_open : IsOpen U := by
      have hpre : IsOpen (ρ ⁻¹' U') := hU'_open.preimage ρ.continuous
      rw [isOpen_induced_iff] at hpre
      obtain ⟨W, hW_open, hW_eq⟩ := hpre
      have hEq : U = V ∩ W := by
        ext u; constructor
        · rintro ⟨hu, hρu⟩
          have : (⟨u, hu⟩ : V) ∈ ρ ⁻¹' U' := hρu
          rw [← hW_eq] at this
          exact ⟨hu, this⟩
        · rintro ⟨hu, hWu⟩
          refine ⟨hu, ?_⟩
          have : (⟨u, hu⟩ : V) ∈ Subtype.val ⁻¹' W := hWu
          rw [hW_eq] at this
          exact this
      rw [hEq]
      exact hV_open.inter hW_open
    have hAU : ∀ x : A.carrier, (⟨x.1, hcar x.2⟩ : X.carrier) ∈ U := fun x => by
      refine ⟨hBV ⟨x.1, hcarAB x.2⟩, ?_⟩
      rw [hρB ⟨x.1, hcarAB x.2⟩ (hBV ⟨x.1, hcarAB x.2⟩)]
      exact hAU' x
    let toU' : C(U, U') :=
      ⟨fun u => ⟨ρ ⟨u.1, u.2.1⟩, u.2.2⟩,
        (ρ.continuous.comp (continuous_subtype_val.subtype_mk fun u : U => u.2.1)).subtype_mk _⟩
    let r : C(U, A.carrier) := r'.comp toU'
    -- Concatenate `H₁` on `[0, 1/2]` and `H₂` on `[1/2, 1]` inside `U`.
    let HFunU : unitInterval × U → U := fun p =>
      if hp1 : (p.1 : ℝ) ≤ 1 / 2 then
        let s : unitInterval := ⟨2 * (p.1 : ℝ), by
          have := p.1.2.1; constructor <;> linarith⟩
        let v : V := H₁ (s, ⟨p.2.1, p.2.2.1⟩)
        ⟨v.1, v.2, by
          have hEq : ρ v = ρ ⟨p.2.1, p.2.2.1⟩ := hρH₁ s ⟨p.2.1, p.2.2.1⟩
          rw [hEq]; exact p.2.2.2⟩
      else
        let s : unitInterval := ⟨2 * (p.1 : ℝ) - 1, by
          have := p.1.2.2; constructor <;> linarith⟩
        let w : U' := H₂ (s, toU' p.2)
        ⟨⟨w.1.1, hcarB w.1.2⟩, hBV w.1, by
          rw [hρB w.1 (hBV w.1)]; exact w.2⟩
    have hHFunU_cont : Continuous HFunU := by
      refine Continuous.subtype_mk ?_ _
      let S₁ : Set (unitInterval × U) := {p | (p.1 : ℝ) ≤ 1 / 2}
      let S₂ : Set (unitInterval × U) := {p | 1 / 2 ≤ (p.1 : ℝ)}
      have hS₁ : IsClosed S₁ :=
        isClosed_le (continuous_subtype_val.comp continuous_fst) continuous_const
      have hS₂ : IsClosed S₂ :=
        isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst)
      have hcov : S₁ ∪ S₂ = univ := by
        ext p; simp only [S₁, S₂, mem_union, mem_ofPred_eq, mem_univ, iff_true]
        exact le_total _ _
      refine continuous_of_closed_cover hS₁ hS₂ hcov ?_ ?_
      · have hc1 : ContinuousOn (fun p : unitInterval × U =>
            H₁ (⟨min 1 (max 0 (2 * (p.1 : ℝ))),
              ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩⟩,
              ⟨p.2.1, p.2.2.1⟩)) S₁ := by
          have hs : Continuous fun p : unitInterval × U =>
              (⟨min 1 (max 0 (2 * (p.1 : ℝ))),
                ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩⟩ : unitInterval) :=
            (continuous_const.min (continuous_const.max
              (continuous_const.mul (continuous_subtype_val.comp continuous_fst)))).subtype_mk _
          have hu : Continuous fun p : unitInterval × U => (⟨p.2.1, p.2.2.1⟩ : V) :=
            (continuous_subtype_val.comp continuous_snd).subtype_mk _
          exact (H₁.continuous.comp (hs.prodMk hu)).continuousOn
        refine (continuous_subtype_val.comp_continuousOn hc1).congr fun p hp => ?_
        have hle : (p.1 : ℝ) ≤ 1 / 2 := hp
        change (HFunU p).1 = _
        dsimp only [HFunU]; rw [dite_eq_left hle]
        change (H₁ (⟨2 * (p.1 : ℝ), _⟩, ⟨p.2.1, p.2.2.1⟩)).1 =
            (H₁ (⟨min 1 (max 0 (2 * (p.1 : ℝ))), _⟩, ⟨p.2.1, p.2.2.1⟩)).1
        have hsEq : (⟨2 * (p.1 : ℝ), by have := p.1.2.1; constructor <;> linarith⟩ : unitInterval) =
            ⟨min 1 (max 0 (2 * (p.1 : ℝ))),
              ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩⟩ :=
          Subtype.ext (by
            simp [max_eq_right (by linarith [p.1.2.1] : (0 : ℝ) ≤ 2 * (p.1 : ℝ)),
              min_eq_right (by linarith : 2 * (p.1 : ℝ) ≤ 1)])
        rw [hsEq]
      · have hc2 : ContinuousOn (fun p : unitInterval × U =>
            (⟨(H₂ (⟨min 1 (max 0 (2 * (p.1 : ℝ) - 1)),
                ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩⟩, toU' p.2)).1.1,
              hcarB (H₂ _).1.2⟩ : X.carrier)) S₂ := by
          have hs : Continuous fun p : unitInterval × U =>
              (⟨min 1 (max 0 (2 * (p.1 : ℝ) - 1)),
                ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩⟩ : unitInterval) :=
            (continuous_const.min (continuous_const.max
              ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).sub
                continuous_const))).subtype_mk _
          have h2 := H₂.continuous.comp (hs.prodMk (toU'.continuous.comp continuous_snd))
          exact ((continuous_subtype_val.comp (continuous_subtype_val.comp h2)).subtype_mk _).continuousOn
        refine hc2.congr fun p hp => ?_
        have hge : 1 / 2 ≤ (p.1 : ℝ) := hp
        change (HFunU p).1 = _
        dsimp only [HFunU]
        by_cases hle : (p.1 : ℝ) ≤ 1 / 2
        · rw [dite_eq_left hle]
          have heq : (p.1 : ℝ) = 1 / 2 := le_antisymm hle hge
          have hs1 : (⟨2 * (p.1 : ℝ), by constructor <;> linarith [p.1.2.1]⟩ : unitInterval) = 1 :=
            Subtype.ext (by simp [heq])
          have hs2 : (⟨min 1 (max 0 (2 * (p.1 : ℝ) - 1)),
              ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩⟩ : unitInterval) = 0 :=
            Subtype.ext (by simp [heq])
          change (H₁ (⟨2 * (p.1 : ℝ), _⟩, ⟨p.2.1, p.2.2.1⟩)).1 = _
          rw [hs1, hH₁1, hs2, hH₂0]
          rfl
        · rw [dite_eq_right hle]
          have h2s : 0 ≤ 2 * (p.1 : ℝ) - 1 := by linarith
          have h2s1 : 2 * (p.1 : ℝ) - 1 ≤ 1 := by linarith [p.1.2.2]
          have hs : (⟨2 * (p.1 : ℝ) - 1, ⟨h2s, h2s1⟩⟩ : unitInterval) =
              ⟨min 1 (max 0 (2 * (p.1 : ℝ) - 1)),
                ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩⟩ :=
            Subtype.ext (by simp [max_eq_right h2s, min_eq_right h2s1])
          change (⟨(H₂ (⟨2 * (p.1 : ℝ) - 1, _⟩, toU' p.2)).1.1, _⟩ : X.carrier) = _
          rw [hs]
    let H : C(unitInterval × U, U) := ⟨HFunU, hHFunU_cont⟩
    refine ⟨U, hU_open, hAU, r, H, ?_, ?_⟩
    · intro u
      apply Subtype.ext
      have h0le : ((0 : unitInterval) : ℝ) ≤ 1 / 2 := by norm_num
      change (HFunU (0, u)).1 = u.1
      dsimp only [HFunU]; rw [dite_eq_left h0le]
      have hs0 : (⟨2 * ((0 : unitInterval) : ℝ), by norm_num⟩ : unitInterval) = 0 :=
        Subtype.ext (by norm_num)
      change (H₁ (⟨2 * ((0 : unitInterval) : ℝ), by norm_num⟩, ⟨u.1, u.2.1⟩)).1 = u.1
      rw [hs0, hH₁0]
    · intro u
      have h1not : ¬ (((1 : unitInterval) : ℝ) ≤ 1 / 2) := by norm_num
      change (HFunU (1, u)).1 = _
      dsimp only [HFunU]; rw [dite_eq_right h1not]
      have hs1 : (⟨2 * ((1 : unitInterval) : ℝ) - 1, by norm_num⟩ : unitInterval) = 1 :=
        Subtype.ext (by norm_num)
      change (⟨(H₂ (⟨2 * ((1 : unitInterval) : ℝ) - 1, by norm_num⟩, toU' u)).1.1, _⟩ : X.carrier) = _
      rw [hs1]
      apply Subtype.ext
      exact congrArg (fun x : B.carrier => x.1) (hH₂1 (toU' u))

/-- Every cubical subcomplex `A` of a finite cubical complex `X` has an open neighborhood
`U ⊆ X.carrier` containing `A.carrier` and a continuous retraction `r : C(U, A.carrier)` whose
composition with the inclusion `A.carrier → X.carrier` is homotopic inside `X.carrier` to the
inclusion `U → X.carrier`. -/
theorem exists_open_retract_cubicalSubcomplex {N L : ℕ}
    (X A : CubicalComplex N L) (hsub : A.cells ⊆ X.cells) :
    have hcar : A.carrier ⊆ X.carrier :=
      fun _ hx => let ⟨α, hα, hxα⟩ := mem_iUnion₂.1 hx; mem_iUnion₂.2 ⟨α, hsub hα, hxα⟩
    ∃ (U : Set X.carrier), IsOpen U ∧
      (∀ x : A.carrier, (⟨x.1, hcar x.2⟩ : X.carrier) ∈ U) ∧
      ∃ (r : C(U, A.carrier)) (H : C(unitInterval × U, X.carrier)),
        (∀ u : U, H (0, u) = u.1) ∧
        (∀ u : U, H (1, u) = ⟨(r u).1, hcar (r u).2⟩) := by
  intro hcar
  obtain ⟨U, hU, hAU, r, H, h0, h1⟩ :=
    exists_open_strong_retract_aux (X.cells \ A.cells).card X A hsub rfl
  exact ⟨U, hU, hAU, r, ⟨fun p => (H p).1, continuous_subtype_val.comp H.continuous⟩,
    fun u => congrArg Subtype.val (h0 u), h1⟩

end DistinctAreas
