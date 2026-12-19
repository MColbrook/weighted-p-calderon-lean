module
public import Mathlib
/-! Finite Lipschitz upper/lower envelopes, with exact strict epigraph laws.
Codex AI, using Mathlib finite induction and the genuine
max/min Lipschitz estimates. No geometry or regularity certificate is assumed. -/
@[expose] public noncomputable section
namespace WeightedCalderon.ObservationGeometry
open Set
set_option autoImplicit false
set_option maxHeartbeats 600000

theorem exists_finite_lipschitz_max
    {X I : Type*} [PseudoMetricSpace X] (s : Finset I) (hs : s.Nonempty)
    (f : I → X → ℝ) (hf : ∀ i ∈ s, ∃ K : NNReal, LipschitzWith K (f i)) :
    ∃ (K : NNReal) (g : X → ℝ), LipschitzWith K g ∧
      ∀ x t, (∀ i ∈ s, f i x < t) ↔ g x < t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert i s hi ih =>
    obtain ⟨Ki, hfi⟩ := hf i (Finset.mem_insert_self _ _)
    by_cases hs0 : s.Nonempty
    · obtain ⟨K, g, hg, hread⟩ := ih hs0 (fun j hj =>
        hf j (Finset.mem_insert_of_mem hj))
      refine ⟨max Ki K, fun x => max (f i x) (g x), hfi.max hg, ?_⟩
      intro x t
      simp only [Finset.mem_insert, forall_eq_or_imp, max_lt_iff]
      rw [hread]
    · have hse : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs0
      subst s
      refine ⟨Ki, f i, hfi, ?_⟩
      intro x t
      simp

theorem exists_finite_lipschitz_min
    {X I : Type*} [PseudoMetricSpace X] (s : Finset I) (hs : s.Nonempty)
    (f : I → X → ℝ) (hf : ∀ i ∈ s, ∃ K : NNReal, LipschitzWith K (f i)) :
    ∃ (K : NNReal) (g : X → ℝ), LipschitzWith K g ∧
      ∀ x t, (∃ i ∈ s, f i x < t) ↔ g x < t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert i s hi ih =>
    obtain ⟨Ki, hfi⟩ := hf i (Finset.mem_insert_self _ _)
    by_cases hs0 : s.Nonempty
    · obtain ⟨K, g, hg, hread⟩ := ih hs0 (fun j hj =>
        hf j (Finset.mem_insert_of_mem hj))
      refine ⟨max Ki K, fun x => min (f i x) (g x), hfi.min hg, ?_⟩
      intro x t
      simp only [Finset.mem_insert, exists_eq_or_imp, min_lt_iff]
      rw [hread]
    · have hse : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs0
      subst s
      refine ⟨Ki, f i, hfi, ?_⟩
      intro x t
      simp

/-- A finite union of finite strict epigraph intersections is the strict
epigraph of ONE genuinely globally Lipschitz height. -/
theorem exists_finite_lipschitz_union_height
    {X I J : Type*} [PseudoMetricSpace X]
    (s : Finset I) (hs : s.Nonempty) (t : I → Finset J)
    (ht : ∀ i ∈ s, (t i).Nonempty) (f : I → J → X → ℝ)
    (hf : ∀ i ∈ s, ∀ j ∈ t i, ∃ K : NNReal, LipschitzWith K (f i j)) :
    ∃ (K : NNReal) (g : X → ℝ), LipschitzWith K g ∧
      ∀ x z, (∃ i ∈ s, ∀ j ∈ t i, f i j x < z) ↔ g x < z := by
  classical
  have hex (i : {i // i ∈ s}) :=
    exists_finite_lipschitz_max (t i.val) (ht i.val i.property)
      (f i.val) (hf i.val i.property)
  choose Ki gi hgi hread using hex
  have huniv : (Finset.univ : Finset {i // i ∈ s}).Nonempty := by
    obtain ⟨i, hi⟩ := hs
    exact ⟨⟨i, hi⟩, Finset.mem_univ _⟩
  obtain ⟨K, g, hg, hmin⟩ := exists_finite_lipschitz_min
    Finset.univ huniv gi (fun i _ => ⟨Ki i, hgi i⟩)
  refine ⟨K, g, hg, ?_⟩
  intro x z
  rw [← hmin]
  constructor
  · rintro ⟨i, hi, h⟩
    exact ⟨⟨i, hi⟩, Finset.mem_univ _, (hread ⟨i, hi⟩ x z).mp h⟩
  · rintro ⟨i, _, h⟩
    exact ⟨i.val, i.property, (hread i x z).mpr h⟩
end WeightedCalderon.ObservationGeometry
