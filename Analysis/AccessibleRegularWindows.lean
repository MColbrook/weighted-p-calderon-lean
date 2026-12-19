module

public import RegularAccessibility
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Topology.Compactness.LocallyCompact

/-! Every actual compact subset of an exterior-accessible regular
component has a genuine relatively compact open observation window and
one positive noncritical band inside Omega. Compactness proves the band
and the window; neither is an assumed accessibility certificate. Exterior
values of the background remain unrestricted. New topology bridge:
Codex AI; Mathlib finite covers and local compactness. -/

@[expose] public section

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace WeightedCalderon.Accessibility

open Set Metric
open WeightedCalderon.WeakProblem
open scoped Topology

variable {n : ℕ}

 theorem exists_uniform_regular_band_neighborhood
    (Ω : Set (Space n)) (a : Space n → Space n)
    (K : Set (Space n)) (hK : IsCompact K) (hKR : K ⊆ regularNeighborhood Ω a) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ O : Set (Space n), IsOpen O ∧ K ⊆ O ∧
      ∀ y ∈ Ω ∩ O, δ ≤ ‖a y‖ := by
  classical
  by_cases hne : K.Nonempty
  · have hex (x : K) := hKR x.property
    choose r hr d hd hband using hex
    obtain ⟨s, hs⟩ := hK.elim_finite_subcover
      (fun x : K => ball x.val (r x)) (fun _ => isOpen_ball)
      (by intro x hx; exact mem_iUnion.mpr ⟨⟨x,hx⟩, mem_ball_self (hr ⟨x,hx⟩)⟩)
    have hsne : s.Nonempty := by
      obtain ⟨x,hx⟩ := hne
      obtain ⟨i,hi,_⟩ := mem_iUnion₂.mp (hs hx)
      exact ⟨i,hi⟩
    refine ⟨s.inf' hsne d, ?_, ⋃ i ∈ s, ball i.val (r i),
      isOpen_biUnion (fun i _ => isOpen_ball), hs, ?_⟩
    · exact (Finset.lt_inf'_iff hsne).mpr (fun i _ => hd i)
    · intro y hy
      obtain ⟨i,hi,hyb⟩ := mem_iUnion₂.mp hy.2
      exact (Finset.inf'_le d hi).trans (hband i y ⟨hy.1,hyb⟩)
  · refine ⟨1, zero_lt_one, ∅, isOpen_empty, ?_, ?_⟩
    · simpa only [Set.not_nonempty_iff_eq_empty.mp hne] using (empty_subset ∅)
    · intro y hy
      exact hy.2.elim

 theorem exists_compact_regular_window
    (Ω : Set (Space n)) (a : Space n → Space n) (x₀ : Space n)
    (K : Set (Space n)) (hK : IsCompact K) (hKU : K ⊆ accessibleFrom Ω a x₀) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ V : Set (Space n), IsOpen V ∧ K ⊆ V ∧
      IsCompact (closure V) ∧ closure V ⊆ accessibleFrom Ω a x₀ ∧
      ∀ y ∈ Ω ∩ V, δ ≤ ‖a y‖ := by
  obtain ⟨δ,hδ,O,hO,hKO,hband⟩ := exists_uniform_regular_band_neighborhood Ω a K hK
    (hKU.trans (accessibleFrom_subset Ω a x₀))
  obtain ⟨L,hL,hKL,hLU⟩ := exists_compact_between hK
    ((accessibleFrom_isOpen Ω a x₀).inter hO) (fun x hx => ⟨hKU hx,hKO hx⟩)
  have hcl : closure (interior L) ⊆ L := closure_minimal interior_subset hL.isClosed
  refine ⟨δ,hδ,interior L,isOpen_interior,hKL,
    hL.of_isClosed_subset isClosed_closure hcl, fun x hx => (hLU (hcl hx)).1, ?_⟩
  intro y hy
  exact hband y ⟨hy.1,(hLU (interior_subset hy.2)).2⟩

end WeightedCalderon.Accessibility

end
