module

public import NoncriticalExistence

/-!
# Every dimension at least two, and a neighbourhood of a bounded-domain closure

The n+2-dimensional construction covers every natural dimension d≥2.
For smooth positive weights near a bounded-domain closure, positivity is
extended to an actual open neighbourhood by continuity, without assuming
the given weight is positive or smooth outside that neighbourhood.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.Nonlinear

open MeasureTheory Set
open WeightedCalderon.WeakProblem WeightedCalderon.CompactTest
open scoped ContDiff Distributions InnerProductSpace

set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 1500000 in
theorem exists_smooth_noncritical_solution_in_dimension
    (d : ℕ) (hd : 2 ≤ d) (p : ℝ) (hp : 1 < p)
    (O : Set (Space d)) (hO : IsOpen O) (K : Set (Space d))
    (hK : IsCompact K) (hKO : K ⊆ O) (γ : Space d → ℝ)
    (hγ : ContDiffOn ℝ ∞ γ O) (hγpos : ∀ x ∈ O, 0 < γ x) :
    ∃ (W : TopologicalSpace.Opens (Space d)) (w : Space d → ℝ),
      K ⊆ (W : Set (Space d)) ∧ IsCompact (closure (W : Set (Space d))) ∧
      closure (W : Set (Space d)) ⊆ O ∧ ContDiffOn ℝ ∞ w (W : Set (Space d)) ∧
      (∀ x ∈ W, 0 < ‖gradient w x‖) ∧
      (∀ x ∈ W, (∑ i : Fin d, PDE.partialDeriv i
        (fun y => γ y * ‖gradient w y‖ ^ (p - 2) * gradient w y i) x) = 0) ∧
      ∀ φ : SmoothTest W,
        (∫ x : Space d, ⟪flux p (γ x) (gradient w x),
          gradient (φ : Space d → ℝ) x⟫_ℝ) = 0 := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, d = n + 2 := ⟨d - 2, by omega⟩
  subst d
  exact exists_smooth_noncritical_solution_near_compact p hp O hO K hK hKO γ hγ hγpos

set_option maxHeartbeats 1500000 in
theorem exists_smooth_noncritical_solution_near_bounded_closure
    (d : ℕ) (hd : 2 ≤ d) (p : ℝ) (hp : 1 < p)
    (Ω : TopologicalSpace.Opens (Space d)) (hΩb : Bornology.IsBounded (Ω : Set (Space d)))
    (γ : Space d → ℝ) (hγ : SmoothPositiveWeight Ω γ) :
    ∃ (W : TopologicalSpace.Opens (Space d)) (w : Space d → ℝ),
      closure (Ω : Set (Space d)) ⊆ (W : Set (Space d)) ∧
      IsCompact (closure (W : Set (Space d))) ∧ ContDiffOn ℝ ∞ w (W : Set (Space d)) ∧
      (∀ x ∈ W, 0 < ‖gradient w x‖) ∧
      (∀ x ∈ W, (∑ i : Fin d, PDE.partialDeriv i
        (fun y => γ y * ‖gradient w y‖ ^ (p - 2) * gradient w y i) x) = 0) ∧
      ∀ φ : SmoothTest W,
        (∫ x : Space d, ⟪flux p (γ x) (gradient w x),
          gradient (φ : Space d → ℝ) x⟫_ℝ) = 0 := by
  obtain ⟨⟨O, hΩO, hγO⟩, hγpos⟩ := hγ
  let A : Set (Space d) := (O : Set (Space d)) ∩ γ ⁻¹' Ioi (0 : ℝ)
  have hA : IsOpen A := hγO.continuousOn.isOpen_inter_preimage O.isOpen isOpen_Ioi
  have hKA : closure (Ω : Set (Space d)) ⊆ A := fun x hx => ⟨hΩO hx, hγpos x hx⟩
  obtain ⟨W, w, hKW, hWc, hWA, hw, hne, hstrong, hweak⟩ :=
    exists_smooth_noncritical_solution_in_dimension d hd p hp A hA
      (closure (Ω : Set (Space d))) hΩb.isCompact_closure hKA γ
      (hγO.mono inter_subset_left) (fun x hx => hx.2)
  exact ⟨W, w, hKW, hWc, hw, hne, hstrong, hweak⟩


end WeightedCalderon.Nonlinear
