module

public import RegularCollarFromContinuity

/-! Source boundary cutoffs from their literal boundary support. A local
ambient smooth representative and nonvanishing of the continuous closed-
domain gradient on that compact boundary support suffice. The open collar,
positive quantitative bound, compact smooth extension, and exact physical
surface multiplier are all constructed. The separate nonlinear theorem
providing closed-domain gradient continuity is not assumed implicitly.
-/

@[expose] public section

set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace WeightedCalderon.WeakProblem

open MeasureTheory Set Filter
open scoped ENNReal Sobolev
open SobolevSpace.Boundary.Geometry.SurfaceMeasure

variable {m : ℕ}
local instance : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩

theorem exists_regular_boundary_extension_of_continuous_gradient
    (D : SmoothBoundedDomain (m + 1)) (a : Space (m + 1) → Space (m + 1))
    (ha : ContinuousOn a (closure (D.carrier : Set (Space (m + 1)))))
    (U : Set (Space (m + 1))) (hU : IsOpen U)
    (hboundaryU : frontier (D.carrier : Set (Space (m + 1))) ⊆ U)
    (η : Space (m + 1) → ℝ)
    (hη : ContDiffOn ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) η U)
    (hnz : ∀ x ∈ physicalBoundarySupport D η, a x ≠ 0) :
    ∃ (δ : ℝ) (O : Set (Space (m + 1))),
      0 < δ ∧ IsOpen O ∧ physicalBoundarySupport D η ⊆ O ∧
      (∀ x ∈ (D.carrier : Set (Space (m + 1))) ∩ O, δ ≤ ‖a x‖) ∧
      ∃ (χ : Space (m + 1) → ℝ)
        (hχ : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχc : HasCompactSupport χ),
        tsupport χ ⊆ O ∧ EqOn χ η (frontier (D.carrier : Set (Space (m + 1)))) ∧
        (∀ᵐ x ∂domainMeasure D.carrier, x ∈ tsupport χ → δ ≤ ‖a x‖) ∧
        ∀ F : BoundaryData D 2,
          (physicalBoundaryValueTwo D (physicalBoundaryCutoff D χ hχ hχc F) : Space (m + 1) → ℝ)
            =ᵐ[surfaceMeasure (D.carrier : Set (Space (m + 1)))]
              (fun x => η x * physicalBoundaryValueTwo D F x) := by
  have hKΩ : physicalBoundarySupport D η ⊆ closure (D.carrier : Set (Space (m + 1))) :=
    closure_minimal (fun _ hx => frontier_subset_closure hx.1) isClosed_closure
  obtain ⟨δ, O, hδ, hO, hKO, hregular⟩ :=
    exists_regular_collar_of_continuousOn_closure D a ha (physicalBoundarySupport D η)
      (physicalBoundarySupport_compact D η) hKΩ hnz
  obtain ⟨χ, hχ, hχc, hχO, heq, hwindow, hvalue⟩ :=
    exists_regular_collar_extension_of_local_boundary_restriction D O U hO hU hboundaryU η hη hKO a δ hregular
  exact ⟨δ, O, hδ, hO, hKO, hregular, χ, hχ, hχc, hχO, heq, hwindow, hvalue⟩

end WeightedCalderon.WeakProblem

end
