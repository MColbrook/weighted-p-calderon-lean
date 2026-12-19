module
public import FullPaperWeightedPairHilbertEquivalence
/-! Equality of the actual projected forms from the SAME given full rough
boundary cost. No nonlinear state or native DATA equality is a hypothesis. -/
@[expose] public noncomputable section
namespace PalomarPaper
open Set MeasureTheory WeightedCalderon
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ}
local instance : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩

theorem weightedLiftCost_native_representative
    (D : SmoothBoundedDomain (m+1)) (γ : Space (m+1)→ℝ)
    (a : Space (m+1)→Space (m+1))
    (M : ClosedSubmodule ℝ (Lp (Space (m+1)) 2 (domainMeasure D.carrier)))
    (hM : M.toSubmodule=weightedGradientSpace D.carrier p γ a)
    (K : WeakProblem.BoundaryData (toSourceDomain D) (2 : ℝ)→L[ℝ]
      Lp (Space (m+1)) 2 (domainMeasure D.carrier))
    (q : WeakProblem.BoundaryData (toSourceDomain D) (2 : ℝ)) :
    weightedLiftCost D p γ a (boundaryLiftOfNative D K
      (nativeBoundaryH12Representative D q))=
      HilbertBoundary.projectedBoundaryForm M K q q := by
  have h := weightedLiftCost_eq_native_projected D p γ a M hM K
    (nativeBoundaryH12Representative D q)
  simpa only [boundaryH12FormOfNative,
    (nativeBoundaryH12Representative_mem_and_datum D q).2] using h

theorem projected_boundary_diagonals_eq_of_same_pure_lift_cost
    (D : SmoothBoundedDomain (m+1)) (γ₁ γ₂ : Space (m+1)→ℝ)
    (a₁ a₂ : Space (m+1)→Space (m+1))
    (B : (frontier (D.carrier : Set (Space (m+1)))→ℝ)→
      (frontier (D.carrier : Set (Space (m+1)))→ℝ)→ℝ)
    (M₁ M₂ : ClosedSubmodule ℝ (Lp (Space (m+1)) 2 (domainMeasure D.carrier)))
    (hM₁ : M₁.toSubmodule=weightedGradientSpace D.carrier p γ₁ a₁)
    (hM₂ : M₂.toSubmodule=weightedGradientSpace D.carrier p γ₂ a₂)
    (K₁ K₂ : WeakProblem.BoundaryData (toSourceDomain D) (2 : ℝ)→L[ℝ]
      Lp (Space (m+1)) 2 (domainMeasure D.carrier))
    (hK₁ : IsWeightedBoundaryLift D p γ₁ a₁ B (boundaryLiftOfNative D K₁))
    (hK₂ : IsWeightedBoundaryLift D p γ₂ a₂ B (boundaryLiftOfNative D K₂)) :
    ∀ q : WeakProblem.BoundaryData (toSourceDomain D) (2 : ℝ),
      HilbertBoundary.projectedBoundaryForm M₁ K₁ q q=
        HilbertBoundary.projectedBoundaryForm M₂ K₂ q q := by
  intro q
  have hmem := (nativeBoundaryH12Representative_mem_and_datum D q).1
  have h₁ := hK₁.2.2.2.2.2 (nativeBoundaryH12Representative D q) hmem
  have h₂ := hK₂.2.2.2.2.2 (nativeBoundaryH12Representative D q) hmem
  exact (weightedLiftCost_native_representative D γ₁ a₁ M₁ hM₁ K₁ q).symm.trans
    (h₁.trans (h₂.symm.trans (weightedLiftCost_native_representative D γ₂ a₂ M₂ hM₂ K₂ q)))
end PalomarPaper
