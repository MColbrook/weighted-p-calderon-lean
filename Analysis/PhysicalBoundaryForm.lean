module

public import PhysicalHilbertLifting
public import RegularTensorMultiplier
public import HilbertBoundaryForm
public import SingularWeightedCompletion

/-!
# Actual bounded symmetric forms on the physical half-Sobolev boundary space

Both constructions use the genuine BoundaryData D 2, its actual bounded
Sobolev lift, the same actual compact real cutoff on both slots, the literal
square-root tensor, and the actual closed weighted-gradient subspace. They
are genuine bounded linear maps H^(1/2) -> StrongDual(H^(1/2)).

The explicit coefficient bounds are proved in RegularTensorMultiplier. The
superquadratic fixed-background bound is displayed as a hypothesis of this step. In the singular case the tensor is cut off on
a literal regular window; identifying that auxiliary cutoff with one on the
localized gradient and the physical conormal trace is a separate theorem.
-/

@[expose] public section

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

noncomputable section

namespace WeightedCalderon.WeakProblem

open MeasureTheory Filter
open scoped InnerProductSpace ENNReal

variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]

local instance : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩

set_option backward.isDefEq.respectTransparency false in
def superquadraticPhysicalLocalizedForm
    (D : SmoothBoundedDomain (m + 1)) (hp : 2 < p) (C N : ℝ) (hC : 0 ≤ C) (hN : 0 ≤ N)
    (γ : Space (m + 1) → ℝ) (a : Space (m + 1) → Space (m + 1))
    (hγm : AEStronglyMeasurable γ (domainMeasure D.carrier))
    (hγnonneg : ∀ᵐ x ∂domainMeasure D.carrier, 0 ≤ γ x)
    (hγhi : ∀ᵐ x ∂domainMeasure D.carrier, γ x ≤ C)
    (ha : MemLp a (ENNReal.ofReal p) (domainMeasure D.carrier))
    (haBound : ∀ᵐ x ∂domainMeasure D.carrier, ‖a x‖ ≤ N)
    (χ : Space (m + 1) → ℝ) (hχ : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχc : HasCompactSupport χ) :
    BoundaryData D 2 →L[ℝ] StrongDual ℝ (BoundaryData D 2) :=
  HilbertBoundary.projectedBoundaryForm
    (WeightedCompletion.weightedGradientClosure C hp hC γ a hγm hγnonneg hγhi ha)
    ((superquadraticTensorSqrtLpTwo p C N hp.le hC hN γ a hγm ha.aestronglyMeasurable hγnonneg hγhi haBound).comp
      (physicalCutoffGradientLifting D χ hχ hχc))

set_option backward.isDefEq.respectTransparency false in
theorem superquadraticPhysicalLocalizedForm_symmetric
    (D : SmoothBoundedDomain (m + 1)) (hp : 2 < p) (C N : ℝ) (hC : 0 ≤ C) (hN : 0 ≤ N)
    (γ : Space (m + 1) → ℝ) (a : Space (m + 1) → Space (m + 1))
    (hγm : AEStronglyMeasurable γ (domainMeasure D.carrier))
    (hγnonneg : ∀ᵐ x ∂domainMeasure D.carrier, 0 ≤ γ x)
    (hγhi : ∀ᵐ x ∂domainMeasure D.carrier, γ x ≤ C)
    (ha : MemLp a (ENNReal.ofReal p) (domainMeasure D.carrier))
    (haBound : ∀ᵐ x ∂domainMeasure D.carrier, ‖a x‖ ≤ N)
    (χ : Space (m + 1) → ℝ) (hχ : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχc : HasCompactSupport χ)
    (F H : BoundaryData D 2) :
    superquadraticPhysicalLocalizedForm D hp C N hC hN γ a hγm hγnonneg hγhi ha haBound χ hχ hχc F H =
      superquadraticPhysicalLocalizedForm D hp C N hC hN γ a hγm hγnonneg hγhi ha haBound χ hχ hχc H F := by
  first | unfold superquadraticPhysicalLocalizedForm HilbertBoundary.projectedBoundaryForm | unfold singularPhysicalLocalizedForm HilbertBoundary.projectedBoundaryForm
  exact HilbertBoundary.boundaryForm_symmetric _ F H

set_option backward.isDefEq.respectTransparency false in
def singularPhysicalLocalizedForm
    (D : SmoothBoundedDomain (m + 1)) (hp : 1 < p) (hp2 : p < 2)
    (C R δ : ℝ) (hC : 0 ≤ C) (hR : 0 ≤ R) (hδ : 0 < δ)
    (κ γ : Space (m + 1) → ℝ) (a : Space (m + 1) → Space (m + 1))
    (hκm : AEStronglyMeasurable κ (domainMeasure D.carrier))
    (hγm : AEStronglyMeasurable γ (domainMeasure D.carrier))
    (ham : AEStronglyMeasurable a (domainMeasure D.carrier))
    (hγnonneg : ∀ᵐ x ∂domainMeasure D.carrier, 0 ≤ γ x)
    (hγhi : ∀ᵐ x ∂domainMeasure D.carrier, γ x ≤ C)
    (hκ : ∀ᵐ x ∂domainMeasure D.carrier, |κ x| ≤ R)
    (hwindow : ∀ᵐ x ∂domainMeasure D.carrier, κ x = 0 ∨ δ ≤ ‖a x‖)
    (χ : Space (m + 1) → ℝ) (hχ : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχc : HasCompactSupport χ) :
    BoundaryData D 2 →L[ℝ] StrongDual ℝ (BoundaryData D 2) :=
  HilbertBoundary.projectedBoundaryForm
    (SingularCompletion.weightedGradientClosure hp γ a hγm ham hγnonneg)
    ((singularRegularTensorSqrtLpTwo p C R δ hp hp2 hC hR hδ κ γ a hκm hγm ham hγnonneg hγhi hκ hwindow).comp
      (physicalCutoffGradientLifting D χ hχ hχc))

set_option backward.isDefEq.respectTransparency false in
theorem singularPhysicalLocalizedForm_symmetric
    (D : SmoothBoundedDomain (m + 1)) (hp : 1 < p) (hp2 : p < 2)
    (C R δ : ℝ) (hC : 0 ≤ C) (hR : 0 ≤ R) (hδ : 0 < δ)
    (κ γ : Space (m + 1) → ℝ) (a : Space (m + 1) → Space (m + 1))
    (hκm : AEStronglyMeasurable κ (domainMeasure D.carrier))
    (hγm : AEStronglyMeasurable γ (domainMeasure D.carrier))
    (ham : AEStronglyMeasurable a (domainMeasure D.carrier))
    (hγnonneg : ∀ᵐ x ∂domainMeasure D.carrier, 0 ≤ γ x)
    (hγhi : ∀ᵐ x ∂domainMeasure D.carrier, γ x ≤ C)
    (hκ : ∀ᵐ x ∂domainMeasure D.carrier, |κ x| ≤ R)
    (hwindow : ∀ᵐ x ∂domainMeasure D.carrier, κ x = 0 ∨ δ ≤ ‖a x‖)
    (χ : Space (m + 1) → ℝ) (hχ : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχc : HasCompactSupport χ)
    (F H : BoundaryData D 2) :
    singularPhysicalLocalizedForm D hp hp2 C R δ hC hR hδ κ γ a hκm hγm ham hγnonneg hγhi hκ hwindow χ hχ hχc F H =
      singularPhysicalLocalizedForm D hp hp2 C R δ hC hR hδ κ γ a hκm hγm ham hγnonneg hγhi hκ hwindow χ hχ hχc H F := by
  first | unfold superquadraticPhysicalLocalizedForm HilbertBoundary.projectedBoundaryForm | unfold singularPhysicalLocalizedForm HilbertBoundary.projectedBoundaryForm
  exact HilbertBoundary.boundaryForm_symmetric _ F H

end WeightedCalderon.WeakProblem

end
