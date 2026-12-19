module

public import PhysicalBoundaryForm
public import PhysicalCutoffTrace
public import CutoffGradientSupport
public import SingularWeightedMinimum

/-!
# Physical localized singular boundary form and its actual conormal pairing

The regular tensor cutoff is the literal indicator of the regular window.
For a real compact smooth cutoff supported in that window it disappears
from the actual localized weak gradient. The resulting bounded symmetric
operator uses the physical half-Sobolev boundary lift in both slots and has
an actual integral conormal formula. Its zero-trace orthogonality is proved
for the actual finite-energy Sobolev variations defining the weighted space.
The separate nonlinear background regularity theorem is not asserted here.
-/

@[expose] public section

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace WeightedCalderon.WeakProblem

open MeasureTheory Filter Set
open scoped InnerProductSpace ENNReal Sobolev
open SobolevSpace.GraphSpace

variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]

local instance : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩

variable (D : SmoothBoundedDomain (m + 1)) (hp : 1 < p) (hp2 : p < 2)
  (C δ : ℝ) (hC : 0 ≤ C) (hδ : 0 < δ)
  (γ : Space (m + 1) → ℝ) (a : Space (m + 1) → Space (m + 1))
  (hγm : AEStronglyMeasurable γ (domainMeasure D.carrier))
  (ham : AEStronglyMeasurable a (domainMeasure D.carrier))
  (hγnonneg : ∀ᵐ x ∂domainMeasure D.carrier, 0 ≤ γ x)
  (hγhi : ∀ᵐ x ∂domainMeasure D.carrier, γ x ≤ C)
  (χ : Space (m + 1) → ℝ)
  (hχ : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχc : HasCompactSupport χ)

/-- The actual weighted localized gradient lift, with no unspecified cutoff. -/
def regularPhysicalTensorLift :
    BoundaryData D 2 →L[ℝ] Lp (Space (m + 1)) 2 (domainMeasure D.carrier) :=
  (singularRegularTensorSqrtLpTwo p C 1 δ hp hp2 hC (by norm_num) hδ
    (regularIndicator δ a) γ a (regularIndicator_aestronglyMeasurable D.carrier δ a ham)
    hγm ham hγnonneg hγhi
    (Eventually.of_forall (regularIndicator_abs_le_one δ a))
    (Eventually.of_forall (regularIndicator_window δ a))).comp
      (physicalCutoffGradientLifting D χ hχ hχc)

/-- Genuine bounded H^(1/2) to H^(-1/2) map on the physical boundary graph. -/
def regularPhysicalBoundaryForm : BoundaryData D 2 →L[ℝ] StrongDual ℝ (BoundaryData D 2) :=
  HilbertBoundary.projectedBoundaryForm
    (SingularCompletion.weightedGradientClosure hp γ a hγm ham hγnonneg)
    (regularPhysicalTensorLift D hp hp2 C δ hC hδ γ a hγm ham hγnonneg hγhi χ hχ hχc)

def regularPhysicalMinimizer :
    BoundaryData D 2 →L[ℝ] Lp (Space (m + 1)) 2 (domainMeasure D.carrier) :=
  (HilbertAffine.residualProjection
    (SingularCompletion.weightedGradientClosure hp γ a hγm ham hγnonneg)).comp
      (regularPhysicalTensorLift D hp hp2 C δ hC hδ γ a hγm ham hγnonneg hγhi χ hχ hχc)

theorem regularPhysicalBoundaryForm_symmetric (F H : BoundaryData D 2) :
    regularPhysicalBoundaryForm D hp hp2 C δ hC hδ γ a hγm ham hγnonneg hγhi χ hχ hχc F H =
      regularPhysicalBoundaryForm D hp hp2 C δ hC hδ γ a hγm ham hγnonneg hγhi χ hχ hχc H F :=
  HilbertBoundary.boundaryForm_symmetric _ F H

theorem coeFn_regularPhysicalTensorLift
    (hwindow : ∀ x ∈ tsupport χ, δ ≤ ‖a x‖) (F : BoundaryData D 2) :
    (regularPhysicalTensorLift D hp hp2 C δ hC hδ γ a hγm ham hγnonneg hγhi χ hχ hχc F :
      Space (m + 1) → Space (m + 1)) =ᵐ[domainMeasure D.carrier]
      (fun x => tensorSqrt p (γ x) (a x)
        (wkpGradientCLM (physicalCutoffHilbertLifting D χ hχ hχc F) x)) := by
  have hT : (regularPhysicalTensorLift D hp hp2 C δ hC hδ γ a hγm ham hγnonneg hγhi χ hχ hχc F :
      Space (m + 1) → Space (m + 1)) =ᵐ[domainMeasure D.carrier]
      (fun x => regularIndicator δ a x • tensorSqrt p (γ x) (a x)
        (physicalCutoffGradientLifting D χ hχ hχc F x)) := by
    unfold regularPhysicalTensorLift singularRegularTensorSqrtLpTwo cutoffTensorSqrtLpTwo
    exact coeFn_cutoffTensorSqrtLpTwoLinear p ((1 : ℝ) ^ 2 * (C * δ ^ (p - 2) * max 1 (p - 1))) hp
      (regularIndicator δ a) γ a (regularIndicator_aestronglyMeasurable D.carrier δ a ham)
      hγm ham hγnonneg (by
        filter_upwards [hγnonneg, hγhi] with x hγx hγCx
        exact singular_regular_window_coefficient_le p C 1 δ (regularIndicator δ a x) (γ x)
          hp2 hC (by norm_num) hδ (a x) hγx hγCx (regularIndicator_abs_le_one δ a x)
          (regularIndicator_window δ a x)) (physicalCutoffGradientLifting D χ hχ hχc F)
  have heq : physicalCutoffHilbertLifting D χ hχ hχc F =
      compactScalarSobolevMultiplier D.carrier (2 : ENNReal) χ hχ hχc (physicalHilbertLifting D F) :=
    compactCoefficientMultiplier_eq_scalar D χ hχ hχc (physicalHilbertLifting D F)
  have hcut := cutoffTensor_eq_tensor_localized_gradient D.carrier (2 : ENNReal) p
    (regularIndicator δ a) γ a χ hχ hχc
    (regularIndicator_eq_one_on_support δ a χ hwindow) (physicalHilbertLifting D F)
  change _ =ᵐ[domainMeasure D.carrier] (fun x => tensorSqrt p (γ x) (a x)
    (physicalCutoffGradientLifting D χ hχ hχc F x))
  apply hT.trans
  simpa only [physicalCutoffGradientLifting, ContinuousLinearMap.comp_apply, heq] using hcut

theorem regularPhysicalBoundaryForm_conormal
    (hwindow : ∀ x ∈ tsupport χ, δ ≤ ‖a x‖) (F H : BoundaryData D 2) :
    regularPhysicalBoundaryForm D hp hp2 C δ hC hδ γ a hγm ham hγnonneg hγhi χ hχ hχc F H =
      ∫ x, ⟪regularPhysicalMinimizer D hp hp2 C δ hC hδ γ a hγm ham hγnonneg hγhi χ hχ hχc F x,
        tensorSqrt p (γ x) (a x) (wkpGradientCLM (physicalCutoffHilbertLifting D χ hχ hχc H) x)⟫_ℝ
          ∂domainMeasure D.carrier := by
  unfold regularPhysicalBoundaryForm
  rw [HilbertBoundary.projectedBoundaryForm_conormal, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [coeFn_regularPhysicalTensorLift D hp hp2 C δ hC hδ γ a hγm ham hγnonneg hγhi χ hχ hχc hwindow H]
    with x hx
  exact congrArg (fun z => ⟪regularPhysicalMinimizer D hp hp2 C δ hC hδ γ a hγm ham hγnonneg hγhi χ hχ hχc F x, z⟫_ℝ) hx

theorem regularPhysicalMinimizer_orthogonal
    (F : BoundaryData D 2)
    (V : SingularCompletion.zeroFormSubmodule hp γ a hγm ham hγnonneg) :
    ⟪regularPhysicalMinimizer D hp hp2 C δ hC hδ γ a hγm ham hγnonneg hγhi χ hχ hχc F,
      SingularCompletion.zeroWeightedGradient hp γ a hγm ham hγnonneg V⟫_ℝ = 0 := by
  change ⟪HilbertAffine.residualProjection _ _, _⟫_ℝ = 0
  rw [HilbertAffine.residualProjection_formula]
  exact Submodule.starProjection_inner_eq_zero _ _
    (SingularCompletion.weightedGradient_mem_closure hp γ a hγm ham hγnonneg V)

theorem regularPhysicalBoundaryForm_independent_extension
    (F H : BoundaryData D 2)
    (b : Lp (Space (m + 1)) 2 (domainMeasure D.carrier))
    (hb : b - regularPhysicalTensorLift D hp hp2 C δ hC hδ γ a hγm ham hγnonneg hγhi χ hχ hχc H ∈
      SingularCompletion.weightedGradientClosure hp γ a hγm ham hγnonneg) :
    regularPhysicalBoundaryForm D hp hp2 C δ hC hδ γ a hγm ham hγnonneg hγhi χ hχ hχc F H =
      ⟪regularPhysicalMinimizer D hp hp2 C δ hC hδ γ a hγm ham hγnonneg hγhi χ hχ hχc F, b⟫_ℝ := by
  have horth : ⟪regularPhysicalMinimizer D hp hp2 C δ hC hδ γ a hγm ham hγnonneg hγhi χ hχ hχc F,
      b - regularPhysicalTensorLift D hp hp2 C δ hC hδ γ a hγm ham hγnonneg hγhi χ hχ hχc H⟫_ℝ = 0 := by
    change ⟪HilbertAffine.residualProjection _ _, _⟫_ℝ = 0
    rw [HilbertAffine.residualProjection_formula]
    exact Submodule.starProjection_inner_eq_zero _ _ hb
  rw [inner_sub_right] at horth
  unfold regularPhysicalBoundaryForm
  rw [HilbertBoundary.projectedBoundaryForm_conormal]
  exact (sub_eq_zero.mp horth).symm

end WeightedCalderon.WeakProblem

end
