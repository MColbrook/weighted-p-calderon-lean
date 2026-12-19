module
public import ActualSuperquadraticExteriorSource

/-! The exact DATA tensor lift is the actual pointwise square-root tensor
applied to the actual weak gradient of the physical Hilbert boundary lift.
The coefficient bound is derived from the source-selected true bounds.
Codex AI; the previously checked bounded tensor
multiplier and actual source bounds are reused with attribution. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open MeasureTheory Filter
open WeightedCalderon.WeakProblem WeightedCalderon.SuperquadraticSource
open SobolevSpace.GraphSpace
open scoped ENNReal Sobolev
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]

theorem actualSuperquadraticBoundaryLift_apply_ae
    (D : SmoothBoundedDomain (m+1)) (hp : 2<p)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγ : SmoothPositiveWeight D.carrier γ)
    (ha : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
    (F : BoundaryData D 2) :
    (actualSuperquadraticBoundaryLift D hp γ a hγ ha F :
      Space (m+1) → Space (m+1))
      =ᵐ[WeightedCalderon.WeakProblem.domainMeasure D.carrier]
        fun x => tensorSqrt p (γ x) (a x)
          (wkpGradientCLM (physicalHilbertLifting D F) x) := by
  let b := actualContinuousSourceBounds D p γ a hγ ha
  have hcoef : ∀ᵐ x ∂WeightedCalderon.WeakProblem.domainMeasure D.carrier,
      (1 : ℝ)^2*(γ x*‖a x‖^(p-2)*max 1 (p-1)) ≤
        b.upper*b.radius^(p-2)*max 1 (p-1) := by
    filter_upwards [b.weight_nonneg,b.weight_upper,b.field_upper_ae] with x hx hxC hxa
    exact superquadratic_coefficient_le p b.upper b.radius 1 (γ x) hp.le
      b.upper_nonneg b.radius_pos.le (a x) hx hxC (by norm_num) hxa
  have h := coeFn_cutoffTensorSqrtLpTwoLinear p
    (b.upper*b.radius^(p-2)*max 1 (p-1)) (by linarith : 1<p)
    (fun _ : Space (m+1) => (1 : ℝ)) γ a aestronglyMeasurable_const
    b.weight_measurable b.field_memLp.aestronglyMeasurable b.weight_nonneg hcoef
    (wkpGradientCLM (physicalHilbertLifting D F))
  change (superquadraticTensorSqrtLpTwo p b.upper b.radius hp.le b.upper_nonneg
    b.radius_pos.le γ a b.weight_measurable b.field_memLp.aestronglyMeasurable
    b.weight_nonneg b.weight_upper b.field_upper_ae
    (wkpGradientCLM (physicalHilbertLifting D F)) : Space (m+1) → Space (m+1))
      =ᵐ[WeightedCalderon.WeakProblem.domainMeasure D.carrier] _
  simpa only [superquadraticTensorSqrtLpTwo,cutoffTensorSqrtLpTwo,
    LinearMap.mkContinuous_apply,one_smul] using h

end WeightedCalderon.PhysicalExterior
