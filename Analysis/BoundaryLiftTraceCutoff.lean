module
public import SmoothBoundaryLiftEquation
public import FractionalTraceOperator

/-! A true compact cutoff equal to one on the support of a real ambient
boundary lift fixes the actual native graph and its genuine physical
fractional trace. Both identities follow from the literal AE product,
weak-coordinate uniqueness and the proved trace commutation, rather than
an assumed boundary multiplier/trace certificate.
New proof assembly: Codex AI; attributed actual
Sobolev multiplier and geometric fractional trace proofs reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open scoped ENNReal InnerProductSpace Sobolev ContDiff Distributions Gradient
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩

 theorem compactBoundaryLift_scalar_cutoff_eq_self
    (D : SmoothBoundedDomain (m+1)) (χ : Space (m+1) → ℝ)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (φ : 𝓓((⊤ : Opens (Space (m+1))),ℝ))
    (hχone : ∀ x ∈ tsupport φ.toFun,χ x=1) :
    compactScalarSobolevMultiplier D.carrier (2 : ENNReal) χ hχ hχc (compactBoundaryLift D φ)=
      compactBoundaryLift D φ := by
  apply WkpSpaceOn.ext_of_base_ae D.carrier.isOpen
  filter_upwards [compactScalarSobolevMultiplier_base_ae D.carrier (2 : ENNReal) χ hχ hχc
    (compactBoundaryLift D φ),compactBoundaryLift_base_ae D φ] with x hm hb
  change wkpBaseCoordinateCLM (compactScalarSobolevMultiplier D.carrier (2 : ENNReal) χ hχ hχc (compactBoundaryLift D φ)) x = wkpBaseCoordinateCLM (compactBoundaryLift D φ) x
  change wkpBaseCoordinateCLM (compactScalarSobolevMultiplier D.carrier (2 : ENNReal) χ hχ hχc (compactBoundaryLift D φ)) x = χ x*wkpBaseCoordinateCLM (compactBoundaryLift D φ) x at hm
  rw [hm,hb]
  by_cases hz : φ.toFun x=0
  · simp only [hz,mul_zero]
  · rw [hχone x (subset_tsupport φ.toFun hz),one_mul]

 theorem physicalBoundaryCutoff_fractional_lift_eq_self
    (D : SmoothBoundedDomain (m+1)) (χ : Space (m+1) → ℝ)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (φ : 𝓓((⊤ : Opens (Space (m+1))),ℝ))
    (hχone : ∀ x ∈ tsupport φ.toFun,χ x=1) :
    physicalBoundaryCutoff D χ hχ hχc (physicalFractionalTraceTwo D (compactBoundaryLift D φ))=
      physicalFractionalTraceTwo D (compactBoundaryLift D φ) := by
  apply physicalBoundaryValueTwo_injective D
  rw [physicalBoundaryCutoff_value D χ hχ hχc,physicalBoundaryValueTwo_fractionalTraceTwo,
    ← physicalTraceTwo_scalarMultiplier D χ hχ hχc (compactBoundaryLift D φ),compactBoundaryLift_scalar_cutoff_eq_self D χ hχ hχc φ hχone]

end WeightedCalderon.GreenSource
