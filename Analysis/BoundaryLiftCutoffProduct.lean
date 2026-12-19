module
public import BoundaryLiftTraceCutoff

/-! The genuine physical fractional trace commutes with the SAME real
compact boundary-test product. The actual native H1 graph product is
proved by the true AE multiplier formula and weak uniqueness; the
physical boundary cutoff then follows from established trace commutation.
No trace/product certificate is introduced. New Codex AI
Codex AI assembly with attributed actual trace/multiplier reuse. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open scoped ENNReal InnerProductSpace Sobolev ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩

 theorem compactBoundaryLift_scalar_cutoff_product
    (D : SmoothBoundedDomain (m+1)) (χ φ : 𝓓((⊤ : Opens (Space (m+1))),ℝ)) :
    compactScalarSobolevMultiplier D.carrier (2 : ENNReal) χ.toFun χ.contDiff χ.hasCompactSupport
      (compactBoundaryLift D φ)=compactBoundaryLift D (TestFunction.mul χ φ) := by
  apply WkpSpaceOn.ext_of_base_ae D.carrier.isOpen
  filter_upwards [compactScalarSobolevMultiplier_base_ae D.carrier (2 : ENNReal) χ.toFun χ.contDiff
      χ.hasCompactSupport (compactBoundaryLift D φ),compactBoundaryLift_base_ae D φ,
      compactBoundaryLift_base_ae D (TestFunction.mul χ φ)] with x hm hb hp
  change wkpBaseCoordinateCLM (compactScalarSobolevMultiplier D.carrier (2 : ENNReal) χ.toFun χ.contDiff
    χ.hasCompactSupport (compactBoundaryLift D φ)) x=wkpBaseCoordinateCLM (compactBoundaryLift D (TestFunction.mul χ φ)) x
  change wkpBaseCoordinateCLM (compactScalarSobolevMultiplier D.carrier (2 : ENNReal) χ.toFun χ.contDiff
    χ.hasCompactSupport (compactBoundaryLift D φ)) x=χ.toFun x*wkpBaseCoordinateCLM (compactBoundaryLift D φ) x at hm
  rw [hm,hb,hp]
  rfl

 theorem physicalBoundaryCutoff_fractional_lift_product
    (D : SmoothBoundedDomain (m+1)) (χ φ : 𝓓((⊤ : Opens (Space (m+1))),ℝ)) :
    physicalBoundaryCutoff D χ.toFun χ.contDiff χ.hasCompactSupport
      (physicalFractionalTraceTwo D (compactBoundaryLift D φ))=
      physicalFractionalTraceTwo D (compactBoundaryLift D (TestFunction.mul χ φ)) := by
  apply physicalBoundaryValueTwo_injective D
  rw [physicalBoundaryCutoff_value D χ.toFun χ.contDiff χ.hasCompactSupport,
    physicalBoundaryValueTwo_fractionalTraceTwo,physicalBoundaryValueTwo_fractionalTraceTwo,
    ← physicalTraceTwo_scalarMultiplier D χ.toFun χ.contDiff χ.hasCompactSupport (compactBoundaryLift D φ),
    compactBoundaryLift_scalar_cutoff_product]

end WeightedCalderon.GreenSource
