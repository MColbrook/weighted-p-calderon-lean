module
public import OriginalCompactSmoothPhysicalTrace
public import PhysicalTraceCompatibility
public import BoundaryLiftCutoffProduct
/-! The singular physical localized direction of the actual compact trace is
exactly the original smooth boundary datum of the literal product. No second
baseline or trace-equality certificate is supplied. Codex AI;
attributed genuine native trace, cross-exponent compatibility and compact
product/graph identities are reused from the imported checked sources. -/
@[expose] public noncomputable section
namespace WeightedCalderon.WeakProblem
open Set Filter MeasureTheory
open SobolevSpace SobolevSpace.GraphSpace SobolevSpace.Trace.C1
open SobolevSpace.Boundary.Geometry.SurfaceMeasure
open WeightedCalderon.GreenSource
open scoped ContDiff ENNReal Sobolev Distributions
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
local instance : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩

theorem physicalBoundaryDirectionLp_originalSmoothBoundaryDatum_compact
    (D : SmoothBoundedDomain (m+1)) (hp : 1 < p) (hp2 : p < 2)
    (eta : Space (m+1) → ℝ) (heta : ContDiff ℝ ∞ eta)
    (hetac : HasCompactSupport eta)
    (phi : 𝓓((⊤ : TopologicalSpace.Opens (Space (m+1))),ℝ)) :
    physicalBoundaryDirectionLp D hp hp2 eta heta hetac
      (physicalFractionalTraceTwo D (compactBoundaryLift D phi)) =
      originalSmoothBoundaryDatum D hp (fun x => eta x*phi x)
        (heta.mul phi.contDiff) := by
  letI := D.geometricAtlas
  let chi : 𝓓((⊤ : TopologicalSpace.Opens (Space (m+1))),ℝ) :=
    ⟨eta,heta,hetac,subset_univ _⟩
  let psi := TestFunction.mul chi phi
  change physicalBoundaryDirectionLp D hp hp2 eta heta hetac
      (physicalFractionalTraceTwo D (compactBoundaryLift D phi)) =
    originalSmoothBoundaryDatum D hp psi.toFun psi.contDiff
  have hprod : physicalBoundaryCutoff D eta heta hetac
      (physicalFractionalTraceTwo D (compactBoundaryLift D phi)) =
      physicalFractionalTraceTwo D (compactBoundaryLift D psi) :=
    physicalBoundaryCutoff_fractional_lift_product D chi phi
  have hleft := physicalBoundaryDirectionLp_value_ae D hp hp2 eta heta hetac
    (physicalFractionalTraceTwo D (compactBoundaryLift D phi))
  rw [hprod] at hleft
  have hright : boundaryValue D
      (originalSmoothBoundaryDatum D hp psi.toFun psi.contDiff) =
      globalTestFunctionBoundaryLpLinear
        (Ω := (D.carrier : Set (Space (m+1)))) (ENNReal.ofReal p)
        ⟨psi,subset_univ _⟩ := by
    rw [originalSmoothBoundaryDatum_compact_eq_fractional_globalTest]
    change BoundaryFractional.physicalValue p _ = _
    rw [BoundaryFractional.physicalValue_fractionalTraceOperator,traceLp_classical]
  have hrightAE :
      (boundaryValue D (originalSmoothBoundaryDatum D hp psi.toFun psi.contDiff) :
        Space (m+1) → ℝ)
        =ᵐ[surfaceMeasure (D.carrier : Set (Space (m+1)))] psi.toFun :=
    (EventuallyEq.of_eq (congrArg
      (fun f : Lp ℝ (ENNReal.ofReal p)
        (surfaceMeasure (D.carrier : Set (Space (m+1)))) =>
          (f : Space (m+1) → ℝ)) hright)).trans
      (globalTestFunctionBoundaryLpLinear_apply_ae
        (Ω := (D.carrier : Set (Space (m+1)))) (ENNReal.ofReal p)
        ⟨psi,subset_univ _⟩)
  apply boundaryValue_injective D
  apply Lp.ext
  exact (hleft.trans (compactBoundaryFractionalTrace_value_ae D psi)).trans hrightAE.symm

end WeightedCalderon.WeakProblem
end
