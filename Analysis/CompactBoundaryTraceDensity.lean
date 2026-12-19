module
public import BoundaryLiftCutoffProduct
public import HigherBoundaryDensity

/-! Genuine density and actual surface values of the SAME compact smooth
boundary lifts in the physical fractional H1/2 graph. Native smooth H1
density and the actual surjective fractional trace give density; weak
coordinate uniqueness and proved classical trace give the real surface
representative. No boundary-test density or trace certificate is assumed.
New Codex AI assembly; attributed PDEAtlas global
density and actual geometric trace/exponent transports retained. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.Trace.C1
open WeightedCalderon.WeakProblem
open scoped ENNReal Sobolev ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance : Fact (0 < m+1) := ⟨by omega⟩

 theorem compactBoundaryLift_eq_globalTest
    (D : SmoothBoundedDomain (m+1)) (φ : SobolevSpace.Trace.HalfSpace.GlobalTestFunction m) :
    let _ := D.geometricAtlas
    compactBoundaryLift D φ.1=
      globalTestFunctionToDomainW1pLinear (Ω := (D.carrier : Set (Space (m+1)))) (2 : ENNReal) φ := by
  let _ := D.geometricAtlas
  change compactBoundaryLift D φ.1=globalTestFunctionToDomainW1pLinear (Ω := (D.carrier : Set (Space (m+1)))) (2 : ENNReal) φ
  rw [globalTestFunctionToDomainW1pLinear_eq_mk]
  rfl

 theorem compactBoundaryFractionalTrace_value_ae
    (D : SmoothBoundedDomain (m+1)) (φ : 𝓓((⊤ : Opens (Space (m+1))),ℝ)) :
    (physicalBoundaryValueTwo D (physicalFractionalTraceTwo D (compactBoundaryLift D φ)) : Space (m+1) → ℝ)
      =ᵐ[SobolevSpace.Boundary.Geometry.SurfaceMeasure.surfaceMeasure (D.carrier : Set (Space (m+1)))] φ.toFun := by
  let _ := D.geometricAtlas
  let g : SobolevSpace.Trace.HalfSpace.GlobalTestFunction m := ⟨φ,subset_univ _⟩
  have hg := compactBoundaryLift_eq_globalTest D g
  rw [physicalBoundaryValueTwo_fractionalTraceTwo,hg,physicalTraceTwo_classical]
  exact globalTestFunctionBoundaryLpLinear_apply_ae (2 : ENNReal) g

 theorem denseRange_compactBoundaryFractionalTrace
    (D : SmoothBoundedDomain (m+1)) :
    DenseRange (fun φ : 𝓓((⊤ : Opens (Space (m+1))),ℝ) =>
      physicalFractionalTraceTwo D (compactBoundaryLift D φ)) := by
  let _ := D.geometricAtlas
  let T := physicalFractionalTraceTwo D
  let I := fun φ : 𝓓((⊤ : Opens (Space (m+1))),ℝ) => T (compactBoundaryLift D φ)
  have hdense := denseRange_globalTestFunctionToDomainW1pLinear
    (m := m) (Ω := (D.carrier : Set (Space (m+1)))) (2 : ENNReal) (by norm_num)
  have hclosed : IsClosed (T ⁻¹' closure (range I)) := isClosed_closure.preimage T.continuous
  have hsub : range (globalTestFunctionToDomainW1pLinear
      (m := m) (Ω := (D.carrier : Set (Space (m+1)))) (2 : ENNReal)) ⊆ T ⁻¹' closure (range I) := by
    rintro U ⟨φ,rfl⟩
    apply subset_closure
    exact ⟨φ.1,congrArg T (compactBoundaryLift_eq_globalTest D φ)⟩
  have hcl := closure_minimal hsub hclosed
  intro F
  have hF := hcl (hdense (physicalHilbertLifting D F))
  change T (physicalHilbertLifting D F)∈closure (range I) at hF
  rwa [physicalFractionalTraceTwo_lifting] at hF

end WeightedCalderon.GreenSource
