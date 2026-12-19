module
public import MatrixBoundaryLiftWeak
public import FractionalTraceOperator
public import PhysicalTraceKernel

/-! Actual smooth-SPD Dirichlet states for genuine ambient boundary data.
The true negative-divergence load and canonical unshifted L2 inverse
construct the state as lift minus source. Its literal all-H10 homogeneous
weak equation and genuine physical/fractional trace are proved, rather
than supplied as a Dirichlet certificate. No boundary continuity or
ambient PDE regularity of the unknown is assumed.
New proof assembly: Codex AI. Attributed actual
matrix inverse, compact-load density and physical trace-kernel proofs reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.ConductivityMetric
open scoped ENNReal InnerProductSpace Sobolev ContDiff Topology Distributions
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {m : ℕ}
local instance : Fact (0 < m+1) := ⟨by omega⟩

 def matrixBoundaryDirichletState
    (D : SmoothBoundedDomain (m+1)) (G : CalderonN.MetricField (m+1))
    (hG : CalderonN.SmoothMetric univ G) {α : ℝ}
    (hA : AEUniformlyElliptic (w1MatrixBase (globalSmoothTensorGraph D G hG 1)) α)
    (φ : 𝓓((⊤ : Opens (Space (m+1))),ℝ)) : H¹((D.carrier : Set (Space (m+1)))) :=
  compactBoundaryLift D φ -
    (matrixDirichletSource (Nat.zero_lt_succ m) D.bounded
      (w1MatrixBase (globalSmoothTensorGraph D G hG 1)) hA
      (matrixBoundaryForcingLp (D.carrier : Set (Space (m+1))) G hG φ)).val

 theorem matrixBoundaryDirichletState_weak
    (D : SmoothBoundedDomain (m+1)) (G : CalderonN.MetricField (m+1))
    (hG : CalderonN.SmoothMetric univ G) {α : ℝ}
    (hA : AEUniformlyElliptic (w1MatrixBase (globalSmoothTensorGraph D G hG 1)) α)
    (φ : 𝓓((⊤ : Opens (Space (m+1))),ℝ))
    (v : H¹₀((D.carrier : Set (Space (m+1))))) :
    interiorVariableCoeffForm (multiplicationCoefficientOperator
      (w1MatrixBase (globalSmoothTensorGraph D G hG 1)))
      (matrixBoundaryDirichletState D G hG hA φ) v=0 := by
  let A := w1MatrixBase (globalSmoothTensorGraph D G hG 1)
  let F := matrixBoundaryForcingLp (D.carrier : Set (Space (m+1))) G hG φ
  let S := matrixDirichletSource (Nat.zero_lt_succ m) D.bounded A hA
  have hU := native_matrix_boundary_lift_weak D G hG φ v
  have hS : interiorVariableCoeffForm (multiplicationCoefficientOperator A) (S F).val v=
      loadFunctional F v := matrixDirichletSource_weak (Nat.zero_lt_succ m) D.bounded A hA F v
  change interiorVariableCoeffForm (multiplicationCoefficientOperator A)
    (compactBoundaryLift D φ-(S F).val) v=0
  rw [map_sub,ContinuousLinearMap.sub_apply,hU,hS,sub_self]

 theorem matrixBoundaryDirichletState_trace
    (D : SmoothBoundedDomain (m+1)) (G : CalderonN.MetricField (m+1))
    (hG : CalderonN.SmoothMetric univ G) {α : ℝ}
    (hA : AEUniformlyElliptic (w1MatrixBase (globalSmoothTensorGraph D G hG 1)) α)
    (φ : 𝓓((⊤ : Opens (Space (m+1))),ℝ)) :
    physicalTraceTwo D (matrixBoundaryDirichletState D G hG hA φ)=
      physicalTraceTwo D (compactBoundaryLift D φ) := by
  let S := matrixDirichletSource (Nat.zero_lt_succ m) D.bounded
    (w1MatrixBase (globalSmoothTensorGraph D G hG 1)) hA
  let F := matrixBoundaryForcingLp (D.carrier : Set (Space (m+1))) G hG φ
  have hz : physicalTraceTwo D (S F).val=0 := (physicalTraceTwo_eq_zero_iff D _).2 (S F).property
  change physicalTraceTwo D (compactBoundaryLift D φ-(S F).val)=_
  rw [map_sub,hz,sub_zero]

 theorem matrixBoundaryDirichletState_fractionalTrace
    (D : SmoothBoundedDomain (m+1)) (G : CalderonN.MetricField (m+1))
    (hG : CalderonN.SmoothMetric univ G) {α : ℝ}
    (hA : AEUniformlyElliptic (w1MatrixBase (globalSmoothTensorGraph D G hG 1)) α)
    (φ : 𝓓((⊤ : Opens (Space (m+1))),ℝ)) :
    physicalFractionalTraceTwo D (matrixBoundaryDirichletState D G hG hA φ)=
      physicalFractionalTraceTwo D (compactBoundaryLift D φ) := by
  apply physicalBoundaryValueTwo_injective D
  rw [physicalBoundaryValueTwo_fractionalTraceTwo,physicalBoundaryValueTwo_fractionalTraceTwo]
  exact matrixBoundaryDirichletState_trace D G hG hA φ

end WeightedCalderon.GreenSource
