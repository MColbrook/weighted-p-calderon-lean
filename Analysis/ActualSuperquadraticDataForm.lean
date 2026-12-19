module
public import ActualPhysicalDNSmoothingOperator

/-! A literal name for the actual canonical physical boundary form
selected by the original continuous-source data. All numerical bands,
measurability, genuine weighted completion and bounded physical lifting
are constructed by the accepted source selector; no quadratic-data or
inverse certificate is supplied. New Codex AI;
the actual source/physical Hilbert projection attribution is retained. -/
@[expose] public noncomputable section
namespace WeightedCalderon.SuperquadraticSource
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]

def actualSuperquadraticDataForm
    (D : SmoothBoundedDomain (m+1)) (hp : 2<p)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγ : SmoothPositiveWeight D.carrier γ)
    (ha : ContinuousOn a (closure (D.carrier : Set (Space (m+1))))) :
    BoundaryData D 2 →L[ℝ] StrongDual ℝ (BoundaryData D 2) := by
  letI : Fact (0 < m+1) := ⟨by omega⟩
  let b := actualContinuousSourceBounds D p γ a hγ ha
  exact superquadraticPhysicalBoundaryForm D hp b.upper b.radius b.upper_nonneg b.radius_pos.le γ a
    b.weight_measurable b.weight_nonneg b.weight_upper b.field_memLp b.field_upper_ae

end WeightedCalderon.SuperquadraticSource
