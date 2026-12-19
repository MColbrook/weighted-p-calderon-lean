module
public import SmoothDirichletBoundaryDatum
public import OriginalSmoothBoundaryDatum
/-! The explicit native fractional-trace baseline and the independently
constructed geometric range baseline are the SAME actual boundary datum.
Uniqueness follows from the injective physical surface-value map.
Codex AI; both prior genuine trace constructions are reused unchanged. -/
@[expose] public noncomputable section
namespace WeightedCalderon.WeakProblem
open scoped ContDiff ENNReal
set_option autoImplicit false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]

theorem smoothDirichletBoundaryDatum_eq_originalSmoothBoundaryDatum
    (D : SmoothBoundedDomain (m+1)) (hp : 1<p)
    (f0 : Space (m+1) → ℝ) (hf0 : ContDiff ℝ ∞ f0) :
    smoothDirichletBoundaryDatum D hp f0 hf0=
      originalSmoothBoundaryDatum D hp f0 hf0 := by
  apply boundaryValue_injective D
  exact (smoothDirichletBoundaryDatum_actual_trace D hp f0 hf0).symm.trans
    (geometricTrace_originalSmoothBoundaryDatum D hp f0 hf0)

end WeightedCalderon.WeakProblem
