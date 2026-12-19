module
public import OriginalHolderDirichletCurveSpatialReading
/-! Fixed-point observations of the actual original spatial curve.
This keeps the native Holder instances fixed before parameter
derivative comparison. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.HolderBanach
open Set Filter
open WeightedCalderon.WeakProblem
open scoped Topology ContDiff Gradient
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
set_option synthInstance.maxHeartbeats 200000
variable {m : ℕ}
local notation "E" => Space (m+1)

theorem originalHolderMap_eventually_spatial_curve_at
    (D : SmoothBoundedDomain (m+1)) (a p : ℝ)
    (gamma fBoundary u : E → ℝ) (g : E → E)
    (B : OriginalHolderNonlinearBackground D a p gamma fBoundary u g)
    (v : OriginalHolderZero D a) (H : E → ℝ) (hH : ContDiff ℝ 2 H)
    (hRead : ∀ y : closure (D.carrier : Set E),
      H y=holderScalarValue _ v.val.val.1 y)
    (x : E) (hx : x∈(D.carrier : Set E)) :
    (fun t : ℝ => holderScalarValue (closure (D.carrier : Set E))
      (originalHolderNonlinearMap D a p B.scalar B.reciprocal B.power0 B.power1
        (B.coefficient,t • v)) (originalHolderClosureRetraction D x)) =ᶠ[𝓝 0]
      (fun t : ℝ => PDE.divergence
        (fun y => flux p (gamma y) (gradient B.psi y+t • gradient H y)) x) := by
  exact (originalHolderMap_eventually_spatial_curve
    D a p gamma fBoundary u g B v H hH hRead).mono (fun t ht => ht x hx)

end WeightedCalderon.HolderBanach
end
