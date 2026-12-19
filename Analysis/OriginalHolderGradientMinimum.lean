module
public import OriginalHolderLinearizedSmoothMatrix
/-! The manuscript's background gradient minimum is a genuinely attained
positive minimum on the ENTIRE closed domain, constructed from the
actual smooth noncritical source representative. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.HolderBanach
open Set
open WeightedCalderon.WeakProblem
open scoped Gradient
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 24000
variable {m : ℕ}
local notation "E" => Space (m+1)

theorem originalHolderBackground_exists_actual_gradient_minimum
    (D : SmoothBoundedDomain (m+1)) (a p : ℝ)
    (gamma fBoundary u : E → ℝ) (g : E → E)
    (B : OriginalHolderNonlinearBackground D a p gamma fBoundary u g) :
    ∃ m0 : ℝ,0 < m0 ∧ ∃ x0 : E,
      x0∈closure (D.carrier : Set E) ∧ ‖gradient B.psi x0‖=m0 ∧
      ∀ x∈closure (D.carrier : Set E),m0≤‖gradient B.psi x‖ := by
  have hGradient : Continuous (gradient B.psi) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp
      (B.smooth.continuous_fderiv (by simp))
  obtain ⟨x,hx,hMinimum⟩ := D.bounded.isCompact_closure.exists_isMinOn
    (D.nonempty.mono subset_closure) hGradient.norm.continuousOn
  refine ⟨‖gradient B.psi x‖,norm_pos_iff.mpr
    (originalHolderBackground_gradient_nonzero_closure D a p gamma fBoundary u g B x hx),
    x,hx,rfl,?_⟩
  exact fun y hy => hMinimum hy

end WeightedCalderon.HolderBanach
end
