module
public import PhysicalSmoothKernelForm

/-! Exact input/output slots for a real symmetric boundary-form difference.
No kernel symmetry is assumed: the OUTPUT test is the first kernel slot.
Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open SobolevSpace
open WeightedCalderon.WeakProblem
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}

theorem physical_form_kernel_difference_apply
    (D : SmoothBoundedDomain (n+1))
    (T M : BoundaryData D 2 →L[ℝ] StrongDual ℝ (BoundaryData D 2))
    (hT : ∀ F G,T F G=T G F) (hM : ∀ F G,M F G=M G F)
    (K : Space (n+1) × Space (n+1) → ℝ)
    (hK : ContDiff ℝ ∞ K) (hKc : HasCompactSupport K)
    (hEq : T-M=physicalSmoothKernelBoundaryForm D K hK hKc)
    (F G : BoundaryData D 2) :
    T F G=M F G+physicalSmoothKernelBoundaryForm D K hK hKc G F := by
  have h := congrArg
    (fun Q : BoundaryData D 2 →L[ℝ] StrongDual ℝ (BoundaryData D 2) => Q G F) hEq
  change T G F-M G F=physicalSmoothKernelBoundaryForm D K hK hKc G F at h
  rw [←hT F G,←hM F G] at h
  linarith

end WeightedCalderon.GreenSource
