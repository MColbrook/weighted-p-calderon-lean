module
public import CompatibleWindowKernelPatch
public import GreenDiagonalIntegrability

/-! The SAME compatible-window patch has true JOINT local L1 including
the diagonal. Point cover and actual local joint L1 identify a genuine
model near each diagonal point. Null diagonal transfer is only AE;
no pointwise diagonal value, positivity or global-Q premise is added.
Codex AI; attributed GreenDiagonalIntegrability
localization and actual compatible-window equality are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open Set MeasureTheory TopologicalSpace CalderonN
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {I : Type*}
local instance : NeZero (m+1) := ⟨Nat.succ_ne_zero m⟩

theorem compatibleWindowPatchedKernel_joint_locallyIntegrable
    (T : Set (Space (m+1))) (hT : IsOpen T)
    (W : I→Opens (Space (m+1)))
    (K : I→Space (m+1)×Space (m+1)→ℝ)
    (cover : ∀ q∈OffDiagonal T,∃ i,q.1∈W i ∧ q.2∈W i)
    (hInside : ∀ i,(W i : Set (Space (m+1)))⊆T)
    (hAgree : ∀ i j,EqOn (K i) (K j)
      (OffDiagonal ((W i : Set (Space (m+1)))∩(W j : Set (Space (m+1))))))
    (hSmooth : ∀ i,ContDiffOn ℝ ∞ (K i) (OffDiagonal (W i : Set (Space (m+1)))))
    (hDiagCover : ∀ x∈T,∃ i,x∈W i)
    (hJoint : ∀ i,LocallyIntegrableOn (K i)
      ((W i : Set (Space (m+1)))×ˢ(W i : Set (Space (m+1)))) volume) :
    LocallyIntegrableOn (compatibleWindowPatchedKernel T W K cover) (T×ˢT) volume := by
  apply kernel_locallyIntegrable_joint_of_diagonal_models T hT
    (compatibleWindowPatchedKernel T W K cover)
    (compatibleWindowPatchedKernel_contDiffOn T W K cover hInside hAgree hSmooth)
  intro x hx
  obtain ⟨i,hxi⟩ := hDiagCover x hx
  refine ⟨W i,(W i).isOpen,hxi,hInside i,K i,fun _ => 0,hJoint i,
    continuousOn_const,?_⟩
  intro a ha b hb hab
  rw [compatibleWindowPatchedKernel_eq_on_window T W K cover hInside hAgree i
    ⟨ha,hb,hab⟩,sub_self]

end WeightedCalderon.PhysicalExterior
