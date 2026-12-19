module
public import PhysicalCollarTransitionIdentities
import Mathlib.Tactic
/-! The actual physical representatives of a homeomorphism between
open collars form a genuine smooth open partial homeomorphism with
EXACT original source/target and total forward/inverse functions.
No global smoothness away from the collars is inferred.
Codex AI; attributed subtype homeomorphism
identities and Mathlib local calculus reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1700000
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U V : Set E}

theorem exists_actual_physical_collar_open_partial_homeomorphism
    (H : U ≃ₜ V) (hU : IsOpen U) (hV : IsOpen V)
    (hPhi : ContDiffOn ℝ ∞ (physicalCollarTransition H) U)
    (hPsi : ContDiffOn ℝ ∞ (physicalCollarTransition H.symm) V) :
    ∃ F : OpenPartialHomeomorph E E,
      F.source=U ∧ F.target=V ∧
      (F : E→E)=physicalCollarTransition H ∧
      (F.symm : E→E)=physicalCollarTransition H.symm ∧
      ContDiffOn ℝ ∞ F F.source ∧ ContDiffOn ℝ ∞ F.symm F.target := by
  let F : OpenPartialHomeomorph E E :=
    { toFun := physicalCollarTransition H
      invFun := physicalCollarTransition H.symm
      source := U
      target := V
      map_source' := fun _ hx => physicalCollarTransition_mem H hx
      map_target' := fun _ hx => physicalCollarTransition_mem H.symm hx
      left_inv' := fun _ hx => physicalCollarTransition_left_inverse H hx
      right_inv' := fun _ hx => physicalCollarTransition_left_inverse H.symm hx
      continuousOn_toFun := hPhi.continuousOn
      continuousOn_invFun := hPsi.continuousOn
      open_source := hU
      open_target := hV }
  exact ⟨F,rfl,rfl,rfl,rfl,hPhi,hPsi⟩

end WeightedCalderon.GreenSource
