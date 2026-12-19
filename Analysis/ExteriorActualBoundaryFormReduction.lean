module
public import ExteriorCommonCoerciveSource
public import HilbertBoundaryForm

/-! Equality of the ACTUAL projected physical boundary operators, composed
with any fixed bounded inner trace, implies equality of exterior source
readouts for the SAME actual coercive exterior form. The minimum-energy
identity is DERIVED by diagonal evaluation; it is not a certificate input.
This retains the actual complete weighted interior correction spaces.
Codex AI; reviewed physical projection forms,
Root's projection identities and the genuine coercive source are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.ExteriorHilbert
open scoped InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
variable {X Z Y₁ Y₂ : Type*}
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
variable [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable [NormedAddCommGroup Y₁] [InnerProductSpace ℝ Y₁] [CompleteSpace Y₁]
variable [NormedAddCommGroup Y₂] [InnerProductSpace ℝ Y₂] [CompleteSpace Y₂]
variable (B : X →L[ℝ] X →L[ℝ] ℝ)
variable (T : X →L[ℝ] Z)
variable (M₁ : ClosedSubmodule ℝ Y₁) (K₁ : Z →L[ℝ] Y₁)
variable (M₂ : ClosedSubmodule ℝ Y₂) (K₂ : Z →L[ℝ] Y₂)

local instance : CompleteSpace M₁.toSubmodule := M₁.isClosed.completeSpace_coe
local instance : CompleteSpace M₂.toSubmodule := M₂.isClosed.completeSpace_coe

theorem residualLift_comp_boundaryMap (x : X) :
    residualLift M₁.toSubmodule (K₁.comp T) x =
      HilbertAffine.residualProjection M₁ (K₁ (T x)) := by
  rw [residualLift_apply,HilbertAffine.residualProjection_formula]
  rfl

theorem minimum_energy_eq_of_boundaryForm_eq
    (hQ : HilbertBoundary.projectedBoundaryForm M₁ K₁ =
      HilbertBoundary.projectedBoundaryForm M₂ K₂) (x : X) :
    ‖residualLift M₁.toSubmodule (K₁.comp T) x‖^2 =
      ‖residualLift M₂.toSubmodule (K₂.comp T) x‖^2 := by
  have h := congrArg (fun Q : Z →L[ℝ] StrongDual ℝ Z => Q (T x) (T x)) hQ
  unfold HilbertBoundary.projectedBoundaryForm at h
  rw [HilbertBoundary.boundaryForm_self,HilbertBoundary.boundaryForm_self] at h
  rw [residualLift_comp_boundaryMap T M₁ K₁,residualLift_comp_boundaryMap T M₂ K₂]
  exact h

theorem coerciveReducedSource_eq_of_boundaryForm_eq
    (hB : IsCoercive B)
    (hQ : HilbertBoundary.projectedBoundaryForm M₁ K₁ =
      HilbertBoundary.projectedBoundaryForm M₂ K₂) :
    coerciveReducedSource B M₁.toSubmodule (K₁.comp T) hB =
      coerciveReducedSource B M₂.toSubmodule (K₂.comp T) hB :=
  coerciveReducedSource_eq_of_minimum_energy_eq B M₁.toSubmodule (K₁.comp T)
    M₂.toSubmodule (K₂.comp T) hB
      (minimum_energy_eq_of_boundaryForm_eq T M₁ K₁ M₂ K₂ hQ)

theorem coerciveExtendedSource_exterior_eq_of_boundaryForm_eq
    (hB : IsCoercive B)
    (hQ : HilbertBoundary.projectedBoundaryForm M₁ K₁ =
      HilbertBoundary.projectedBoundaryForm M₂ K₂) :
    (ContinuousLinearMap.fst ℝ X M₁.toSubmodule).comp
      (coerciveExtendedSource B M₁.toSubmodule (K₁.comp T) hB) =
    (ContinuousLinearMap.fst ℝ X M₂.toSubmodule).comp
      (coerciveExtendedSource B M₂.toSubmodule (K₂.comp T) hB) := by
  rw [coerciveExtendedSource_exterior_readout,coerciveExtendedSource_exterior_readout]
  exact coerciveReducedSource_eq_of_boundaryForm_eq B T M₁ K₁ M₂ K₂ hB hQ

end WeightedCalderon.ExteriorHilbert
