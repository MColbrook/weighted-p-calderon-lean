module
public import ExteriorActualBoundaryFormReduction
import Mathlib.Tactic
/-! Actual exterior variational sources on DIFFERENT Hilbert rooms.
A genuine continuous linear equivalence with literal exterior energy
covariance transports coercivity. Polarization of true minimized
interior energies then transports the constructed coercive inverse.
Equal projected boundary DATA plus actual inner-trace transport
DERIVE the required minimum-energy relation. No equality of source
operators or desired solution certificate is an input.
Codex AI; Root's accepted Hilbert reduction,
actual project boundary forms and PDEAtlas weak uniqueness reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.ExteriorHilbert
open scoped InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X₁ X₂ Y₁ Y₂ : Type*}
variable [NormedAddCommGroup X₁] [InnerProductSpace ℝ X₁]
variable [NormedAddCommGroup X₂] [InnerProductSpace ℝ X₂]
variable [NormedAddCommGroup Y₁] [InnerProductSpace ℝ Y₁]
variable [NormedAddCommGroup Y₂] [InnerProductSpace ℝ Y₂]

theorem actual_exterior_coercivity_of_equiv_energy
    (J : X₂ ≃L[ℝ] X₁)
    (B₁ : X₁→L[ℝ]X₁→L[ℝ]ℝ) (B₂ : X₂→L[ℝ]X₂→L[ℝ]ℝ)
    (hB₁ : IsCoercive B₁) (hCov : ∀ x w,B₁ (J x) (J w)=B₂ x w) :
    IsCoercive B₂ := by
  obtain ⟨α,hα,hLower⟩ := hB₁
  let C : ℝ := ‖J.symm.toContinuousLinearMap‖+1
  have hC : 0<C := by dsimp [C]; positivity
  refine ⟨α/C^2,by positivity,?_⟩
  intro x
  have hNorm : ‖x‖≤C*‖J x‖ := by
    calc
      _ ≤ ‖J.symm.toContinuousLinearMap‖*‖J x‖ := by
        simpa only [ContinuousLinearEquiv.coe_coe,J.symm_apply_apply] using
          J.symm.toContinuousLinearMap.le_opNorm (J x)
      _ ≤ C*‖J x‖ :=
        mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (norm_nonneg _)
  have hSq := (sq_le_sq₀ (norm_nonneg x)
    (mul_nonneg hC.le (norm_nonneg (J x)))).mpr hNorm
  rw [mul_pow] at hSq
  calc
    (α/C^2)*‖x‖*‖x‖=(α/C^2)*‖x‖^2 := by ring
    _ ≤ (α/C^2)*(C^2*‖J x‖^2) :=
      mul_le_mul_of_nonneg_left hSq (by positivity)
    _ = α*‖J x‖^2 := by field_simp [hC.ne']
    _ = α*‖J x‖*‖J x‖ := by ring
    _ ≤ B₁ (J x) (J x) := hLower (J x)
    _ = B₂ x x := hCov x x

theorem actual_reduced_form_covariance_of_minimum_energy
    (J : X₂ ≃L[ℝ] X₁)
    (B₁ : X₁→L[ℝ]X₁→L[ℝ]ℝ) (B₂ : X₂→L[ℝ]X₂→L[ℝ]ℝ)
    (M₁ : Submodule ℝ Y₁) [CompleteSpace M₁] (L₁ : X₁→L[ℝ]Y₁)
    (M₂ : Submodule ℝ Y₂) [CompleteSpace M₂] (L₂ : X₂→L[ℝ]Y₂)
    (hCov : ∀ x w,B₁ (J x) (J w)=B₂ x w)
    (hQ : ∀ x,‖residualLift M₁ L₁ (J x)‖^2=‖residualLift M₂ L₂ x‖^2)
    (x w : X₂) :
    coerciveReducedForm B₁ M₁ L₁ (J x) (J w)=
      coerciveReducedForm B₂ M₂ L₂ x w := by
  have hQComp : ∀ z,‖residualLift M₁ (L₁.comp J.toContinuousLinearMap) z‖^2=
      ‖residualLift M₂ L₂ z‖^2 := by
    intro z
    simpa only [residualLift_apply,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe] using hQ z
  have hInner := reduced_inner_eq_of_minimum_energy_eq
    M₁ (L₁.comp J.toContinuousLinearMap) M₂ L₂ hQComp x w
  have hInner' :
      ⟪residualLift M₁ L₁ (J x),residualLift M₁ L₁ (J w)⟫_ℝ=
      ⟪residualLift M₂ L₂ x,residualLift M₂ L₂ w⟫_ℝ := by
    simpa only [residualLift_apply,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe] using hInner
  rw [coerciveReducedForm_apply,coerciveReducedForm_apply,hCov,hInner']

theorem actual_reduced_source_covariance_of_minimum_energy
    [CompleteSpace X₁] [CompleteSpace X₂]
    (J : X₂ ≃L[ℝ] X₁)
    (B₁ : X₁→L[ℝ]X₁→L[ℝ]ℝ) (B₂ : X₂→L[ℝ]X₂→L[ℝ]ℝ)
    (M₁ : Submodule ℝ Y₁) [CompleteSpace M₁] (L₁ : X₁→L[ℝ]Y₁)
    (M₂ : Submodule ℝ Y₂) [CompleteSpace M₂] (L₂ : X₂→L[ℝ]Y₂)
    (hB₁ : IsCoercive B₁) (hB₂ : IsCoercive B₂)
    (hCov : ∀ x w,B₁ (J x) (J w)=B₂ x w)
    (hQ : ∀ x,‖residualLift M₁ L₁ (J x)‖^2=‖residualLift M₂ L₂ x‖^2)
    (ell : StrongDual ℝ X₁) :
    J (coerciveReducedSource B₂ M₂ L₂ hB₂
        (ell.comp J.toContinuousLinearMap))=
      coerciveReducedSource B₁ M₁ L₁ hB₁ ell := by
  apply coerciveReducedSource_unique B₁ M₁ L₁ hB₁ ell
  intro w
  have hForm := actual_reduced_form_covariance_of_minimum_energy
    J B₁ B₂ M₁ L₁ M₂ L₂ hCov hQ
    (coerciveReducedSource B₂ M₂ L₂ hB₂
      (ell.comp J.toContinuousLinearMap)) (J.symm w)
  rw [J.apply_symm_apply] at hForm
  rw [hForm]
  simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
    J.apply_symm_apply] using
    coerciveReducedSource_equation B₂ M₂ L₂ hB₂
      (ell.comp J.toContinuousLinearMap) (J.symm w)

theorem actual_reduced_source_covariance_of_boundary_DATA
    [CompleteSpace X₁] [CompleteSpace X₂] [CompleteSpace Y₁] [CompleteSpace Y₂]
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (J : X₂ ≃L[ℝ] X₁)
    (B₁ : X₁→L[ℝ]X₁→L[ℝ]ℝ) (B₂ : X₂→L[ℝ]X₂→L[ℝ]ℝ)
    (T₁ : X₁→L[ℝ]Z) (T₂ : X₂→L[ℝ]Z)
    (M₁ : ClosedSubmodule ℝ Y₁) (K₁ : Z→L[ℝ]Y₁)
    (M₂ : ClosedSubmodule ℝ Y₂) (K₂ : Z→L[ℝ]Y₂)
    (hB₁ : IsCoercive B₁) (hB₂ : IsCoercive B₂)
    (hCov : ∀ x w,B₁ (J x) (J w)=B₂ x w)
    (hTrace : ∀ x,T₁ (J x)=T₂ x)
    (hDATA : HilbertBoundary.projectedBoundaryForm M₁ K₁=
      HilbertBoundary.projectedBoundaryForm M₂ K₂)
    (ell : StrongDual ℝ X₁) :
    letI : CompleteSpace M₁.toSubmodule := M₁.isClosed.completeSpace_coe
    letI : CompleteSpace M₂.toSubmodule := M₂.isClosed.completeSpace_coe
    J (coerciveReducedSource B₂ M₂.toSubmodule (K₂.comp T₂) hB₂
        (ell.comp J.toContinuousLinearMap))=
      coerciveReducedSource B₁ M₁.toSubmodule (K₁.comp T₁) hB₁ ell := by
  letI : CompleteSpace M₁.toSubmodule := M₁.isClosed.completeSpace_coe
  letI : CompleteSpace M₂.toSubmodule := M₂.isClosed.completeSpace_coe
  apply actual_reduced_source_covariance_of_minimum_energy
    J B₁ B₂ M₁.toSubmodule (K₁.comp T₁) M₂.toSubmodule (K₂.comp T₂)
    hB₁ hB₂ hCov ?_ ell
  intro x
  have h := minimum_energy_eq_of_boundaryForm_eq T₂ M₁ K₁ M₂ K₂ hDATA x
  rw [residualLift_comp_boundaryMap T₁ M₁ K₁,
    residualLift_comp_boundaryMap T₂ M₂ K₂,hTrace x]
  simpa only [residualLift_comp_boundaryMap] using h

end WeightedCalderon.ExteriorHilbert
