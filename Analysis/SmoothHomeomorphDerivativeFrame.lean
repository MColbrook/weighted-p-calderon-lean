module
public import Mathlib
/-! The actual derivative of a global C1 homeomorphism with C1 inverse is a
continuous linear equivalence, with the actual inverse derivative. This follows
from the two genuine derivative chain identities, not a supplied Jacobian
certificate. Codex AI; Mathlib Frechet chain rule reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.ObservationGeometry
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def smoothHomeomorphDerivativeEquiv
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃ₜ F) (he : ContDiff ℝ 1 e) (hei : ContDiff ℝ 1 e.symm)
    (x : E) : E ≃L[ℝ] F := by
  have hd := (he.differentiable one_ne_zero x).hasFDerivAt
  have hdi := (hei.differentiable one_ne_zero (e x)).hasFDerivAt
  have hleft : (fderiv ℝ e.symm (e x)).comp (fderiv ℝ e x) =
      ContinuousLinearMap.id ℝ E := by
    have h := hdi.comp x hd
    have heq : (fun y => e.symm (e y)) = (fun y : E => y) := funext e.symm_apply_apply
    have hh : HasFDerivAt (fun y : E => y)
        ((fderiv ℝ e.symm (e x)).comp (fderiv ℝ e x)) x := by
      simpa only [Function.comp_def, e.symm_apply_apply] using h
    exact hh.unique (hasFDerivAt_id x)
  have hright : (fderiv ℝ e x).comp (fderiv ℝ e.symm (e x)) =
      ContinuousLinearMap.id ℝ F := by
    have hd' : HasFDerivAt e (fderiv ℝ e x) (e.symm (e x)) := by
      simpa only [e.symm_apply_apply] using hd
    have h := hd'.comp (e x) hdi
    have heq : (fun y => e (e.symm y)) = (fun y : F => y) := funext e.apply_symm_apply
    have hh : HasFDerivAt (fun y : F => y)
        ((fderiv ℝ e x).comp (fderiv ℝ e.symm (e x))) (e x) := by
      simpa only [Function.comp_def, e.apply_symm_apply] using h
    exact hh.unique (hasFDerivAt_id (e x))
  exact
    { toLinearEquiv :=
        { toLinearMap := (fderiv ℝ e x).toLinearMap
          invFun := fderiv ℝ e.symm (e x)
          left_inv := fun y => by
            change (fderiv ℝ e.symm (e x)) ((fderiv ℝ e x) y) = y
            simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using
              congrArg (fun L : E →L[ℝ] E => L y) hleft
          right_inv := fun y => by
            change (fderiv ℝ e x) ((fderiv ℝ e.symm (e x)) y) = y
            simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using
              congrArg (fun L : F →L[ℝ] F => L y) hright }
      continuous_toFun := (fderiv ℝ e x).continuous
      continuous_invFun := (fderiv ℝ e.symm (e x)).continuous }

theorem smoothHomeomorphDerivativeEquiv_apply
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃ₜ F) (he : ContDiff ℝ 1 e) (hei : ContDiff ℝ 1 e.symm)
    (x y : E) :
    smoothHomeomorphDerivativeEquiv e he hei x y = fderiv ℝ e x y := rfl

theorem smoothHomeomorphDerivativeEquiv_symm_apply
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃ₜ F) (he : ContDiff ℝ 1 e) (hei : ContDiff ℝ 1 e.symm)
    (x : E) (y : F) :
    (smoothHomeomorphDerivativeEquiv e he hei x).symm y =
      fderiv ℝ e.symm (e x) y := rfl
end WeightedCalderon.ObservationGeometry
