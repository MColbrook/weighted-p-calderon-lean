module

public import CappedBoundaryBarrierCalculus

/-!
# Actual lateral quadratic boundary-barrier jets

The literal smooth augmentation f(x)+B*norm(x-Q)^2 has the actual gradient
Df+2B(x-Q) and Hessian D2f+2B*id.  The bounds below are independent of
Q as soon as the true distance and datum jet bounds are uniform.  This
provides the lateral boundary domination term needed by local barriers.
Author: Codex AI.  Reuse: Mathlib actual norm-square,
Riesz and Frechet product calculus and the preceding true gradient helper.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open scoped InnerProductSpace ContDiff

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

def boundaryQuadraticAugmentation (f : E → ℝ) (B : ℝ) (Q x : E) : ℝ :=
  f x+B*‖x-Q‖^2

theorem boundaryQuadraticAugmentation_contDiff (f : E → ℝ) (hf : ContDiff ℝ ∞ f) (B : ℝ) (Q : E) :
    ContDiff ℝ ∞ (boundaryQuadraticAugmentation f B Q) := by
  have hN : ContDiff ℝ ∞ (fun x : E => ‖x-Q‖^2) := (contDiff_id.sub contDiff_const).norm_sq ℝ
  have hB : ContDiff ℝ ∞ (fun _ : E => B) := contDiff_const
  exact hf.add (hB.mul hN)

theorem gradient_boundaryQuadraticAugmentation (f : E → ℝ) (B : ℝ) (Q x : E)
    (hf : DifferentiableAt ℝ f x) :
    gradient (boundaryQuadraticAugmentation f B Q) x=gradient f x+(2*B) • (x-Q) := by
  have hN := ((hasFDerivAt_id x).sub_const Q).norm_sq
  have hd := hf.hasFDerivAt.add (hN.const_mul B)
  change HasFDerivAt (boundaryQuadraticAugmentation f B Q) _ x at hd
  apply (InnerProductSpace.toDual ℝ E).injective
  rw [map_add,map_smul,toDual_gradient,toDual_gradient,hd.fderiv]
  ext v
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,innerSL_apply_apply,
    ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul,id_eq,InnerProductSpace.toDual_apply_apply]
  ring

theorem fderiv_gradient_boundaryQuadraticAugmentation (f : E → ℝ) (B : ℝ) (Q x : E)
    (hf : ContDiff ℝ 2 f) :
    fderiv ℝ (gradient (boundaryQuadraticAugmentation f B Q)) x=
      fderiv ℝ (gradient f) x+(2*B) • ContinuousLinearMap.id ℝ E := by
  have heq : gradient (boundaryQuadraticAugmentation f B Q)=
      fun y => gradient f y+(2*B) • (y-Q) :=
    funext fun y => gradient_boundaryQuadraticAugmentation f B Q y (hf.differentiable (by norm_num) y)
  rw [heq]
  have hd := ((gradient_contDiff_one_of_two f hf).differentiable (by norm_num) x).hasFDerivAt.add
    (((hasFDerivAt_id x).sub_const Q).const_smul (2*B))
  exact hd.fderiv

theorem boundaryQuadraticAugmentation_gradient_bound (f : E → ℝ) (B D R : ℝ) (Q x : E)
    (hf : DifferentiableAt ℝ f x) (hB : 0 ≤ B)
    (hD : ‖gradient f x‖ ≤ D) (hR : ‖x-Q‖ ≤ R) :
    ‖gradient (boundaryQuadraticAugmentation f B Q) x‖ ≤ D+2*B*R := by
  rw [gradient_boundaryQuadraticAugmentation f B Q x hf]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ 2*B)]
  exact add_le_add hD (mul_le_mul_of_nonneg_left hR (by positivity))

theorem boundaryQuadraticAugmentation_hessian_bound (f : E → ℝ) (B F : ℝ) (Q x : E)
    (hf : ContDiff ℝ 2 f) (hB : 0 ≤ B) (hF : ‖fderiv ℝ (gradient f) x‖ ≤ F) :
    ‖fderiv ℝ (gradient (boundaryQuadraticAugmentation f B Q)) x‖ ≤
      F+2*B*‖ContinuousLinearMap.id ℝ E‖ := by
  rw [fderiv_gradient_boundaryQuadraticAugmentation f B Q x hf]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ 2*B)]
  exact add_le_add hF le_rfl

end WeightedCalderon.CriticalRegularity
