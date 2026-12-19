module

public import LocalMetricPullback

/-!
# Actual inverse derivatives of smooth partial coordinate homeomorphisms

Neighborhood inverse identities give the literal Frechet inverse-product
identity, hence a nonzero coordinate Jacobian determinant. No derivative
invertibility field is supplied. Author: Codex AI;
reuses pinned Mathlib chain rules/local inverse germs and the attributed
OpenAICalderon coordinate matrix composition proof.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace WeightedCalderon.ConductivityMetric

open Filter Set
open scoped ContDiff Topology

variable {n : ℕ} [NeZero n]

set_option backward.isDefEq.respectTransparency false

theorem openPartial_fderiv_inverse_product
    (e : OpenPartialHomeomorph (CalderonN.X n) (CalderonN.X n))
    (he : ContDiff ℝ ∞ e) (hei : ContDiff ℝ ∞ e.symm)
    (x : CalderonN.X n) (hx : x ∈ e.source) :
    (fderiv ℝ e.symm (e x)).comp (fderiv ℝ e x) = ContinuousLinearMap.id ℝ (CalderonN.X n) := by
  have hd := ((hei.differentiable (by simp) (e x)).hasFDerivAt).comp x
    ((he.differentiable (by simp) x).hasFDerivAt)
  have hGerm : (e.symm ∘ e) =ᶠ[𝓝 x] id := by
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    exact e.left_inv hy
  exact (hd.congr_of_eventuallyEq hGerm.symm).unique (hasFDerivAt_id x)

theorem openPartial_coordinateJacobian_det_ne_zero
    (e : OpenPartialHomeomorph (CalderonN.X n) (CalderonN.X n))
    (he : ContDiff ℝ ∞ e) (hei : ContDiff ℝ ∞ e.symm)
    (x : CalderonN.X n) (hx : x ∈ e.source) :
    (CalderonN.coordinateJacobian e x).det ≠ 0 := by
  have hD := openPartial_fderiv_inverse_product e he hei x hx
  have hM := congrArg CalderonN.coordinateMatrix hD
  rw [CalderonN.coordinateMatrix_comp,CalderonN.coordinateMatrix_id] at hM
  intro hz
  have hd := congrArg Matrix.det hM
  change (CalderonN.coordinateJacobian e.symm (e x) * CalderonN.coordinateJacobian e x).det = (1 : CalderonN.Mat n).det at hd
  rw [Matrix.det_mul,hz,mul_zero,Matrix.det_one] at hd
  exact zero_ne_one hd

theorem openPartial_inverse_coordinateJacobian_det_ne_zero
    (e : OpenPartialHomeomorph (CalderonN.X n) (CalderonN.X n))
    (he : ContDiff ℝ ∞ e) (hei : ContDiff ℝ ∞ e.symm)
    (x : CalderonN.X n) (hx : x ∈ e.target) :
    (CalderonN.coordinateJacobian e.symm x).det ≠ 0 :=
  openPartial_coordinateJacobian_det_ne_zero e.symm hei he x hx

end WeightedCalderon.ConductivityMetric
