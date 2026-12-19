module
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Operations
/-! Lower Taylor-order bounds from the actual second derivative on a convex
closed ball, including the value and first derivative. Used to retain the
FULL C^N norm in manuscript D190. Codex AI; pinned Mathlib convex mean
value theorem supplies both actual estimates. -/
@[expose] public noncomputable section
namespace WeightedCalderon
open Set
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 650000

theorem actual_zero_first_jet_closed_ball_bounds
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R M : ℝ) (hR : 0≤R) (hM : 0≤M) (f : E→ℝ)
    (hf : ∀ x∈Metric.closedBall (0:E) R,ContDiffAt ℝ 2 f x)
    (hf0 : f 0=0) (hDf0 : fderiv ℝ f 0=0)
    (hSecond : ∀ x∈Metric.closedBall (0:E) R,
      ‖fderiv ℝ (fderiv ℝ f) x‖≤M) :
    ∀ x∈Metric.closedBall (0:E) R,
      ‖fderiv ℝ f x‖≤M*R ∧ ‖f x‖≤M*R^2 := by
  have h0 : (0:E)∈Metric.closedBall (0:E) R := Metric.mem_closedBall_self hR
  have hGrad : ∀ x∈Metric.closedBall (0:E) R,‖fderiv ℝ f x‖≤M*R := by
    intro x hx
    have hd := (convex_closedBall (0:E) R).norm_image_sub_le_of_norm_fderiv_le
      (fun y hy => ((hf y hy).fderiv_right (m := 1) (by norm_num)).differentiableAt
        (by norm_num)) hSecond h0 hx
    have hd' : ‖fderiv ℝ f x‖≤M*‖x‖ := by
      simpa only [hDf0,sub_zero] using hd
    exact hd'.trans (mul_le_mul_of_nonneg_left
      (by simpa only [Metric.mem_closedBall,dist_zero_right] using hx) hM)
  intro x hx
  refine ⟨hGrad x hx,?_⟩
  have hv := (convex_closedBall (0:E) R).norm_image_sub_le_of_norm_fderiv_le
    (fun y hy => (hf y hy).differentiableAt (by norm_num)) hGrad h0 hx
  have hv' : ‖f x‖≤(M*R)*‖x‖ := by simpa only [hf0,sub_zero] using hv
  calc
    ‖f x‖≤(M*R)*‖x‖ := hv'
    _≤(M*R)*R := mul_le_mul_of_nonneg_left
      (by simpa only [Metric.mem_closedBall,dist_zero_right] using hx) (mul_nonneg hM hR)
    _=M*R^2 := by ring

end WeightedCalderon
end
