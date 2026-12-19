module
public import HolderDerivativeComposition
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.RCLike.Basic

/-! Actual global C1 scalar functions with a Holder derivative and a bounded
value/derivative at ONE fixed anchor have uniform value and derivative bounds
on every true closed ball. The scalar value bound uses the real convex mean
value theorem. Constants precede all functions in later applications.
Codex AI; Mathlib norm/power/mean-value proofs reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Metric
open scoped NNReal
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem actual_C1_holder_anchor_ball_bounds
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : E → ℝ) (hu : ContDiff ℝ 1 u)
    (P : E) (r : ℝ) (hr : 0 ≤ r) (M0 N C a : ℝ≥0)
    (hP : ‖u P‖ ≤ M0) (hDP : ‖fderiv ℝ u P‖ ≤ N)
    (hHolder : HolderWith C a (fderiv ℝ u)) :
    (∀ x ∈ closedBall P r,‖fderiv ℝ u x‖ ≤ (N : ℝ)+(C : ℝ)*r^(a : ℝ)) ∧
    ∀ x ∈ closedBall P r,
      ‖u x‖ ≤ (M0 : ℝ)+((N : ℝ)+(C : ℝ)*r^(a : ℝ))*r := by
  have hDBound : ∀ x ∈ closedBall P r,
      ‖fderiv ℝ u x‖ ≤ (N : ℝ)+(C : ℝ)*r^(a : ℝ) := by
    intro x hx
    have hH : ‖fderiv ℝ u x-fderiv ℝ u P‖ ≤ (C : ℝ)*dist x P^(a : ℝ) := by
      simpa only [dist_eq_norm] using hHolder.dist_le x P
    have hPow : dist x P^(a : ℝ) ≤ r^(a : ℝ) :=
      Real.rpow_le_rpow dist_nonneg hx a.coe_nonneg
    calc
      ‖fderiv ℝ u x‖ ≤ ‖fderiv ℝ u x-fderiv ℝ u P‖+‖fderiv ℝ u P‖ := by
        simpa only [sub_add_cancel] using
          norm_add_le (fderiv ℝ u x-fderiv ℝ u P) (fderiv ℝ u P)
      _ ≤ (C : ℝ)*dist x P^(a : ℝ)+(N : ℝ) := add_le_add hH hDP
      _ ≤ (C : ℝ)*r^(a : ℝ)+(N : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_left hPow C.coe_nonneg) le_rfl
      _ = _ := by ring
  refine ⟨hDBound,?_⟩
  intro x hx
  have hD : ∀ y ∈ closedBall P r,DifferentiableAt ℝ u y :=
    fun y _ => hu.differentiable (by norm_num) y
  have hValue : ‖u x-u P‖ ≤ ((N : ℝ)+(C : ℝ)*r^(a : ℝ))*‖x-P‖ :=
    Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := u)
      (s := closedBall P r) hD hDBound (convex_closedBall P r) (mem_closedBall_self hr) hx
  calc
    ‖u x‖ ≤ ‖u x-u P‖+‖u P‖ := by
      simpa only [sub_add_cancel] using norm_add_le (u x-u P) (u P)
    _ ≤ ((N : ℝ)+(C : ℝ)*r^(a : ℝ))*‖x-P‖+(M0 : ℝ) := add_le_add hValue hP
    _ ≤ ((N : ℝ)+(C : ℝ)*r^(a : ℝ))*r+(M0 : ℝ) := by
      rw [←dist_eq_norm]
      exact add_le_add (mul_le_mul_of_nonneg_left hx (by positivity)) le_rfl
    _ = _ := by ring

end WeightedCalderon.CriticalRegularity
