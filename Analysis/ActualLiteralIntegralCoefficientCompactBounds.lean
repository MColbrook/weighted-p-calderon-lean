module
public import ActualLiteralIntegralCoefficientUniformBounds
/-! Common literal mixed coefficient bounds on EVERY fixed compact K,
including its boundary. A larger compact ball supplies genuine local germs.
Spatial y=hY, state z unscaled; no model or derivative certificate. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.Profile
open Set
open WeightedCalderon.WeakProblem
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {n : ℕ}
local notation "E" => Space (n+2)

theorem exists_actual_literal_integral_coefficient_uniform_compact_bounds
    (p : ℝ) (hp : 1<p) (ell theta : E×ℝ→ℝ)
    (C : SlowCoordinateControl 0 1 ell theta)
    (v : ℕ→E×ℝ→ℝ) (hv : ∀ j,ContDiff ℝ ∞ (v j))
    (hvp : ∀ j,IsFastPeriodic (profilePeriod p) (v j)) (M : ℕ)
    (c : E→ℝ) (hc : ContDiff ℝ ∞ c)
    (K : Set E) (hK : IsCompact K) :
    ∃ epsilon delta : ℝ,
      0<epsilon ∧ epsilon<C.radius ∧ epsilon≤1 ∧ 0<delta ∧ delta≤1 ∧
      ∀ r : ℕ,∃ B : ℝ,0≤B ∧
        ∀ h : ℝ,∀ hh : 0<h,h≤epsilon → ∀ hs : |h|<C.radius,
          ∀ k : ℕ,k≤r → ∀ i j : Fin (n+2),
            ∀ Y : E,h • Y∈K → ∀ z : E,‖z‖≤delta →
              ‖iteratedFDeriv ℝ k
                (actualLiteralIntegralCoefficient p hp ell theta C v M c h hh hs i j)
                (Y,z)‖≤B := by
  obtain ⟨R,hR⟩ := hK.exists_bound_of_continuousOn (continuous_id.continuousOn)
  let R0 : ℝ := max R 0+1
  obtain ⟨epsilon,delta,he,heR,he1,hd,hd1,hBound⟩ :=
    exists_actual_literal_integral_coefficient_uniform_joint_bounds
      p hp ell theta C v hv hvp M c hc (Metric.closedBall (0:E) R0)
      (isCompact_closedBall _ _)
  have hKInside : K⊆interior (Metric.closedBall (0:E) R0) := by
    intro x hx
    have hxB : x∈Metric.ball (0:E) R0 := by
      rw [Metric.mem_ball,dist_zero_right]
      exact (hR x hx).trans_lt ((le_max_left R 0).trans_lt (lt_add_one _))
    have hi : Metric.ball (0:E) R0⊆interior (Metric.closedBall (0:E) R0) := by
      simpa only [Metric.isOpen_ball.interior_eq] using
        (interior_mono (Metric.ball_subset_closedBall :
          Metric.ball (0:E) R0⊆Metric.closedBall (0:E) R0))
    exact hi hxB
  refine ⟨epsilon,delta,he,heR,he1,hd,hd1,?_⟩
  intro r
  obtain ⟨B,hB,hb⟩ := hBound r
  exact ⟨B,hB,fun h hh hhe hs k hk i j Y hY z hz =>
    hb h hh hhe hs k hk i j Y (hKInside hY) z hz⟩

end WeightedCalderon.Profile
end
