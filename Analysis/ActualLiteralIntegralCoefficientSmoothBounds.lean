module
public import ActualLiteralIntegralCoefficientCompactBounds
/-! Common literal mixed coefficient bounds on EVERY fixed compact K,
including its boundary. A larger compact ball supplies genuine local germs.
Spatial y=hY, state z unscaled; no model or derivative certificate. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.Profile
open Set Filter Metric
open WeightedCalderon.WeakProblem
open scoped ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}
local notation "E" => Space (n+2)

theorem exists_actual_literal_integral_coefficient_uniform_smooth_bounds
    (p : ℝ) (hp : 1<p) (ell theta : E×ℝ→ℝ)
    (C : SlowCoordinateControl 0 1 ell theta)
    (v : ℕ→E×ℝ→ℝ) (hv : ∀ j,ContDiff ℝ ∞ (v j))
    (hvp : ∀ j,IsFastPeriodic (profilePeriod p) (v j)) (M : ℕ)
    (c : E→ℝ) (hc : ContDiff ℝ ∞ c)
    (K : Set E) (hK : IsCompact K) :
    ∃ epsilon delta : ℝ,
      0<epsilon ∧ epsilon<C.radius ∧ epsilon≤1 ∧ 0<delta ∧ delta≤1 ∧
      (∀ h : ℝ,∀ hh : 0<h,h≤epsilon → ∀ hs : |h|<C.radius,
        ∀ i j : Fin (n+2),∀ Y : E,h • Y∈K → ∀ z : E,‖z‖≤delta →
          ContDiffAt ℝ ∞
            (actualLiteralIntegralCoefficient p hp ell theta C v M c h hh hs i j)
            (Y,z)) ∧
      ∀ r : ℕ,∃ B : ℝ,0≤B ∧
        ∀ h : ℝ,∀ hh : 0<h,h≤epsilon → ∀ hs : |h|<C.radius,
          ∀ k : ℕ,k≤r → ∀ i j : Fin (n+2),
            ∀ Y : E,h • Y∈K → ∀ z : E,‖z‖≤delta →
              ‖iteratedFDeriv ℝ k
                (actualLiteralIntegralCoefficient p hp ell theta C v M c h hh hs i j)
                (Y,z)‖≤B := by
  classical
  obtain ⟨eb,db,heb,hebR,heb1,hdb,hdb1,hBudget⟩ :=
    exists_actual_literal_integral_coefficient_uniform_compact_bounds
      p hp ell theta C v hv hvp M c hc K hK
  obtain ⟨R,hR⟩ := hK.exists_bound_of_continuousOn (continuous_id.continuousOn)
  let R0 : ℝ := max R 0+1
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
  obtain ⟨F,es,ds,hes,hesR,hes1,hds,hds1,hF,hPeriodic,hValue⟩ :=
    exists_actual_literal_integral_coefficient_families
      p hp ell theta C v hv hvp M c hc (Metric.closedBall (0:E) R0)
        (isCompact_closedBall _ _)
  let epsilon := min eb es
  let delta := min db ds
  refine ⟨epsilon,delta,lt_min heb hes,
    (min_le_left _ _).trans_lt hebR,(min_le_left _ _).trans heb1,
    lt_min hdb hds,(min_le_left _ _).trans hdb1,?_,?_⟩
  · intro h hh hhe hs i j Y hY z hz
    have hheS : h≤es := hhe.trans (min_le_right _ _)
    have hzS : ‖z‖≤ds := hz.trans (min_le_right _ _)
    have hPhase (Y' : E) : (h • Y') 1/h=Y' 1 := by
      change h*Y' 1/h=Y' 1
      apply (div_eq_iff hh.ne').mpr
      ring
    have hSlowContinuous : Continuous (fun q : E×E => h • q.1) :=
      (h • ContinuousLinearMap.fst ℝ E E).continuous
    have hSlow : ∀ᶠ q : E×E in 𝓝 (Y,z),h • q.1∈interior (Metric.closedBall (0:E) R0) :=
      (isOpen_interior.preimage hSlowContinuous).mem_nhds (hKInside hY)
    have hState : ∀ᶠ q : E×E in 𝓝 (Y,z),‖q.2‖<2*ds :=
      (isOpen_lt continuous_snd.norm continuous_const).mem_nhds
        (lt_of_le_of_lt hzS (by linarith : ds<2*ds))
    have hGerm :
        (fun q : E×E => F i j (((h • q.1,q.1 1),h),q.2)) =ᶠ[𝓝 (Y,z)]
          actualLiteralIntegralCoefficient p hp ell theta C v M c h hh hs i j := by
      filter_upwards [hSlow,hState] with q hqSlow hqState
      have hEq := hValue h hh hheS hs (h • q.1) (interior_subset hqSlow)
        q.2 hqState.le i j
      simpa only [hPhase,actualLiteralIntegralCoefficient] using hEq
    let a : (((E×ℝ)×ℝ)×E) := (((0,0),h),0)
    let L := actualJointScaledPhaseLinear (1 : Fin (n+2)) h
    have hPull : ContDiff ℝ ∞
        (fun q : E×E => F i j (((h • q.1,q.1 1),h),q.2)) := by
      have ht : ContDiff ℝ ∞ (fun q : E×E => F i j (a+L q)) :=
        (hF i j).comp (contDiff_const.add L.contDiff)
      simpa only [a,L,actualJointScaledPhaseLinear_apply,Prod.mk_add_mk,
        zero_add,add_zero] using ht
    exact hPull.contDiffAt.congr_of_eventuallyEq hGerm.symm
  · intro r
    obtain ⟨B,hB,hb⟩ := hBudget r
    exact ⟨B,hB,fun h hh hhe hs k hk i j Y hY z hz =>
      hb h hh (hhe.trans (min_le_left _ _)) hs k hk i j Y hY
        z (hz.trans (min_le_left _ _))⟩

end WeightedCalderon.Profile
end
