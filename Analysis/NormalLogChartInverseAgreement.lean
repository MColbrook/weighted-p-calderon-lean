module
public import NormalLogChartGeometry
import Mathlib.Tactic

/-! Pointwise agreement of a genuinely selected chart inverse with the actual
joint normal inverse. Only literal forward values and membership are used.
New assembly: Codex AI; no inverse agreement is assumed. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set Metric CalderonN
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 600000
variable {n : ℕ} [NeZero n] [Nontrivial (Fin n)]

theorem normalLogChart_inverse_eq_of_forward
    (e : Frame n) (expMap : X n × X n → X n) (q : X n) (t : ℝ)
    (c : OpenPartialHomeomorph (X n) (X n))
    (hSource : c.source = Metric.ball (0 : X n) t)
    (hChart : (c : X n → X n) = normalLogChartMap e expMap q)
    (x z : X n) (hz : ‖z‖ < t)
    (hForward : normalLogChartMap e expMap q z = x) :
    x ∈ c.target ∧ c.symm x = z := by
  have hzS : z ∈ c.source := by rw [hSource]; exact mem_ball_zero_iff.mpr hz
  have hcval : c z = x := by rw [hChart]; exact hForward
  have hxT : x ∈ c.target := by
    have hm : c z ∈ c.target := c.map_source hzS
    rwa [hcval] at hm
  refine ⟨hxT,?_⟩
  calc
    c.symm x = c.symm (c z) := congrArg c.symm hcval.symm
    _ = z := c.left_inv hzS

theorem normalLogChart_inverse_eqOn_of_forward
    (e : Frame n) (expMap : X n × X n → X n) (q : X n) (t : ℝ)
    (c : OpenPartialHomeomorph (X n) (X n))
    (hSource : c.source = Metric.ball (0 : X n) t)
    (hChart : (c : X n → X n) = normalLogChartMap e expMap q)
    (B : Set (X n)) (Z : X n → X n)
    (hNorm : ∀ x ∈ B,‖Z x‖ < t)
    (hForward : ∀ x ∈ B,normalLogChartMap e expMap q (Z x) = x) :
    B ⊆ c.target ∧ EqOn c.symm Z B := by
  have hm (x : X n) (hx : x ∈ B) :=
    normalLogChart_inverse_eq_of_forward e expMap q t c hSource hChart
      x (Z x) (hNorm x hx) (hForward x hx)
  exact ⟨fun x hx => (hm x hx).1,fun x hx => (hm x hx).2⟩

end WeightedCalderon.DistributionRegularity
