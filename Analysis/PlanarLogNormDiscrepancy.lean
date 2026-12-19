module
public import NormalLogDistanceComparison
import Mathlib.Tactic

/-! A bounded logarithmic discrepancy follows from ACTUAL two-sided inverse
norm comparison. No continuity of the anisotropic discrepancy on the diagonal
is asserted. New assembly: Codex AI; PDEAtlas Apache-2.0
literal fundamentalSolution_two and Mathlib logarithm calculus are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set Filter Metric CalderonN PotentialTheory
open scoped ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local notation "E" => X 2

theorem abs_log_sub_log_le_of_two_sided_bounds
    (u v A B : ℝ) (hu : 0 < u) (hv : 0 < v) (hA : 0 < A) (hB : 0 < B)
    (hUpper : u ≤ A*v) (hLower : v ≤ B*u) :
    |Real.log u - Real.log v| ≤ |Real.log A| + |Real.log B| := by
  have hUp := Real.log_le_log hu hUpper
  rw [Real.log_mul hA.ne' hv.ne'] at hUp
  have hLo := Real.log_le_log hv hLower
  rw [Real.log_mul hB.ne' hu.ne'] at hLo
  apply abs_le.mpr
  constructor
  · linarith [le_abs_self (Real.log B),abs_nonneg (Real.log A)]
  · linarith [le_abs_self (Real.log A),abs_nonneg (Real.log B)]

theorem planar_model_log_discrepancy_of_norm_comparison
    (x q z : E) (hNe : x ≠ q) (hz : z ≠ 0)
    (A B : ℝ) (hA : 0 < A) (hB : 0 < B)
    (hUpper : ‖z‖ ≤ A * dist x q) (hLower : dist x q ≤ B * ‖z‖) :
    |fundamentalSolution 2 z + (2*Real.pi)⁻¹ * Real.log (dist x q)| ≤
      (2*Real.pi)⁻¹ * (|Real.log A| + |Real.log B|) := by
  have hLog := abs_log_sub_log_le_of_two_sided_bounds
    ‖z‖ (dist x q) A B (norm_pos_iff.mpr hz) (dist_pos.mpr hNe) hA hB hUpper hLower
  have hc : 0 ≤ (2*Real.pi)⁻¹ := by positivity
  have hEq : fundamentalSolution 2 z + (2*Real.pi)⁻¹ * Real.log (dist x q) =
      -((2*Real.pi)⁻¹ * (Real.log ‖z‖ - Real.log (dist x q))) := by
    rw [fundamentalSolution_two]
    simp only [one_div]
    ring
  rw [hEq,abs_neg,abs_mul,abs_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left hLog hc

end WeightedCalderon.DistributionRegularity
