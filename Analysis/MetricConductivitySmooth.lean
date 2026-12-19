module
public import ActualMatrixKernelDistribution
public import NativeFirstVariableMetricTest

/-! The literal divergence conductivity of a genuinely globally smooth
SPD metric is itself genuinely globally smooth SPD. This constructs the
coefficient input of the native inverse; no metric/conductivity match
or positivity certificate is assumed. Codex AI;
attributed CalderonN metric calculus and Mathlib PosDef algebra reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open Set CalderonN
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ}

theorem smoothMetric_divergenceCoeff_global
    (g : MetricField n) (hg : SmoothMetric univ g) :
    SmoothMetric univ (divergenceCoeff g) := by
  refine ⟨contDiffOn_divergenceCoeff hg, ?_⟩
  intro x hx
  change (chartVolume g x • (g x)⁻¹).PosDef
  exact (hg.2 x hx).inv.smul (Real.sqrt_pos.mpr (hg.2 x hx).det_pos)

end WeightedCalderon.PhysicalExterior
