module
public import SmoothSourceChartMetricTransition
import Mathlib.Tactic

/-! Actual reconstruction of a physical metric from its genuine smooth chart
pullback. The SAME metric is recovered by the actual inverse chart; no
coordinate covariance or metric reconstruction certificate is supplied.
Reuse: accepted SmoothSourceChartMetricTransition pullback composition/germ/id
proofs and CompactKernelLocalMetricPullback actual derivative and SPD results.
Pinned OpenAICalderon coordinate tensor algebra BSD-3-Clause and Mathlib
Apache-2.0 attributions are retained. Assembly: Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set Filter CalderonN
open scoped ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local notation "Y" => X (m+1)

theorem pullbackMetric_chart_inverse_point
    (e : OpenPartialHomeomorph Y Y)
    (he : ContDiffOn ℝ ∞ e e.source)
    (hi : ContDiffOn ℝ ∞ e.symm e.target)
    (g : MetricField (m+1)) {z : Y} (hz : z ∈ e.target) :
    pullbackMetric (pullbackMetric g e) e.symm z = g z := by
  have hdi := (hi.contDiffAt (e.open_target.mem_nhds hz)).differentiableAt (by simp)
  have hd := (he.contDiffAt (e.open_source.mem_nhds (e.symm.map_source hz))).differentiableAt
    (by simp)
  have hGerm : (e ∘ e.symm) =ᶠ[𝓝 z] id := by
    filter_upwards [e.open_target.mem_nhds hz] with x hx
    exact e.right_inv hx
  exact (pullbackMetric_comp_point g hdi hd).symm.trans
    ((pullbackMetric_congr_germ g hGerm).trans (pullbackMetric_id_point g z))

theorem smoothMetric_of_actual_chart_pullback
    (e : OpenPartialHomeomorph Y Y)
    (he : ContDiffOn ℝ ∞ e e.source)
    (hi : ContDiffOn ℝ ∞ e.symm e.target)
    (g : MetricField (m+1))
    (hg : SmoothMetric e.source (pullbackMetric g e)) :
    SmoothMetric e.target g := by
  have hPull : SmoothMetric e.target
      (pullbackMetric (pullbackMetric g e) e.symm) := by
    apply smoothMetric_pullbackMetric_of_contDiffOn e.open_target hg hi
      (fun z hz => e.symm.map_source hz)
    intro z hz
    exact coordinateJacobian_det_ne_zero
      (fderiv_bijective_of_smooth_local_chart hi he hz)
  have hEq : EqOn (pullbackMetric (pullbackMetric g e) e.symm) g e.target :=
    fun z hz => pullbackMetric_chart_inverse_point e he hi g hz
  refine ⟨?_,?_⟩
  · intro i j
    exact (hPull.1 i j).congr (fun z hz =>
      (congrArg (fun M : Mat (m+1) => M i j) (hEq hz)).symm)
  · intro z hz
    rw [← hEq hz]
    exact hPull.2 z hz

end WeightedCalderon.GreenSource
