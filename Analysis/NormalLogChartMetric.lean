module
public import NormalLogChartGeometry
public import Proof.CalderonN.MetricPullback
import Mathlib.Tactic

/-! Exact normal metric equals the actual Jacobian pullback metric.
The coordinate identity and smooth positive metric on the genuine chart room
are derived, so later measure/Laplacian transport need no covariance input.
New assembly: Codex AI; OpenAICalderon BSD-3-Clause actual
metric pullback and Mathlib Apache-2.0 derivative/matrix calculus reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set Filter Metric CalderonN
open scoped ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ} [NeZero n] [Nontrivial (Fin n)]

theorem normalLogChartMap_axis_derivative
    (e : Frame n) (expMap : X n × X n → X n)
    (hExp : ContDiff ℝ ∞ expMap) (q z : X n) (i : I n) :
    (fderiv ℝ (normalLogChartMap e expMap q) z) (axis i) =
      (fderiv ℝ expMap (q,frameVector e q z)) (0,e q i) := by
  rw [(hasFDerivAt_normalLogChartMap e expMap hExp q z).fderiv]
  simp only [ContinuousLinearMap.comp_apply,frameVectorLinear_apply,frameVector_axis,
    normalVerticalJacobian,ContinuousLinearMap.inr_apply]

theorem normalLogMetricFamily_eq_pullbackMetric
    (g : MetricField n) (e : Frame n) (expMap : X n × X n → X n)
    (hExp : ContDiff ℝ ∞ expMap) (q z : X n) :
    normalLogMetricFamily g e expMap (q,z) =
      pullbackMetric g (normalLogChartMap e expMap q) z := by
  have hJ (i j : I n) : coordinateJacobian (normalLogChartMap e expMap q) z i j =
      ((fderiv ℝ expMap (q,frameVector e q z)) (0,e q j)) i := by
    simp only [coordinateJacobian,coordinateMatrix_apply]
    exact congrArg (fun v : X n => v i) (normalLogChartMap_axis_derivative e expMap hExp q z j)
  symm
  ext i j
  simp only [pullbackMetric,Matrix.mul_apply,Matrix.transpose_apply,hJ,Finset.sum_mul]
  rw [Finset.sum_comm]
  unfold normalLogMetricFamily framedNormalMetric normalPullbackMetricPair metricPair
  simp only [one_smul,normalLogChartMap]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  ring

theorem smoothMetric_normalLogMetricFamily_on_ball
    {Y Ω : Set (X n)} {g : MetricField n} (hg : SmoothMetric Ω g) {R : ℝ}
    {expMap : X n × X n → X n} (hExp : ContDiff ℝ ∞ expMap)
    (hN : NormalCoordinates Y Ω g expMap (fun _ => R))
    (e : Frame n) {q : X n} (hq : q ∈ Y)
    (hframe : ∀ i j,metricPair g q (e q i) (e q j) = if i = j then 1 else 0) :
    SmoothMetric (ball (0 : X n) R) (fun z => normalLogMetricFamily g e expMap (q,z)) := by
  have hF := contDiff_normalLogChartMap e expMap hExp q
  have hMap := normalLogChartMap_mapsTo hN e hq hframe
  have hJ (z : X n) (hz : z ∈ ball (0 : X n) R) :
      (coordinateJacobian (normalLogChartMap e expMap q) z).det ≠ 0 :=
    coordinateJacobian_det_ne_zero (normalLogChartMap_fderiv_bijective hExp hN e hq hframe z hz)
  have hPull := smoothMetric_pullbackMetric hg hF hMap hJ
  have hEq : (fun z => normalLogMetricFamily g e expMap (q,z)) =
      pullbackMetric g (normalLogChartMap e expMap q) := by
    funext z
    exact normalLogMetricFamily_eq_pullbackMetric g e expMap hExp q z
  rw [hEq]
  exact hPull

end WeightedCalderon.DistributionRegularity
