module
public import NormalLogMetricFamily
import Mathlib.Tactic

/-! True zero and first vertical jets of the parameter-dependent normal
coefficient family. The cancellations use actual normal coordinates and metric
compatibility, not a supplied Taylor cap. Canonical smooth orthonormal frames
are selected by the pinned smoothMetricFrame construction (OpenAICalderon,
BSD-3-Clause). New assembly: Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set Filter CalderonN
open scoped ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ} [NeZero n]

theorem normalLogMetricFamily_zero
    {Y Ω : Set (X n)} {g : MetricField n} {expMap : X n × X n → X n}
    {R : X n → ℝ} (hN : NormalCoordinates Y Ω g expMap R)
    {q : X n} (hq : q ∈ Y) (e : Frame n)
    (he : ∀ i j, metricPair g q (e q i) (e q j) = if i = j then 1 else 0) :
    normalLogMetricFamily g e expMap (q,0) = 1 := by
  have hs := normalLogMetricFamily_scaling g e expMap q (0 : X n) 0
  simpa only [zero_smul] using hs.trans (hN.framedNormalMetric_zero hq e he 0)

theorem normalLogCoefficientFamily_zero
    {Y Ω : Set (X n)} {g : MetricField n} {expMap : X n × X n → X n}
    {R : X n → ℝ} (hN : NormalCoordinates Y Ω g expMap R)
    {q : X n} (hq : q ∈ Y) (e : Frame n)
    (he : ∀ i j, metricPair g q (e q i) (e q j) = if i = j then 1 else 0)
    (i j : I n) : normalLogCoefficientFamily g e expMap (q,0) i j =
      if i = j then 1 else 0 := by
  simp only [normalLogCoefficientFamily, normalLogMetricFamily_zero hN hq e he,
    Matrix.det_one, Real.sqrt_one, inv_one, one_mul, Matrix.one_apply]

theorem isOpen_normalLogMetricFamily_positive
    (g : MetricField n) (hg : ∀ i j, ContDiff ℝ ∞ (fun x => g x i j))
    (e : Frame n) (he : ∀ i, ContDiff ℝ ∞ (fun q => e q i))
    (expMap : X n × X n → X n) (hExp : ContDiff ℝ ∞ expMap) :
    IsOpen {p | 0 < (normalLogMetricFamily g e expMap p).det} := by
  have hM (i j : I n) : ContDiffOn ℝ ∞
      (fun p => normalLogMetricFamily g e expMap p i j) univ :=
    (contDiff_normalLogMetricFamily_entries g hg e he expMap hExp i j).contDiffOn
  have hdet : Continuous (fun p => (normalLogMetricFamily g e expMap p).det) :=
    (contDiffOn_univ.mp (contDiffOn_det_of_entries hM)).continuous
  exact isOpen_lt continuous_const hdet

theorem normalLogCoefficientFamily_vertical_first_zero
    {Y Ω : Set (X n)} (hΩ : IsOpen Ω) {L : ℝ} {g : MetricField n}
    (hgE : Elliptic Ω L g) (hL : 0 < L)
    (hg : ∀ i j, ContDiff ℝ ∞ (fun x => g x i j))
    (e : Frame n) (he : ∀ i, ContDiff ℝ ∞ (fun q => e q i))
    {expMap : X n × X n → X n} (hExp : ContDiff ℝ ∞ expMap)
    {R : X n → ℝ} (hN : NormalCoordinates Y Ω g expMap R)
    {q : X n} (hq : q ∈ Y) (hqΩ : q ∈ Ω)
    (hframe : ∀ i j, metricPair g q (e q i) (e q j) = if i = j then 1 else 0)
    (z : X n) (i j : I n) :
    (fderiv ℝ (fun p => normalLogCoefficientFamily g e expMap p i j) (q,0)) (0,z) = 0 := by
  have hpos : (q,(0 : X n)) ∈ {p | 0 < (normalLogMetricFamily g e expMap p).det} := by
    simp only [mem_setOf_eq,normalLogMetricFamily_zero hN hq e hframe,Matrix.det_one]
    norm_num
  have hf := contDiffOn_normalLogCoefficientFamily g hg e he expMap hExp i j
  have hdiff := (hf.contDiffAt
    ((isOpen_normalLogMetricFamily_positive g hg e he expMap hExp).mem_nhds hpos)).differentiableAt
      (show (∞ : WithTop ℕ∞) ≠ 0 by simp)
  have hcurve : HasDerivAt (fun t : ℝ => (q,t • z)) ((0 : X n),z) 0 := by
    convert (hasDerivAt_const (0 : ℝ) q).prodMk ((hasDerivAt_id (0 : ℝ)).smul_const z) using 1 <;>
      simp only [Function.id_def,one_smul]
  have hpoint : HasFDerivAt (fun p => normalLogCoefficientFamily g e expMap p i j)
      (fderiv ℝ (fun p => normalLogCoefficientFamily g e expMap p i j) (q,0))
      (q,(0 : ℝ) • z) := by simpa only [zero_smul] using hdiff.hasFDerivAt
  have hc := hpoint.comp_hasDerivAt 0 hcurve
  have hz : HasDerivAt (fun t : ℝ => normalLogCoefficientFamily g e expMap (q,t • z) i j) 0 0 := by
    simpa only [normalLogCoefficientFamily_scaling] using
      normalLogDivergenceCoeff_first_zero hΩ hgE hL hN hq hqΩ e hframe z i j
  exact hc.unique hz

theorem normalLogCanonicalFrame_smooth
    (g : MetricField n) (hg : SmoothMetric univ g) (i : I n) :
    ContDiff ℝ ∞ (fun q => smoothMetricFrame (g q) i) :=
  contDiffOn_univ.mp (contDiffOn_smoothMetricFrame hg.1 hg.2 i)

theorem normalLogCanonicalFrame_orthonormal
    (g : MetricField n) (hg : SmoothMetric univ g) (q : X n) (i j : I n) :
    metricPair g q (smoothMetricFrame (g q) i) (smoothMetricFrame (g q) j) =
      if i = j then 1 else 0 := by
  simpa only [metricPair] using smoothMetricFrame_orthonormal (hg.2 q (mem_univ q)) i j

end WeightedCalderon.DistributionRegularity
