module
public import NormalLogNormalJets
public import Proof.CalderonN.NormalInverse
public import Proof.CalderonN.NormalizedVelocityAtZero
public import Proof.CalderonN.NormalCenterBoundaryChainRule
import Mathlib.Tactic

/-! Genuine smooth normal coordinate charts from the same normal map and
orthonormal frame used in the planar parametrix. Injectivity, inverse and
differential bijectivity are constructed from actual normal geometry.
No chart, inverse or covariance certificate is assumed.
New assembly: Codex AI; OpenAICalderon BSD-3-Clause and
Mathlib Apache-2.0 inverse-function calculus are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set Filter Metric CalderonN
open scoped ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ} [NeZero n] [Nontrivial (Fin n)]

def normalLogChartMap (e : Frame n) (expMap : X n × X n → X n) (q z : X n) : X n :=
  expMap (q,frameVector e q z)

theorem contDiff_normalLogChartMap
    (e : Frame n) (expMap : X n × X n → X n)
    (hExp : ContDiff ℝ ∞ expMap) (q : X n) :
    ContDiff ℝ ∞ (normalLogChartMap e expMap q) := by
  have h : ContDiff ℝ ∞ (fun z : X n => expMap (q,frameVectorLinear e q z)) :=
    hExp.comp ((contDiff_const (c := q)).prodMk (frameVectorLinear e q).contDiff)
  simpa only [normalLogChartMap,Function.comp_def,frameVectorLinear_apply] using! h

theorem hasFDerivAt_normalLogChartMap
    (e : Frame n) (expMap : X n × X n → X n)
    (hExp : ContDiff ℝ ∞ expMap) (q z : X n) :
    HasFDerivAt (normalLogChartMap e expMap q)
      ((normalVerticalJacobian expMap q (frameVector e q z)).comp (frameVectorLinear e q)) z := by
  have hE := (hExp.differentiable (by simp) (q,frameVector e q z)).hasFDerivAt
  have hslice : HasFDerivAt (fun v : X n => expMap (q,v))
      (normalVerticalJacobian expMap q (frameVector e q z)) (frameVector e q z) := by
    exact hE.comp _ (hasFDerivAt_prodMk_right q (frameVector e q z))
  have hL : HasFDerivAt (frameVector e q) (frameVectorLinear e q) z := by
    have hfun : frameVector e q = (frameVectorLinear e q : X n → X n) := by
      funext w
      exact (frameVectorLinear_apply e q w).symm
    rw [hfun]
    exact (frameVectorLinear e q).hasFDerivAt
  have h := hslice.comp z hL
  simpa only [normalLogChartMap,Function.comp_def,frameVectorLinear_apply] using! h

theorem normalLogChart_velocity_mem_disk
    (g : MetricField n) (e : Frame n) (q z : X n) (R : ℝ)
    (hframe : ∀ i j,metricPair g q (e q i) (e q j) = if i = j then 1 else 0)
    (hz : z ∈ Metric.ball (0 : X n) R) : frameVector e q z ∈ disk g q R := by
  change metricPair g q (frameVector e q z) (frameVector e q z) ≤ R ^ 2
  rw [metricPair_frameVector_self g e q z hframe]
  exact pow_le_pow_left₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz).le 2

theorem normalLogChartMap_injOn_ball
    {Y Ω : Set (X n)} {g : MetricField n} {R : ℝ}
    {expMap : X n × X n → X n} (hN : NormalCoordinates Y Ω g expMap (fun _ => R))
    (e : Frame n) {q : X n} (hq : q ∈ Y)
    (hframe : ∀ i j,metricPair g q (e q i) (e q j) = if i = j then 1 else 0) :
    InjOn (normalLogChartMap e expMap q) (Metric.ball (0 : X n) R) := by
  intro z hz w hw hzw
  exact (bijective_frameVector g e q hframe).1
    ((hN.2 q hq).2.1
      (normalLogChart_velocity_mem_disk g e q z R hframe hz)
      (normalLogChart_velocity_mem_disk g e q w R hframe hw) hzw)

theorem normalLogChartMap_mapsTo
    {Y Ω : Set (X n)} {g : MetricField n} {R : ℝ}
    {expMap : X n × X n → X n} (hN : NormalCoordinates Y Ω g expMap (fun _ => R))
    (e : Frame n) {q : X n} (hq : q ∈ Y)
    (hframe : ∀ i j,metricPair g q (e q i) (e q j) = if i = j then 1 else 0) :
    MapsTo (normalLogChartMap e expMap q) (Metric.ball (0 : X n) R) Ω := by
  intro z hz
  exact ((hN.2 q hq).2.2 (frameVector e q z)
    (normalLogChart_velocity_mem_disk g e q z R hframe hz)).1

theorem normalLogChartMap_fderiv_bijective
    {Y Ω : Set (X n)} {g : MetricField n} {R : ℝ}
    {expMap : X n × X n → X n} (hExp : ContDiff ℝ ∞ expMap)
    (hN : NormalCoordinates Y Ω g expMap (fun _ => R))
    (e : Frame n) {q : X n} (hq : q ∈ Y)
    (hframe : ∀ i j,metricPair g q (e q i) (e q j) = if i = j then 1 else 0)
    (z : X n) (hz : z ∈ Metric.ball (0 : X n) R) :
    Function.Bijective (fderiv ℝ (normalLogChartMap e expMap q) z) := by
  rw [(hasFDerivAt_normalLogChartMap e expMap hExp q z).fderiv]
  have hJ := hN.normalVerticalJacobian_isInvertible hq (frameVector e q z)
    (normalLogChart_velocity_mem_disk g e q z R hframe hz)
  have hL : Function.Bijective (frameVectorLinear e q) := by
    rw [show (frameVectorLinear e q : X n → X n) = frameVector e q from
      funext (frameVectorLinear_apply e q)]
    exact bijective_frameVector g e q hframe
  exact hJ.bijective.comp hL

theorem exists_normalLog_smooth_chart
    {Y Ω : Set (X n)} {g : MetricField n} {R : ℝ}
    {expMap : X n × X n → X n} (hExp : ContDiff ℝ ∞ expMap)
    (hN : NormalCoordinates Y Ω g expMap (fun _ => R))
    (e : Frame n) {q : X n} (hq : q ∈ Y)
    (hframe : ∀ i j,metricPair g q (e q i) (e q j) = if i = j then 1 else 0) :
    ∃ c : OpenPartialHomeomorph (X n) (X n),
      c.source = Metric.ball (0 : X n) R ∧
      c.target = normalLogChartMap e expMap q '' Metric.ball (0 : X n) R ∧
      (c : X n → X n) = normalLogChartMap e expMap q ∧
      ContDiffOn ℝ ∞ c c.source ∧ ContDiffOn ℝ ∞ c.symm c.target ∧
      c 0 = q ∧ c.target ⊆ Ω := by
  let F := normalLogChartMap e expMap q
  have hF := contDiff_normalLogChartMap e expMap hExp q
  have hInj := normalLogChartMap_injOn_ball hN e hq hframe
  have hBij := normalLogChartMap_fderiv_bijective hExp hN e hq hframe
  obtain ⟨hOpen,v,hv,hLeft,hMaps,hRight⟩ := exists_smooth_inverse_on_image
    Metric.isOpen_ball hF.contDiffOn hInj hBij
  let c : OpenPartialHomeomorph (X n) (X n) := {
    toPartialEquiv := {
      toFun := F
      invFun := v
      source := Metric.ball (0 : X n) R
      target := F '' Metric.ball (0 : X n) R
      map_source' := fun z hz => ⟨z,hz,rfl⟩
      map_target' := hMaps
      left_inv' := hLeft
      right_inv' := hRight }
    continuousOn_toFun := hF.continuous.continuousOn
    continuousOn_invFun := hv.continuousOn
    open_source := Metric.isOpen_ball
    open_target := hOpen }
  refine ⟨c,rfl,rfl,rfl,hF.contDiffOn,hv,?_,?_⟩
  · change expMap (q,frameVector e q 0) = q
    simpa [frameVector] using hN.exp_zero hq
  · rintro x ⟨z,hz,rfl⟩
    exact normalLogChartMap_mapsTo hN e hq hframe hz

end WeightedCalderon.DistributionRegularity
