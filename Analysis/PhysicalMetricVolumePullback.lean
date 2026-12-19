module
public import PhysicalLocalDiffeomorphismEnergy
public import ConductivityMetricVolume
import Mathlib.Tactic
/-! Literal metric-volume change of variables through a genuine
physical local diffeomorphism. Both actual density factors and the
true absolute Jacobian are retained. The integral identity is paired
with an actual integrability equivalence; total Bochner integral
equalities do not substitute for it.
Codex AI; attributed actual metric volume,
OpenAICalderon pullback determinant and Mathlib Jacobian theorems reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open CalderonN WeightedCalderon.ConductivityMetric
open MeasureTheory Set Filter
open scoped ContDiff Matrix
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ} [NeZero n]

theorem actual_metric_volume_density_of_pullback
    (E : OpenPartialHomeomorph (X n) (X n)) (g₁ g₂ : MetricField n)
    (hMetric : EqOn g₁ (pullbackMetric g₂ E) E.source) :
    ∀ x∈E.source,chartVolume g₁ x=
      |(fderiv ℝ E x).det| * chartVolume g₂ (E x) := by
  intro x hx
  have hEq : chartVolume g₁ x=chartVolume (pullbackMetric g₂ E) x :=
    congrArg (fun A : Mat n => Real.sqrt A.det) (hMetric hx)
  exact hEq.trans (by
    simpa only [coordinateJacobian,coordinateMatrix_det_eq,ContinuousLinearMap.det]
      using chartVolume_pullbackMetric g₂ E x)

theorem actual_metric_volume_integral_local_pullback
    (E : OpenPartialHomeomorph (X n) (X n))
    (hE : ContDiffOn ℝ 1 E E.source)
    (g₁ g₂ : MetricField n)
    (hg₁ : SmoothMetric E.source g₁) (hg₂ : SmoothMetric E.target g₂)
    (hMetric : EqOn g₁ (pullbackMetric g₂ E) E.source) (f : X n→ℝ) :
    (∫ x,f (E x) ∂metricVolumeMeasure E.source g₁)=
      ∫ y,f y ∂metricVolumeMeasure E.target g₂ := by
  rw [integral_metricVolume E.open_source g₁ hg₁,
    integral_metricVolume E.open_target g₂ hg₂]
  have hChange := integral_target_eq_integral_abs_det_fderiv_smul volume
    (fun x hx => ((hE.contDiffAt (E.open_source.mem_nhds hx)).differentiableAt
      (by norm_num)).hasFDerivAt) (fun y => chartVolume g₂ y*f y)
  rw [hChange]
  apply setIntegral_congr_fun E.open_source.measurableSet
  intro x hx
  dsimp only
  rw [actual_metric_volume_density_of_pullback E g₁ g₂ hMetric x hx]
  simp only [smul_eq_mul]
  ring

theorem actual_metric_volume_integrable_local_pullback_iff
    (E : OpenPartialHomeomorph (X n) (X n))
    (hE : ContDiffOn ℝ 1 E E.source)
    (g₁ g₂ : MetricField n)
    (hg₁ : SmoothMetric E.source g₁) (hg₂ : SmoothMetric E.target g₂)
    (hMetric : EqOn g₁ (pullbackMetric g₂ E) E.source) (f : X n→ℝ) :
    Integrable (fun x => f (E x)) (metricVolumeMeasure E.source g₁) ↔
      Integrable f (metricVolumeMeasure E.target g₂) := by
  rw [integrable_metricVolume_iff E.open_source g₁ hg₁,
    integrable_metricVolume_iff E.open_target g₂ hg₂]
  have hChange := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
    E.open_source.measurableSet
    (fun x hx => ((hE.contDiffAt (E.open_source.mem_nhds hx)).differentiableAt
      (by norm_num)).hasFDerivAt.hasFDerivWithinAt) E.injOn
      (fun y => chartVolume g₂ y*f y)
  rw [E.image_source_eq_target] at hChange
  have hEq :
      (fun x => |(fderiv ℝ E x).det| • (chartVolume g₂ (E x)*f (E x)))
        =ᵐ[volume.restrict E.source]
      (fun x => chartVolume g₁ x*f (E x)) := by
    filter_upwards [ae_restrict_mem E.open_source.measurableSet] with x hx
    rw [actual_metric_volume_density_of_pullback E g₁ g₂ hMetric x hx]
    simp only [smul_eq_mul]
    ring
  exact (integrable_congr hEq).symm.trans hChange.symm

end WeightedCalderon.GreenSource
