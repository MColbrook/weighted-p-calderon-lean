module
public import PhysicalMetricVolumePullback
import Mathlib.Tactic
/-! The actual metric-density Jacobian law preserves the ENTIRE
metric measure, not merely selected scalar integrals. The full
nonnegative change of variables includes nonintegrable functions.
This gives genuine measure-preserving physical coordinate maps for
rough metric-L2 forcing. Codex AI; attributed
metric density law and Mathlib with-density/Jacobian theorems reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open CalderonN WeightedCalderon.ConductivityMetric
open MeasureTheory Set Filter
open scoped ENNReal ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ} [NeZero n]

theorem actual_metric_volume_lintegral_local_pullback
    (E : OpenPartialHomeomorph (X n) (X n))
    (hE : ContDiffOn ℝ 1 E E.source)
    (g₁ g₂ : MetricField n)
    (hg₁ : SmoothMetric E.source g₁) (hg₂ : SmoothMetric E.target g₂)
    (hMetric : EqOn g₁ (pullbackMetric g₂ E) E.source) (f : X n→ℝ≥0∞) :
    (∫⁻ x,f (E x) ∂metricVolumeMeasure E.source g₁)=
      ∫⁻ y,f y ∂metricVolumeMeasure E.target g₂ := by
  have hρ₁ := (chartVolume_aemeasurable E.open_source g₁ hg₁).ennreal_ofReal
  have hρ₂ := (chartVolume_aemeasurable E.open_target g₂ hg₂).ennreal_ofReal
  have hs := lintegral_withDensity_eq_lintegral_mul_non_measurable₀
    (volume.restrict E.source) hρ₁
    (Filter.Eventually.of_forall (fun x => ENNReal.ofReal_lt_top)) (fun x => f (E x))
  have ht := lintegral_withDensity_eq_lintegral_mul_non_measurable₀
    (volume.restrict E.target) hρ₂
    (Filter.Eventually.of_forall (fun x => ENNReal.ofReal_lt_top)) f
  unfold metricVolumeMeasure
  rw [hs,ht]
  have hChange := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
    E.open_source.measurableSet
    (fun x hx => ((hE.contDiffAt (E.open_source.mem_nhds hx)).differentiableAt
      (by norm_num)).hasFDerivAt.hasFDerivWithinAt) E.injOn
      (fun y => ENNReal.ofReal (chartVolume g₂ y)*f y)
  rw [E.image_source_eq_target] at hChange
  change (∫⁻ x in E.source,ENNReal.ofReal (chartVolume g₁ x)*f (E x))=
    ∫⁻ y in E.target,ENNReal.ofReal (chartVolume g₂ y)*f y
  rw [hChange]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem E.open_source.measurableSet] with x hx
  rw [actual_metric_volume_density_of_pullback E g₁ g₂ hMetric x hx,
    ENNReal.ofReal_mul (abs_nonneg _),mul_assoc]

theorem actual_physical_map_preserves_metric_volume
    (E : OpenPartialHomeomorph (X n) (X n)) (hE : ContDiff ℝ 1 E)
    (g₁ g₂ : MetricField n)
    (hg₁ : SmoothMetric E.source g₁) (hg₂ : SmoothMetric E.target g₂)
    (hMetric : EqOn g₁ (pullbackMetric g₂ E) E.source) :
    MeasurePreserving E (metricVolumeMeasure E.source g₁)
      (metricVolumeMeasure E.target g₂) := by
  have hMeas := hE.continuous.measurable
  refine ⟨hMeas,?_⟩
  apply Measure.ext
  intro S hS
  rw [Measure.map_apply hMeas hS]
  have h := actual_metric_volume_lintegral_local_pullback
    E hE.contDiffOn g₁ g₂ hg₁ hg₂ hMetric
      (S.indicator (fun _ : X n => (1 : ℝ≥0∞)))
  have hFun : (fun x => S.indicator (fun _ : X n => (1 : ℝ≥0∞)) (E x))=
      (E ⁻¹' S).indicator (fun _ : X n => (1 : ℝ≥0∞)) := by
    funext x
    by_cases hx : E x∈S <;> simp [Set.indicator,hx]
  rw [hFun] at h
  have hs₁ : (∫⁻ x,(E ⁻¹' S).indicator (fun _ : X n => (1 : ℝ≥0∞)) x
      ∂metricVolumeMeasure E.source g₁)=
      (metricVolumeMeasure E.source g₁) (E ⁻¹' S) :=
    lintegral_indicator_one (hS.preimage hMeas)
  have hs₂ : (∫⁻ y,S.indicator (fun _ : X n => (1 : ℝ≥0∞)) y
      ∂metricVolumeMeasure E.target g₂)=
      (metricVolumeMeasure E.target g₂) S := lintegral_indicator_one hS
  exact hs₁.symm.trans (h.trans hs₂)

end WeightedCalderon.GreenSource
