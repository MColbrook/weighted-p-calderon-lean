module

public import CompactKernelLocalMetricPullback
public import Proof.CalderonPatch.ChartDensity

/-! Exact Riemannian volume transport through genuine smooth local charts.
The density/Jacobian equality is proved by the pinned OpenAICalderon
ChartDensity change-of-variables theorem (BSD-3-Clause). Both map directions
and actual integrability/integral transport are derived here; no volume-map,
Jacobian-bound or inverse-integrability certificate is an assumption.
Author of the new Euclidean assembly: Codex AI primary Codex AI. -/

@[expose] public section
noncomputable section
namespace WeightedCalderon.GreenSource

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {m : ℕ}
local notation "Y" => CalderonN.X (m+1)

theorem aemeasurable_chart_metricVolume
    (e : OpenPartialHomeomorph Y Y) (g : CalderonN.MetricField (m+1)) :
    AEMeasurable (e : Y → Y) (CalderonN.chartVolumeMeasure e.source g) :=
  (e.continuousOn.aemeasurable e.open_source.measurableSet).mono_ac
    (withDensity_absolutelyContinuous _ _)

theorem aemeasurable_chart_inverse_metricVolume
    (e : OpenPartialHomeomorph Y Y) (g : CalderonN.MetricField (m+1)) :
    AEMeasurable (e.symm : Y → Y)
      (CalderonN.chartVolumeMeasure e.target (CalderonN.pullbackMetric g e.symm)) :=
  (e.symm.continuousOn.aemeasurable e.open_target.measurableSet).mono_ac
    (withDensity_absolutelyContinuous _ _)

theorem metricChart_inverse_volume_map
    (e : OpenPartialHomeomorph Y Y)
    (hes : ContDiffOn ℝ ∞ e.symm e.target)
    (g : CalderonN.MetricField (m+1)) :
    (CalderonN.chartVolumeMeasure e.target (CalderonN.pullbackMetric g e.symm)).map e.symm =
      CalderonN.chartVolumeMeasure e.source g := by
  exact CalderonPatch.map_chartVolumeMeasure e.symm hes
    (CalderonN.pullbackMetric g e.symm) g (fun x hx => rfl)

theorem metricChart_forward_volume_map
    (e : OpenPartialHomeomorph Y Y)
    (hes : ContDiffOn ℝ ∞ e.symm e.target)
    (g : CalderonN.MetricField (m+1)) :
    (CalderonN.chartVolumeMeasure e.source g).map e =
      CalderonN.chartVolumeMeasure e.target (CalderonN.pullbackMetric g e.symm) := by
  let μ := CalderonN.chartVolumeMeasure e.source g
  let ν := CalderonN.chartVolumeMeasure e.target (CalderonN.pullbackMetric g e.symm)
  have hmap : ν.map e.symm = μ := metricChart_inverse_volume_map e hes g
  have he := aemeasurable_chart_metricVolume e g
  have hi := aemeasurable_chart_inverse_metricVolume e g
  have he' : AEMeasurable (e : Y → Y) (ν.map e.symm) := hmap.symm ▸ he
  have hAE : ∀ᵐ y ∂ν, y ∈ e.target :=
    (withDensity_absolutelyContinuous _ _).ae_le
      (ae_restrict_mem e.open_target.measurableSet)
  calc
    μ.map e = (ν.map e.symm).map e := congrArg (fun ρ : Measure Y => ρ.map e) hmap.symm
    _ = ν.map ((e : Y → Y) ∘ e.symm) :=
      AEMeasurable.map_map_of_aemeasurable he' hi
    _ = ν.map id := Measure.map_congr (hAE.mono fun y hy => e.right_inv hy)
    _ = ν := Measure.map_id

theorem integrable_comp_smooth_chart_inverse_metricVolume
    (e : OpenPartialHomeomorph Y Y)
    (hes : ContDiffOn ℝ ∞ e.symm e.target)
    (g : CalderonN.MetricField (m+1)) {f : Y → ℝ}
    (hf : Integrable f (CalderonN.chartVolumeMeasure e.source g)) :
    Integrable (f ∘ e.symm)
      (CalderonN.chartVolumeMeasure e.target (CalderonN.pullbackMetric g e.symm)) := by
  have hmap := metricChart_inverse_volume_map e hes g
  have hf' : Integrable f
      ((CalderonN.chartVolumeMeasure e.target (CalderonN.pullbackMetric g e.symm)).map e.symm) :=
    hmap.symm ▸ hf
  exact hf'.comp_aemeasurable (aemeasurable_chart_inverse_metricVolume e g)

theorem integral_comp_smooth_chart_inverse_metricVolume
    (e : OpenPartialHomeomorph Y Y)
    (hes : ContDiffOn ℝ ∞ e.symm e.target)
    (g : CalderonN.MetricField (m+1)) {f : Y → ℝ}
    (hf : Integrable f (CalderonN.chartVolumeMeasure e.source g)) :
    (∫ y, f (e.symm y)
      ∂CalderonN.chartVolumeMeasure e.target (CalderonN.pullbackMetric g e.symm)) =
      ∫ x, f x ∂CalderonN.chartVolumeMeasure e.source g := by
  have hmap := metricChart_inverse_volume_map e hes g
  have hf' : Integrable f
      ((CalderonN.chartVolumeMeasure e.target (CalderonN.pullbackMetric g e.symm)).map e.symm) :=
    hmap.symm ▸ hf
  rw [← hmap]
  exact (integral_map (aemeasurable_chart_inverse_metricVolume e g)
    hf'.aestronglyMeasurable).symm

end WeightedCalderon.GreenSource
end
