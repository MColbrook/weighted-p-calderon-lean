module
public import PhysicalMetricL2CoordinateEquivalence
public import PhysicalH1PullbackGradient
public import MetricVolumeL2Load
import Mathlib.Tactic
/-! ONE genuine metric-L2 coordinate equivalence preserves the
literal physical load against EVERY actual H1 state, with BOTH
products genuinely integrable. The Sobolev value identity is
transported to the metric measure by absolute continuity. Positive
compact density bounds and rough-L2 normalization are constructed
before ALL source/state pairs; no desired load covariance is given.
Codex AI; attributed true metric measure,
Lp isometry, Sobolev pullback and density normalizer reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open CalderonN SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.WeakChangeOfVariables
open WeightedCalderon.ConductivityMetric WeightedCalderon.PhysicalExterior
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal ContDiff Sobolev
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ} [NeZero n]

theorem exists_actual_metric_H1_load_coordinate_equiv
    (E : OpenPartialHomeomorph (X n) (X n))
    (hE : ContDiff ℝ 1 E) (hEi : ContDiff ℝ 1 E.symm)
    (hTarget : Bornology.IsBounded E.target)
    (g₁ g₂ : MetricField n)
    (hg₁ : SmoothMetric univ g₁) (hg₂ : SmoothMetric univ g₂)
    (hMetric : EqOn g₁ (pullbackMetric g₂ E) E.source) :
    ∃ T : Lp ℝ 2 (metricVolumeMeasure E.target g₂) ≃ₗᵢ[ℝ]
        Lp ℝ 2 (metricVolumeMeasure E.source g₁),
      (∀ f,(T f : X n→ℝ)=ᵐ[metricVolumeMeasure E.source g₁]
        (fun x => f (E x))) ∧
      (∀ f,(T.symm f : X n→ℝ)=ᵐ[metricVolumeMeasure E.target g₂]
        (fun y => f (E.symm y))) ∧
      ∀ (f : Lp ℝ 2 (metricVolumeMeasure E.target g₂))
        (u : H1SpaceOn n E.target),
        Integrable (fun x => T f x *
          baseRepresentative (boundedW1pPullbackCLM hE hEi hTarget u) x)
          (metricVolumeMeasure E.source g₁) ∧
        Integrable (fun y => f y*baseRepresentative u y)
          (metricVolumeMeasure E.target g₂) ∧
        (∫ x,T f x*baseRepresentative (boundedW1pPullbackCLM hE hEi hTarget u) x
          ∂metricVolumeMeasure E.source g₁)=
        ∫ y,f y*baseRepresentative u y ∂metricVolumeMeasure E.target g₂ := by
  have hg₁S : SmoothMetric E.source g₁ :=
    ⟨fun i j => (hg₁.1 i j).mono (subset_univ _),fun x _ => hg₁.2 x (mem_univ _)⟩
  have hg₂T : SmoothMetric E.target g₂ :=
    ⟨fun i j => (hg₂.1 i j).mono (subset_univ _),fun x _ => hg₂.2 x (mem_univ _)⟩
  obtain ⟨T,hT,hTi⟩ := exists_actual_metric_volume_L2_coordinate_equiv E hE hEi
    g₁ g₂ hg₁S hg₂T hMetric
  have hSourceBound := isBounded_source_of_isBounded_target hEi.continuous hTarget
  obtain ⟨_N₁,_hN₁,hPair₁⟩ := exists_metric_volume_L2_load_normalizer
    ⟨E.source,E.open_source⟩ hSourceBound g₁ hg₁
  obtain ⟨_N₂,_hN₂,hPair₂⟩ := exists_metric_volume_L2_load_normalizer
    ⟨E.target,E.open_target⟩ hTarget g₂ hg₂
  refine ⟨T,hT,hTi,?_⟩
  intro f u
  have hInt₁ := (hPair₁ (T f)
    (wkpBaseCoordinateCLM (boundedW1pPullbackCLM hE hEi hTarget u))).1
  have hInt₂ := (hPair₂ f (wkpBaseCoordinateCLM u)).1
  have hBase :
      baseRepresentative (boundedW1pPullbackCLM hE hEi hTarget u)
        =ᵐ[metricVolumeMeasure E.source g₁]
      (fun x => baseRepresentative u (E x)) :=
    (withDensity_absolutelyContinuous (volume.restrict E.source)
      (fun x => ENNReal.ofReal (chartVolume g₁ x))).ae_eq
        (boundedW1pPullbackCLM_base_ae hE hEi hTarget u)
  have hEq : (fun x => T f x *
      baseRepresentative (boundedW1pPullbackCLM hE hEi hTarget u) x)
        =ᵐ[metricVolumeMeasure E.source g₁]
      (fun x => f (E x)*baseRepresentative u (E x)) := by
    filter_upwards [hT f,hBase] with x hf hu
    rw [hf,hu]
  exact ⟨hInt₁,hInt₂,(integral_congr_ae hEq).trans
    (actual_metric_volume_integral_local_pullback E hE.contDiffOn
      g₁ g₂ hg₁S hg₂T hMetric (fun y => f y*baseRepresentative u y))⟩

end WeightedCalderon.GreenSource
