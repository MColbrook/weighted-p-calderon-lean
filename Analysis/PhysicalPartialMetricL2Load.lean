module
public import PhysicalMetricH1LoadCoordinateEquivalence
public import ExteriorPhysicalL2Source
import Mathlib.Tactic
/-! Genuine metric-L2 loads become the actual StrongDual loads of
the whole partial-H1 spaces. ONE isometric source transform and BOTH
metric-density normalizers are constructed before ALL forces.
Their exact functional covariance follows from the actual physical
H1 load integral; no transformed-load certificate is supplied.
Codex AI; attributed metric L2/H1 transport,
rough load normalization and literal exterior L2 pairing reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open CalderonN SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.WeakChangeOfVariables
open WeightedCalderon.ConductivityMetric WeightedCalderon.GreenSource
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal ContDiff Sobolev
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} [NeZero (m+1)]

theorem exists_actual_partial_metric_L2_dual_load_equivalence
    (E : OpenPartialHomeomorph (X (m+1)) (X (m+1)))
    (hE : ContDiff ℝ 1 E) (hEi : ContDiff ℝ 1 E.symm)
    (hTarget : Bornology.IsBounded E.target)
    [Boundary.C1ExtensionAtlas (m+1) E.source]
    [Boundary.C1ExtensionAtlas (m+1) E.target]
    (S₁ S₂ : Set (X (m+1)))
    (J : partialDirichletH1 ⟨E.target,E.open_target⟩ S₂ ≃L[ℝ]
      partialDirichletH1 ⟨E.source,E.open_source⟩ S₁)
    (hJ : ∀ u,(J u : H1SpaceOn (m+1) E.source)=
      boundedW1pPullbackCLM hE hEi hTarget u.val)
    (g₁ g₂ : MetricField (m+1))
    (hg₁ : SmoothMetric univ g₁) (hg₂ : SmoothMetric univ g₂)
    (hMetric : EqOn g₁ (pullbackMetric g₂ E) E.source) :
    ∃ (T : Lp ℝ 2 (metricVolumeMeasure E.target g₂) ≃ₗᵢ[ℝ]
          Lp ℝ 2 (metricVolumeMeasure E.source g₁))
      (N₁ : Lp ℝ 2 (metricVolumeMeasure E.source g₁) →L[ℝ] DerivLp (m+1) 2 E.source)
      (N₂ : Lp ℝ 2 (metricVolumeMeasure E.target g₂) →L[ℝ] DerivLp (m+1) 2 E.target),
      (∀ f,(T f : X (m+1)→ℝ)=ᵐ[metricVolumeMeasure E.source g₁]
        (fun x => f (E x))) ∧
      (∀ f,(T.symm f : X (m+1)→ℝ)=ᵐ[metricVolumeMeasure E.target g₂]
        (fun y => f (E.symm y))) ∧
      (∀ f,(N₁ f : X (m+1)→ℝ)
        =ᵐ[SobolevSpace.domainMeasure (m+1) E.source]
          (fun x => chartVolume g₁ x*f x)) ∧
      (∀ f,(N₂ f : X (m+1)→ℝ)
        =ᵐ[SobolevSpace.domainMeasure (m+1) E.target]
          (fun x => chartVolume g₂ x*f x)) ∧
      ∀ f : Lp ℝ 2 (metricVolumeMeasure E.target g₂),
        (exteriorL2Load ⟨E.source,E.open_source⟩ S₁ (N₁ (T f))).comp
          J.toContinuousLinearMap=
        exteriorL2Load ⟨E.target,E.open_target⟩ S₂ (N₂ f) := by
  obtain ⟨T,hT,hTi,hLoad⟩ := exists_actual_metric_H1_load_coordinate_equiv
    E hE hEi hTarget g₁ g₂ hg₁ hg₂ hMetric
  have hSourceBound := isBounded_source_of_isBounded_target hEi.continuous hTarget
  obtain ⟨N₁,hN₁,hPair₁⟩ := exists_metric_volume_L2_load_normalizer
    ⟨E.source,E.open_source⟩ hSourceBound g₁ hg₁
  obtain ⟨N₂,hN₂,hPair₂⟩ := exists_metric_volume_L2_load_normalizer
    ⟨E.target,E.open_target⟩ hTarget g₂ hg₂
  refine ⟨T,N₁,N₂,hT,hTi,hN₁,hN₂,?_⟩
  intro f
  ext u
  rw [ContinuousLinearMap.comp_apply,exteriorL2Load_apply,exteriorL2Load_apply]
  have h₁ := (hPair₁ (T f) (exteriorBaseCLM ⟨E.source,E.open_source⟩ S₁ (J u))).2
  have h₂ := (hPair₂ f (exteriorBaseCLM ⟨E.target,E.open_target⟩ S₂ u)).2
  refine h₁.trans (Eq.trans ?_ h₂.symm)
  change (∫ x,T f x*baseRepresentative (J u).val x ∂metricVolumeMeasure E.source g₁)=
    ∫ y,f y*baseRepresentative u.val y ∂metricVolumeMeasure E.target g₂
  rw [hJ u]
  exact (hLoad f u.val).2.2

end WeightedCalderon.PhysicalExterior
