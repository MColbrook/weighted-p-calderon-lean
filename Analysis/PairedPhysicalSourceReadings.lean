module
public import ActualMetricCoordinateCompactSources
/-! Whole-H1 physical source covariance gives equality of the ACTUAL
continuous readings at every point in the common transformed observation room.
The true metric-measure law transports AE readings; continuity is used only
on the open interior room, with no boundary Lp evaluation. All metrics and
the physical inverse are actual ones, not QMP or representative certificates.
Codex AI; attributed actual H1 base pullback,
metric volume transport and Mathlib open-set AE uniqueness reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open Set Filter MeasureTheory TopologicalSpace CalderonN
open SobolevSpace SobolevSpace.GraphSpace SobolevSpace.WeakChangeOfVariables
open WeightedCalderon.GreenSource WeightedCalderon.WeakProblem
open WeightedCalderon.ConductivityMetric
open scoped ENNReal Sobolev ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ} [NeZero n]

theorem actual_paired_physical_source_readings_agree
    (E : OpenPartialHomeomorph (X n) (X n))
    (hE : ContDiff ℝ 1 E) (hEi : ContDiff ℝ 1 E.symm)
    (hTarget : Bornology.IsBounded E.target)
    (g₁ g₂ : MetricField n)
    (hg₁ : SmoothMetric univ g₁) (hg₂ : SmoothMetric univ g₂)
    (hMetric : EqOn g₁ (pullbackMetric g₂ E) E.source)
    (u₁ : H1SpaceOn n E.source) (u₂ : H1SpaceOn n E.target)
    (hState : u₁=boundedW1pPullbackCLM hE hEi hTarget u₂)
    (V₁ V₂ : Set (X n)) (hV₁ : IsOpen V₁) (hV₂ : IsOpen V₂)
    (hVSource : V₁⊆E.source) (_hVTarget : V₂⊆E.target)
    (f₁ f₂ : X n→ℝ) (hf₁ : ContinuousOn f₁ V₁) (hf₂ : ContinuousOn f₂ V₂)
    (hRead₁ : ∀ᵐ x ∂volume.restrict E.source,
      x∈V₁ → f₁ x=baseRepresentative u₁ x)
    (hRead₂ : ∀ᵐ y ∂volume.restrict E.target,
      y∈V₂ → f₂ y=baseRepresentative u₂ y) :
    EqOn f₁ (f₂ ∘ E) (V₁∩E ⁻¹' V₂) := by
  have hSource : Bornology.IsBounded E.source :=
    isBounded_source_of_isBounded_target hEi.continuous hTarget
  have hg₁S : SmoothMetric E.source g₁ :=
    ⟨fun i j => (hg₁.1 i j).mono (subset_univ _),fun x _ => hg₁.2 x (mem_univ _)⟩
  have hg₂T : SmoothMetric E.target g₂ :=
    ⟨fun i j => (hg₂.1 i j).mono (subset_univ _),fun x _ => hg₂.2 x (mem_univ _)⟩
  have hPres := actual_physical_map_preserves_metric_volume E hE g₁ g₂ hg₁S hg₂T hMetric
  have hRead₂Metric : ∀ᵐ y ∂metricVolumeMeasure E.target g₂,
      y∈V₂ → f₂ y=baseRepresentative u₂ y :=
    (withDensity_absolutelyContinuous (volume.restrict E.target)
      (fun x => ENNReal.ofReal (chartVolume g₂ x))).ae_le hRead₂
  have hRead₂Comp : ∀ᵐ x ∂volume.restrict E.source,
      E x∈V₂ → f₂ (E x)=baseRepresentative u₂ (E x) :=
    (actual_metric_volume_ae_iff ⟨E.source,E.open_source⟩ hSource g₁ hg₁ _).mp
      (hPres.quasiMeasurePreserving.ae hRead₂Metric)
  have hBase : baseRepresentative u₁=ᵐ[volume.restrict E.source]
      (fun x => baseRepresentative u₂ (E x)) := by
    rw [hState]
    exact boundedW1pPullbackCLM_base_ae hE hEi hTarget u₂
  let W := V₁∩E ⁻¹' V₂
  have hW : IsOpen W := hV₁.inter (hV₂.preimage hE.continuous)
  have hWS : W⊆E.source := fun x hx => hVSource hx.1
  have hAE : f₁=ᵐ[volume.restrict W] (f₂ ∘ E) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hWS hRead₁,
      ae_restrict_of_ae_restrict_of_subset hWS hBase,
      ae_restrict_of_ae_restrict_of_subset hWS hRead₂Comp,
      ae_restrict_mem hW.measurableSet] with x hr₁ hb hr₂ hx
    exact (hr₁ hx.1).trans (hb.trans (hr₂ hx.2).symm)
  exact Measure.eqOn_open_of_ae_eq hAE hW
    (hf₁.mono inter_subset_left)
    (hf₂.comp hE.continuous.continuousOn (fun x hx => hx.2))

end WeightedCalderon.PhysicalExterior
