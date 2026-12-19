module
public import ActualPhysicalCompactTestPullback
public import MetricVolumeCompactTestSources
public import PhysicalMetricH1LoadCoordinateEquivalence
/-! The SAME actual metric-L2 coordinate transform and density normalizers
transport genuine compact physical tests into exactly the native weighted
test sources used by Q. All cutoffs and L2 tests are constructed. This is
valid for ANY selected transform/normalizers with their proved actual
readings, so no new existential operators replace the measured ones.
Codex AI; true physical metric measure preservation,
compact test pullback and kernel-checked Lp equality/density proofs reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open Set Filter MeasureTheory TopologicalSpace CalderonN
open SobolevSpace SobolevSpace.GraphSpace SobolevSpace.WeakChangeOfVariables
open WeightedCalderon.GreenSource WeightedCalderon.WeakProblem
open WeightedCalderon.ConductivityMetric WeightedCalderon.DistributionRegularity
open scoped Sobolev ENNReal ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} [NeZero (m+1)]

theorem actual_metric_coordinate_transform_compact_test_sources
    (E : OpenPartialHomeomorph (X (m+1)) (X (m+1)))
    (hE : ContDiff ℝ ∞ E) (hEi : ContDiff ℝ ∞ E.symm)
    (hTarget : Bornology.IsBounded E.target)
    (g₁ g₂ : MetricField (m+1))
    (hg₁ : SmoothMetric univ g₁) (hg₂ : SmoothMetric univ g₂)
    (hMetric : EqOn g₁ (pullbackMetric g₂ E) E.source)
    (T : Lp ℝ 2 (metricVolumeMeasure E.target g₂) ≃ₗᵢ[ℝ]
      Lp ℝ 2 (metricVolumeMeasure E.source g₁))
    (hT : ∀ f,(T f : X (m+1)→ℝ)=ᵐ[metricVolumeMeasure E.source g₁]
      (fun x => f (E x)))
    (N₁ : Lp ℝ 2 (metricVolumeMeasure E.source g₁) →L[ℝ] DerivLp (m+1) 2 E.source)
    (N₂ : Lp ℝ 2 (metricVolumeMeasure E.target g₂) →L[ℝ] DerivLp (m+1) 2 E.target)
    (hN₁ : ∀ f,(N₁ f : X (m+1)→ℝ)=ᵐ[volume.restrict E.source]
      (fun x => chartVolume g₁ x*f x))
    (hN₂ : ∀ f,(N₂ f : X (m+1)→ℝ)=ᵐ[volume.restrict E.target]
      (fun x => chartVolume g₂ x*f x))
    (φ : SmoothTest ⟨E.target,E.open_target⟩) :
    ∃ (ψ : SmoothTest ⟨E.source,E.open_source⟩)
      (F : Lp ℝ 2 (metricVolumeMeasure E.target g₂)),
      (∀ x∈E.source,ψ x=φ (E x)) ∧
      (∀ y∈E.target,ψ (E.symm y)=φ y) ∧
      tsupport ψ.toFun⊆E.symm '' tsupport φ.toFun ∧
      (F : X (m+1)→ℝ)=ᵐ[metricVolumeMeasure E.target g₂] φ ∧
      N₂ F=compactTestSource ⟨E.target,E.open_target⟩ hTarget
        (localNativeTestMultiplier (Nat.succ_pos m) ⟨E.target,E.open_target⟩
          (chartVolume g₂) ((contDiffOn_metric_volume hg₂).mono (subset_univ _)) φ) ∧
      ∀ hSource : Bornology.IsBounded E.source,
        N₁ (T F)=compactTestSource ⟨E.source,E.open_source⟩ hSource
          (localNativeTestMultiplier (Nat.succ_pos m) ⟨E.source,E.open_source⟩
            (chartVolume g₁) ((contDiffOn_metric_volume hg₁).mono (subset_univ _)) ψ) := by
  have hSource : Bornology.IsBounded E.source :=
    isBounded_source_of_isBounded_target hEi.continuous hTarget
  obtain ⟨ψ,hValue,hInverse,hSupport⟩ :=
    exists_actual_physical_compact_test_pullback E hE hEi φ
  obtain ⟨F,hF,hNormalize₂⟩ :=
    exists_actual_metric_compact_test_source ⟨E.target,E.open_target⟩ hTarget g₂ hg₂ φ
  obtain ⟨F₁,hF₁,hNormalize₁⟩ :=
    exists_actual_metric_compact_test_source ⟨E.source,E.open_source⟩ hSource g₁ hg₁ ψ
  have hg₁S : SmoothMetric E.source g₁ :=
    ⟨fun i j => (hg₁.1 i j).mono (subset_univ _),fun x _ => hg₁.2 x (mem_univ _)⟩
  have hg₂T : SmoothMetric E.target g₂ :=
    ⟨fun i j => (hg₂.1 i j).mono (subset_univ _),fun x _ => hg₂.2 x (mem_univ _)⟩
  have hPres := actual_physical_map_preserves_metric_volume E
    (hE.of_le (by simp)) g₁ g₂ hg₁S hg₂T hMetric
  have hSourceAE : ∀ᵐ x ∂metricVolumeMeasure E.source g₁,x∈E.source :=
    (withDensity_absolutelyContinuous (volume.restrict E.source)
      (fun x => ENNReal.ofReal (chartVolume g₁ x))).ae_le
        (ae_restrict_mem E.open_source.measurableSet)
  have hTF : T F=F₁ := by
    apply Lp.ext
    filter_upwards [hT F,hPres.quasiMeasurePreserving.ae hF,hF₁,hSourceAE]
      with x ht hf hf₁ hx
    exact ht.trans (hf.trans ((hValue x hx).symm.trans hf₁.symm))
  refine ⟨ψ,F,hValue,hInverse,hSupport,hF,hNormalize₂ N₂ hN₂,?_⟩
  intro hBound
  exact (congrArg N₁ hTF).trans (hNormalize₁ N₁ hN₁)

end WeightedCalderon.PhysicalExterior
