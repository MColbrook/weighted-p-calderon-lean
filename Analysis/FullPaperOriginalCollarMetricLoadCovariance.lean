module
public import FullPaperOriginalCollarJetEquivalence
public import FullPaperExteriorMetricLoadSourceBridge
public import PhysicalMetricH1LoadCoordinateEquivalence
/-! ONE true metric-volume rough-load isometry and actual loads on both ENTIRE
outer-zero H1 spaces. The same physical pullback preserves every load/test
pairing, so full-dual covariance applies to every actual rough metric source. -/
@[expose] public noncomputable section
namespace PalomarPaper
open Set MeasureTheory TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.GreenSource WeightedCalderon.PhysicalExterior
open SobolevSpace.WeakChangeOfVariables
open scoped ENNReal ContDiff
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} [Fact (0 < m+1)] [NeZero (m+1)]
variable {D : SmoothBoundedDomain (m+1)} {g₁ g₂ : MatrixField (m+1)}

theorem exists_original_collar_covariant_metric_loads
    (c : ActualOriginalMetricCommonCollar (toSourceDomain D) g₁ g₂) :
    let O₁ : Opens (Space (m+1)) := ⟨c.exterior.source,c.exterior.open_source⟩;
    let O₂ : Opens (Space (m+1)) := ⟨c.exterior.target,c.exterior.open_target⟩;
    let S₁ := frontier (c.enlarged₁.carrier : Set (Space (m+1)));
    let S₂ := frontier (c.enlarged₂.carrier : Set (Space (m+1)));
    ∃ (T : Lp ℝ 2 (metricVolumeMeasure c.exterior.target c.metric₂) ≃ₗᵢ[ℝ]
          Lp ℝ 2 (metricVolumeMeasure c.exterior.source c.normalFamily.model₁))
      (Load₁ : Lp ℝ 2 (metricVolumeMeasure c.exterior.source c.normalFamily.model₁)→L[ℝ]
        StrongDual ℝ (exteriorJetSpace O₁ c.source_atlas S₁).toSubmodule)
      (Load₂ : Lp ℝ 2 (metricVolumeMeasure c.exterior.target c.metric₂)→L[ℝ]
        StrongDual ℝ (exteriorJetSpace O₂ c.target_atlas S₂).toSubmodule),
      (∀ F,(T F : Space (m+1)→ℝ)=ᵐ[metricVolumeMeasure c.exterior.source c.normalFamily.model₁]
        fun x => F (c.exterior x)) ∧
      (∀ F,(T.symm F : Space (m+1)→ℝ)=ᵐ[metricVolumeMeasure c.exterior.target c.metric₂]
        fun y => F (c.exterior.symm y)) ∧
      (∀ F j,Integrable (fun x => F x*hkBase (exteriorJetReadout O₁ c.source_atlas S₁ j) x)
        (metricVolumeMeasure c.exterior.source c.normalFamily.model₁) ∧
        Load₁ F j=∫ x,F x*hkBase (exteriorJetReadout O₁ c.source_atlas S₁ j) x
          ∂metricVolumeMeasure c.exterior.source c.normalFamily.model₁) ∧
      (∀ F j,Integrable (fun x => F x*hkBase (exteriorJetReadout O₂ c.target_atlas S₂ j) x)
        (metricVolumeMeasure c.exterior.target c.metric₂) ∧
        Load₂ F j=∫ x,F x*hkBase (exteriorJetReadout O₂ c.target_atlas S₂ j) x
          ∂metricVolumeMeasure c.exterior.target c.metric₂) ∧
      ∀ F,(Load₁ (T F)).comp (originalCollarExteriorJetEquiv c).toContinuousLinearMap=
        Load₂ F := by
  dsimp only
  obtain ⟨T,hT,hTi,hPair⟩ := exists_actual_metric_H1_load_coordinate_equiv
    c.exterior (c.exterior_smooth.of_le (by simp))
    (c.inverse_exterior_smooth.of_le (by simp)) c.target_bounded
    c.normalFamily.model₁ c.metric₂ c.normalFamily.model_smooth₁ c.metric_smooth₂
    c.metric_pullback
  obtain ⟨Load₁,hLoad₁⟩ := exists_exteriorJet_metric_L2_load
    ⟨c.exterior.source,c.exterior.open_source⟩ c.source_bounded c.source_atlas
    (frontier (c.enlarged₁.carrier : Set (Space (m+1))))
    c.normalFamily.model₁ c.normalFamily.model_smooth₁
  obtain ⟨Load₂,hLoad₂⟩ := exists_exteriorJet_metric_L2_load
    ⟨c.exterior.target,c.exterior.open_target⟩ c.target_bounded c.target_atlas
    (frontier (c.enlarged₂.carrier : Set (Space (m+1))))
    c.metric₂ c.metric_smooth₂
  refine ⟨T,Load₁,Load₂,hT,hTi,hLoad₁,hLoad₂,?_⟩
  intro F
  apply ContinuousLinearMap.ext
  intro j
  have hLeft := (hLoad₁ (T F) (originalCollarExteriorJetEquiv c j)).2
  have hRight := (hLoad₂ F j).2
  have hNative := originalCollarExteriorJetEquiv_native_readout c j
  have h := (hPair F (toNativeHk
    (exteriorJetReadout ⟨c.exterior.target,c.exterior.open_target⟩ c.target_atlas
      (frontier (c.enlarged₂.carrier : Set (Space (m+1)))) j))).2.2
  apply hLeft.trans
  apply Eq.trans _ hRight.symm
  simpa only [hkBase_eq_native,hNative] using! h
end PalomarPaper
