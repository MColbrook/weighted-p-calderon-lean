module
public import FullPaperOriginalCollarParameterSelection
public import FullPaperOriginalCollarJetBasePullback
public import FullPaperOriginalCollarFullSourceComparison
public import FullPaperOriginalCollarMetricLoadCovariance
public import FullPaperCoupledExteriorDataSourceBridge
public import production_contract_full.NormalJetGreenComparisonStatements
@[expose] public noncomputable section
namespace PalomarPaper
open Set MeasureTheory TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.PhysicalExterior WeightedCalderon.GreenSource
open WeightedCalderon.ExteriorHilbert
open scoped ENNReal InnerProductSpace ContDiff
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} [Fact (0 < m+1)] [NeZero (m+1)]

theorem normal_jet_green_comparison_of_native_collar_data
    (D : SmoothBoundedDomain (m+1)) (p : ℝ)
    (γ₁ γ₂ : Space (m+1)→ℝ) (a₁ a₂ : Space (m+1)→Space (m+1))
    (B : (frontier (D.carrier : Set (Space (m+1)))→ℝ)→
      (frontier (D.carrier : Set (Space (m+1)))→ℝ)→ℝ)
    (F : OriginalInwardNormalFamily D (linearizedMetric p γ₁ a₁) (linearizedMetric p γ₂ a₂))
    (c : ActualOriginalMetricCommonCollar (toSourceDomain D)
      (linearizedMetric p γ₁ a₁) (linearizedMetric p γ₂ a₂))
    (hcF : c.normalFamily=originalInwardNormalFamilyToSource D _ _ F)
    (hParam : ActualOriginalCollarParameterHomeomorphs (toSourceDomain D)
      (originalInwardNormalFamilyToSource D _ _ F) c.delta)
    (hModel₁ : c.normalFamily.model₁=F.model₁)
    (M₁ M₂ : ClosedSubmodule ℝ (Lp (Space (m+1)) 2 (domainMeasure D.carrier)))
    (hM₁ : M₁.toSubmodule=weightedGradientSpace D.carrier p γ₁ a₁)
    (hM₂ : M₂.toSubmodule=weightedGradientSpace D.carrier p γ₂ a₂)
    (K₁ K₂ : BoundaryData (toSourceDomain D) (2 : ℝ)→L[ℝ]
      Lp (Space (m+1)) 2 (domainMeasure D.carrier))
    (hK₁ : IsWeightedBoundaryLift D p γ₁ a₁ B (boundaryLiftOfNative D K₁))
    (hK₂ : IsWeightedBoundaryLift D p γ₂ a₂ B (boundaryLiftOfNative D K₂)) :
    letI : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) c.exterior.source := c.source_atlas;
    letI : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) c.exterior.target := c.target_atlas;
    let cP := originalMetricCommonCollarOfParameterSource D _ _ F c hcF hParam;
    let O₁ : Opens (Space (m+1)) := ⟨c.exterior.source,c.exterior.open_source⟩;
    let O₂ : Opens (Space (m+1)) := ⟨c.exterior.target,c.exterior.open_target⟩;
    let S₁ := frontier (c.enlarged₁.carrier : Set (Space (m+1)));
    let S₂ := frontier (c.enlarged₂.carrier : Set (Space (m+1)));
    let hC₁ : ∀ i j,(c.coefficient₁ i j : Space (m+1)→ℝ)=ᵐ[domainMeasure O₁]
        fun x => CalderonN.divergenceCoeff F.model₁ x i j := by
      simpa only [hModel₁] using! c.coefficient_reading₁;
    let d₁ := coupledExteriorDataOfNative D p γ₁ a₁ B O₁ c.source_atlas S₁ F.model₁
      (actual_original_collar_original_frontier_subset₁ c) M₁ hM₁ K₁ hK₁
      c.coefficient₁ hC₁ c.coefficient_symmetric₁ c.form_coercive₁;
    let d₂ := coupledExteriorDataOfNative D p γ₂ a₂ B O₂ c.target_atlas S₂ c.metric₂
      (actual_original_collar_original_frontier_subset₂ c) M₂ hM₂ K₂ hK₂
      c.coefficient₂ c.coefficient_reading₂ c.coefficient_symmetric₂ c.form_coercive₂;
    (∃ (T₁ T₂ : Opens (Space (m+1))) (gJ₁ gJ₂ : MatrixField (m+1))
          (H₁ H₂ : Space (m+1)×Space (m+1)→ℝ),
          cP.exterior.source∪frontier (D.carrier : Set (Space (m+1)))∪
            boundaryJoinedRegular D.carrier a₁ (frontier (D.carrier : Set (Space (m+1))))⊆T₁ ∧
          cP.exterior.target∪frontier (D.carrier : Set (Space (m+1)))∪
            boundaryJoinedRegular D.carrier a₂ (frontier (D.carrier : Set (Space (m+1))))⊆T₂ ∧
          (T₁ : Set (Space (m+1)))⊆cP.enlarged₁.carrier ∧
          (T₂ : Set (Space (m+1)))⊆cP.enlarged₂.carrier ∧
          SmoothPositiveMatrix (T₁ : Set (Space (m+1))) gJ₁ ∧
          SmoothPositiveMatrix (T₂ : Set (Space (m+1))) gJ₂ ∧
          EqOn gJ₁ F.model₁ cP.room₁ ∧ EqOn gJ₂ cP.metric₂ cP.room₂ ∧
          EqOn gJ₁ (linearizedMetric p γ₁ a₁)
            (boundaryJoinedRegular D.carrier a₁ (frontier (D.carrier : Set (Space (m+1))))) ∧
          EqOn gJ₂ (linearizedMetric p γ₂ a₂)
            (boundaryJoinedRegular D.carrier a₂ (frontier (D.carrier : Set (Space (m+1))))) ∧
          MatrixKernelProperties T₁ (metricConductivity gJ₁) H₁ (kernelDistribution T₁ H₁) ∧
          MatrixKernelProperties T₂ (metricConductivity gJ₂) H₂ (kernelDistribution T₂ H₂) ∧
          HasMetricBallDirichletComparison T₁ gJ₁ H₁ ∧
          HasMetricBallDirichletComparison T₂ gJ₂ H₂ ∧
          HasFullCoupledCompactGreenSources D cP.enlarged₁ p γ₁ a₁ B O₁ S₁ F.model₁ d₁
            (T₁ : Set (Space (m+1))) gJ₁ H₁ ∧
          HasFullCoupledCompactGreenSources D cP.enlarged₂ p γ₂ a₂ B O₂ S₂ cP.metric₂ d₂
            (T₂ : Set (Space (m+1))) gJ₂ H₂ ∧
          ∀ x∈cP.exterior.source,∀ y∈cP.exterior.source,x≠y →
            H₁ (x,y)=H₂ (cP.exterior x,cP.exterior y)) →
      NormalJetGreenComparisonProperties D p γ₁ γ₂ a₁ a₂ B F :=
by
  letI := c.source_atlas
  letI := c.target_atlas
  dsimp only
  intro hJoined
  let cP := originalMetricCommonCollarOfParameterSource D _ _ F c hcF hParam
  let O₁ : Opens (Space (m+1)) := ⟨c.exterior.source,c.exterior.open_source⟩
  let O₂ : Opens (Space (m+1)) := ⟨c.exterior.target,c.exterior.open_target⟩
  let S₁ := frontier (c.enlarged₁.carrier : Set (Space (m+1)))
  let S₂ := frontier (c.enlarged₂.carrier : Set (Space (m+1)))
  have hC₁ : ∀ i j,(c.coefficient₁ i j : Space (m+1)→ℝ)=ᵐ[domainMeasure O₁]
      fun x => CalderonN.divergenceCoeff F.model₁ x i j := by
    simpa only [hModel₁] using! c.coefficient_reading₁
  let d₁ := coupledExteriorDataOfNative D p γ₁ a₁ B O₁ c.source_atlas S₁ F.model₁
    (actual_original_collar_original_frontier_subset₁ c) M₁ hM₁ K₁ hK₁
    c.coefficient₁ hC₁ c.coefficient_symmetric₁ c.form_coercive₁
  let d₂ := coupledExteriorDataOfNative D p γ₂ a₂ B O₂ c.target_atlas S₂ c.metric₂
    (actual_original_collar_original_frontier_subset₂ c) M₂ hM₂ K₂ hK₂
    c.coefficient₂ c.coefficient_reading₂ c.coefficient_symmetric₂ c.form_coercive₂
  let e := originalCollarExteriorJetEquiv c
  have hRead₁ (j : (exteriorJetSpace O₁ c.source_atlas S₁).toSubmodule) :
      outerJetReadout O₁ S₁ d₁.trace d₁.exteriorSpace d₁.full_kernel j=
        exteriorJetReadout O₁ c.source_atlas S₁ j :=
    outerJetReadout_eq_actual O₁ c.source_atlas S₁ d₁.full_kernel j
  have hRead₂ (j : (exteriorJetSpace O₂ c.target_atlas S₂).toSubmodule) :
      outerJetReadout O₂ S₂ d₂.trace d₂.exteriorSpace d₂.full_kernel j=
        exteriorJetReadout O₂ c.target_atlas S₂ j :=
    outerJetReadout_eq_actual O₂ c.target_atlas S₂ d₂.full_kernel j
  have hCov := coupledNativeExteriorSource_covariance_of_same_boundary_cost
    D _ _ c γ₁ γ₂ a₁ a₂ B M₁ M₂ hM₁ hM₂ K₁ K₂ hK₁ hK₂
  have hLoads := exists_original_collar_covariant_metric_loads c
  rw [hModel₁] at hLoads
  obtain ⟨U,Load₁,Load₂,hU,hUi,hLoad₁,hLoad₂,hLoadCov⟩ := hLoads
  have hBase : ∀ u,hkBase (outerJetReadout O₁ S₁ d₁.trace d₁.exteriorSpace d₁.full_kernel (e u))
      =ᵐ[domainMeasure O₁] fun x => hkBase
        (outerJetReadout O₂ S₂ d₂.trace d₂.exteriorSpace d₂.full_kernel u) (c.exterior x) := by
    intro u
    rw [hRead₁,hRead₂]
    exact originalCollarExteriorJetEquiv_base_ae c u
  have hLP₁ : IsExteriorMetricIntegralLoad D p γ₁ a₁ B O₁ S₁ F.model₁ d₁ Load₁ := by
    intro f j
    rw [hRead₁]
    exact hLoad₁ f j
  have hLP₂ : IsExteriorMetricIntegralLoad D p γ₂ a₂ B O₂ S₂ c.metric₂ d₂ Load₂ := by
    intro f j
    rw [hRead₂]
    exact hLoad₂ f j
  refine ⟨cP,d₁,d₂,e,hBase,?_,U,Load₁,Load₂,hU,hUi,hLP₁,hLP₂,hLoadCov,?_,hJoined⟩
  · intro ell
    exact hCov ell
  · intro f
    have h := hCov (Load₁ (U f))
    rw [hLoadCov f] at h
    exact h
end PalomarPaper
