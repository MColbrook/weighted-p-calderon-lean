module
public import FullPaperOriginalNormalFamilySourceBridge
public import FullPaperWeightedBoundaryFormSourceIdentification
public import ActualOriginalWeightedCommonCollarParameters
public import OriginalNormalJetGreenComparison
public import FullPaperNormalJetComparisonNativeCollarBackend
public import FullPaperSingularBoundaryLiftSourceBridge
public import FullPaperGivenBoundaryFormCanonicalSingularSources
public import FullPaperSingularCoupledFullGreenSources
public import FullPaperMetricBallDirichletComparison
public import ActualExteriorAccessibleBoundaryJoined
/-! The SAME pure given boundary form and ONE genuine original normal family
construct actual whole-exterior paired source/Green data, retaining product
charts and all point-potential witnesses. No native DATA equality is assumed.
Codex AI; actual variational, trace and selected Green parents are attributed. -/
@[expose] public noncomputable section
namespace PalomarPaper
open Set MeasureTheory TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.GreenSource WeightedCalderon.PhysicalExterior
open scoped ENNReal ContDiff
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ}
variable [Fact (0 < m+1)] [NeZero (m+1)] [Fact (1≤ENNReal.ofReal p)]

theorem normal_jet_green_comparison_singular
    (D : SmoothBoundedDomain (m+1)) (hn : 3 ≤ m+1) (hp : 1<p) (hp2 : p<2)
    (γ₁ γ₂ : Space (m+1)→ℝ) (a₁ a₂ : Space (m+1)→Space (m+1))
    (hγ₁ : SmoothPositiveWeight D.carrier γ₁) (hγ₂ : SmoothPositiveWeight D.carrier γ₂)
    (ha₁ : ContinuousOn a₁ (closure (D.carrier : Set (Space (m+1)))))
    (ha₂ : ContinuousOn a₂ (closure (D.carrier : Set (Space (m+1)))))
    (hne₁ : ∀ x∈frontier (D.carrier : Set (Space (m+1))),a₁ x≠0)
    (hne₂ : ∀ x∈frontier (D.carrier : Set (Space (m+1))),a₂ x≠0)
    (haR₁ : ContDiffOn ℝ ∞ a₁ (boundaryJoinedRegular D.carrier a₁
      (frontier (D.carrier : Set (Space (m+1))))))
    (haR₂ : ContDiffOn ℝ ∞ a₂ (boundaryJoinedRegular D.carrier a₂
      (frontier (D.carrier : Set (Space (m+1))))))
    (B : (frontier (D.carrier : Set (Space (m+1)))→ℝ)→
      (frontier (D.carrier : Set (Space (m+1)))→ℝ)→ℝ)
    (hB₁ : IsWeightedBoundaryForm D p γ₁ a₁ (fun _ => 1) B)
    (hB₂ : IsWeightedBoundaryForm D p γ₂ a₂ (fun _ => 1) B)
    (F : OriginalInwardNormalFamily D (linearizedMetric p γ₁ a₁) (linearizedMetric p γ₂ a₂))
    (hJets : OriginalFamilyNormalJetsMatch F) :
    NormalJetGreenComparisonProperties D p γ₁ γ₂ a₁ a₂ B F := by
  let Ds := toSourceDomain D
  obtain ⟨c,hcF,hParam,hPack⟩ :=
    exists_singular_canonical_normal_comparison_of_given_pure_boundary_form
      D hn hp hp2 γ₁ γ₂ a₁ a₂ hγ₁ hγ₂ ha₁ ha₂ hne₁ hne₂ haR₁ haR₂ B hB₁ hB₂ F hJets
  letI := c.source_atlas
  letI := c.target_atlas
  have hModel₁ : c.normalFamily.model₁=F.model₁ := by
    simpa only [originalInwardNormalFamilyToSource] using
      congrArg (fun C => C.model₁) hcF
  let M₁ := actualSingularInteriorSpace Ds hp γ₁ a₁ hγ₁ ha₁
  let M₂ := actualSingularInteriorSpace Ds hp γ₂ a₂ hγ₂ ha₂
  let K₁ := actualSingularBoundaryLift Ds hp hp2 γ₁ a₁ hγ₁ ha₁ hne₁
  let K₂ := actualSingularBoundaryLift Ds hp hp2 γ₂ a₂ hγ₂ ha₂ hne₂
  have hM₁ := actual_singular_interiorSpace_eq_pure D hp hp2 γ₁ a₁ hγ₁ ha₁
  have hM₂ := actual_singular_interiorSpace_eq_pure D hp hp2 γ₂ a₂ hγ₂ ha₂
  have hK₁ := actual_singular_boundary_lift_is_pure D hp hp2 γ₁ a₁ hγ₁ ha₁ hne₁ B hB₁
  have hK₂ := actual_singular_boundary_lift_is_pure D hp hp2 γ₂ a₂ hγ₂ ha₂ hne₂ B hB₂
  apply normal_jet_green_comparison_of_native_collar_data
    D p γ₁ γ₂ a₁ a₂ B F c hcF hParam hModel₁ M₁ M₂ hM₁ hM₂ K₁ K₂ hK₁ hK₂
  rcases hPack with ⟨Z₁,he₁,Z₂,he₂,hWeight₁,hWeight₂,hNativeFull₁,hNativeFull₂,
    T₁,GJ₁,cover₁,T₂,GJ₂,cover₂,hOut₁,hOut₂,hCov⟩
  rcases hOut₁ with ⟨hT₁,hOT₁,hΓT₁,hRT₁,hTD₁,hTA₁,hgJ₁,hGN₁,hGR₁,
    hGerm₁,hJoint₁,_hMeas₁,_hSym₁,_hZero₁,hPot₁⟩
  rcases hOut₂ with ⟨hT₂,hOT₂,hΓT₂,hRT₂,hTD₂,hTA₂,hgJ₂,hGN₂,hGR₂,
    hGerm₂,hJoint₂,_hMeas₂,_hSym₂,_hZero₂,hPot₂⟩
  let O₁ : Opens (Space (m+1)) := ⟨c.exterior.source,c.exterior.open_source⟩
  let O₂ : Opens (Space (m+1)) := ⟨c.exterior.target,c.exterior.open_target⟩
  have hC₁ : ∀ i j,(c.coefficient₁ i j : Space (m+1)→ℝ)=ᵐ[domainMeasure O₁]
      fun x => CalderonN.divergenceCoeff F.model₁ x i j := by
    simpa only [hModel₁] using! c.coefficient_reading₁
  have hE₁ : ∀ i j,(c.coefficient₁ i j : Space (m+1)→ℝ)=ᵐ[domainMeasure O₁]
      fun x => CalderonN.divergenceCoeff GJ₁ x i j := by
    intro i j
    filter_upwards [c.coefficient_reading₁ i j,
      ae_restrict_mem c.exterior.open_source.measurableSet] with x hx hxO
    have hxN := c.room_contains₁ (Or.inr hxO)
    simpa only [CalderonN.divergenceCoeff,CalderonN.chartVolume,hGN₁ hxN] using! hx
  have hE₂ : ∀ i j,(c.coefficient₂ i j : Space (m+1)→ℝ)=ᵐ[domainMeasure O₂]
      fun x => CalderonN.divergenceCoeff GJ₂ x i j := by
    intro i j
    filter_upwards [c.coefficient_reading₂ i j,
      ae_restrict_mem c.exterior.open_target.measurableSet] with x hx hxO
    have hxN := c.room_contains₂ (Or.inr hxO)
    simpa only [CalderonN.divergenceCoeff,CalderonN.chartVolume,hGN₂ hxN] using! hx
  have hMatch₁ := joined_metric_divergenceCoeff_eq_original_on_accessible_interior
    Ds hn p hp γ₁ a₁ hγ₁ ha₁ T₁ GJ₁ hTA₁ hGR₁
  have hMatch₂ := joined_metric_divergenceCoeff_eq_original_on_accessible_interior
    Ds hn p hp γ₂ a₂ hγ₂ ha₂ T₂ GJ₂ hTA₂ hGR₂
  let S₁ := frontier (c.enlarged₁.carrier : Set (Space (m+1)))
  let S₂ := frontier (c.enlarged₂.carrier : Set (Space (m+1)))
  let L₁ := K₁.comp (exteriorInnerTrace Ds O₁ S₁)
  let L₂ := K₂.comp (exteriorInnerTrace Ds O₂ S₂)
  let Q₁ := exteriorEnlargedH10Source c.enlarged₁ O₁
    (actual_original_collar_enlarged_frontier_subset₁ c)
    c.coefficient₁ c.form_coercive₁ M₁.toSubmodule L₁ Z₁ he₁
  let Q₂ := exteriorEnlargedH10Source c.enlarged₂ O₂
    (actual_original_collar_enlarged_frontier_subset₂ c)
    c.coefficient₂ c.form_coercive₂ M₂.toSubmodule L₂ Z₂ he₂
  let H₁ := actualPatchedSourceKernel c.enlarged₁ Q₁ T₁ cover₁
  let H₂ := actualPatchedSourceKernel c.enlarged₂ Q₂ T₂ cover₂
  have hField₁ := fun u z => (hWeight₁ u z).trans (Lp.coeFn_add (L₁ u) z.val)
  have hField₂ := fun u z => (hWeight₂ u z).trans (Lp.coeFn_add (L₂ u) z.val)
  have hFull₁ := singular_coupled_full_compact_green_sources
    D (ofSourceDomain c.enlarged₁) hp hp2 γ₁ a₁ hγ₁ ha₁ hne₁ B O₁ c.source_atlas F.model₁
    (actual_original_collar_original_frontier_subset₁ c) c.closure_inside₁ c.exterior_eq₁
    c.coefficient₁ hC₁ c.coefficient_symmetric₁ c.form_coercive₁
    (actual_original_collar_enlarged_frontier_subset₁ c) hM₁ hK₁
    T₁ hT₁ hΓT₁ hTD₁ hTA₁ GJ₁ hgJ₁ hMatch₁ hE₁ H₁
    Z₁ he₁ hField₁ hNativeFull₁ hPot₁
  have hFull₂ := singular_coupled_full_compact_green_sources
    D (ofSourceDomain c.enlarged₂) hp hp2 γ₂ a₂ hγ₂ ha₂ hne₂ B O₂ c.target_atlas c.metric₂
    (actual_original_collar_original_frontier_subset₂ c) c.closure_inside₂ c.exterior_eq₂
    c.coefficient₂ c.coefficient_reading₂ c.coefficient_symmetric₂ c.form_coercive₂
    (actual_original_collar_enlarged_frontier_subset₂ c) hM₂ hK₂
    T₂ hT₂ hΓT₂ hTD₂ hTA₂ GJ₂ hgJ₂ hMatch₂ hE₂ H₂
    Z₂ he₂ hField₂ hNativeFull₂ hPot₂
  have hGK₁ := matrixKernelProperties_of_metric_greenGerm ⟨T₁,hT₁⟩ GJ₁ hgJ₁ H₁
    hGerm₁ hJoint₁
  have hGK₂ := matrixKernelProperties_of_metric_greenGerm ⟨T₂,hT₂⟩ GJ₂ hgJ₂ H₂
    hGerm₂ hJoint₂
  have hBall₁ := metric_ball_dirichlet_comparison_of_greenGerm (by omega)
    ⟨T₁,hT₁⟩ GJ₁ hgJ₁ H₁ hGerm₁ hJoint₁
  have hBall₂ := metric_ball_dirichlet_comparison_of_greenGerm (by omega)
    ⟨T₂,hT₂⟩ GJ₂ hgJ₂ H₂ hGerm₂ hJoint₂
  have hGN₁' : EqOn GJ₁ F.model₁ c.room₁ := by simpa only [hModel₁] using hGN₁
  refine ⟨⟨T₁,hT₁⟩,⟨T₂,hT₂⟩,GJ₁,GJ₂,H₁,H₂,
    union_subset (union_subset hOT₁ hΓT₁) hRT₁,
    union_subset (union_subset hOT₂ hΓT₂) hRT₂,
    hTD₁,hTD₂,hgJ₁,hgJ₂,hGN₁',hGN₂,hGR₁,hGR₂,hGK₁,hGK₂,
    hBall₁,hBall₂,hFull₁,hFull₂,?_⟩
  intro x hx y hy hxy
  exact hCov x y hx hy hxy
end PalomarPaper
