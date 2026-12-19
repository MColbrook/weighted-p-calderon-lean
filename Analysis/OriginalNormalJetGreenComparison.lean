module
public import ActualOriginalWeightedCommonCollar
public import ActualOriginalSuperquadraticJoinedGreenPackage
public import ActualOriginalSingularJoinedGreenPackage
public import ActualOriginalCollarVariationalReadout
public import OriginalNormalFamilyWeightedMatchingRoom
public import ActualSuperquadraticPairedWholeExteriorPotentials
/-! SOURCE-ONLY chosen-original-family Green comparison. The common collar,
regular rooms, actual DJ coefficient matches, native forms, SAME source windows
and all point-potential contracts are constructed internally.
The ONE given original normal family and its actual inward jets are retained. Codex AI; actual paired
source/Green analysis attributed to Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open CalderonN SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open WeightedCalderon.ExteriorHilbert WeightedCalderon.SuperquadraticSource
open SobolevSpace.WeakChangeOfVariables
open WeightedCalderon.ConductivityMetric WeightedCalderon.Accessibility
open MeasureTheory Set Filter TopologicalSpace
open WeightedCalderon.DistributionRegularity
open SobolevSpace.Boundary.Geometry.SurfaceMeasure
open scoped ENNReal Sobolev ContDiff Distributions InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ}
variable [Fact (1 ≤ ENNReal.ofReal p)] [Fact (0 < m+1)] [NeZero (m+1)]

theorem exists_actual_original_superquadratic_green_comparison_of_given_normal_family
    (D : SmoothBoundedDomain (m+1)) (hn : 3 ≤ m+1) (hp : 2<p)
    (γ₁ γ₂ : Space (m+1)→ℝ) (a₁ a₂ : Space (m+1)→Space (m+1))
    (hγ₁ : SmoothPositiveWeight D.carrier γ₁)
    (hγ₂ : SmoothPositiveWeight D.carrier γ₂)
    (ha₁ : ContinuousOn a₁ (closure (D.carrier : Set (Space (m+1)))))
    (ha₂ : ContinuousOn a₂ (closure (D.carrier : Set (Space (m+1)))))
    (hne₁ : ∀ x∈frontier (D.carrier : Set (Space (m+1))),a₁ x≠0)
    (hne₂ : ∀ x∈frontier (D.carrier : Set (Space (m+1))),a₂ x≠0)
    (haR₁ : ContDiffOn ℝ ∞ a₁ (boundaryJoinedRegular D.carrier a₁
      (frontier (D.carrier : Set (Space (m+1))))))
    (haR₂ : ContDiffOn ℝ ∞ a₂ (boundaryJoinedRegular D.carrier a₂
      (frontier (D.carrier : Set (Space (m+1))))))
    (hDATA : actualSuperquadraticDataForm D hp γ₁ a₁ hγ₁ ha₁=
      actualSuperquadraticDataForm D hp γ₂ a₂ hγ₂ ha₂)
    (F : OriginalInwardMetricNormalFamily D
      (linearizedMetric p γ₁ a₁) (linearizedMetric p γ₂ a₂))
    (hOriginalJets : letI : Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set (Space (m+1))) := F.atlas;
      ∀ x : frontier (D.carrier : Set (Space (m+1))),
        FaceRoomInwardNormalMetricJetsAgree (linearizedMetric p γ₁ a₁)
          (linearizedMetric p γ₂ a₂) (F.pair x).e₁ (F.pair x).e₂ (F.pair x).S
          (flatProjection (F.atlas.chart (F.pair x).chartIndex (x : Space (m+1))))) :
    ∃ c : ActualOriginalMetricCommonCollar D
      (linearizedMetric p γ₁ a₁) (linearizedMetric p γ₂ a₂),
      c.normalFamily=F ∧
      ActualOriginalSuperquadraticJoinedGreenPackage D hp γ₁ γ₂ a₁ a₂ hγ₁ hγ₂ ha₁ ha₂ c := by
  obtain ⟨c,hcF,_hNon,hMatch₁,hMatch₂⟩ :=
    exists_actual_original_weighted_common_collar
      D hn p (by linarith) γ₁ γ₂ a₁ a₂ hγ₁ hγ₂ ha₁ ha₂ hne₁ hne₂ F hOriginalJets
  refine ⟨c,hcF,?_⟩
  exact actual_original_superquadratic_joined_green_package_of_matching
    D hn hp γ₁ γ₂ a₁ a₂ hγ₁ hγ₂ ha₁ ha₂ hne₁ hne₂
    haR₁ haR₂ hDATA c hMatch₁ hMatch₂


theorem exists_actual_original_singular_green_comparison_of_given_normal_family
    (D : SmoothBoundedDomain (m+1)) (hn : 3 ≤ m+1) (hp : 1<p) (hp2 : p<2)
    (γ₁ γ₂ : Space (m+1)→ℝ) (a₁ a₂ : Space (m+1)→Space (m+1))
    (hγ₁ : SmoothPositiveWeight D.carrier γ₁)
    (hγ₂ : SmoothPositiveWeight D.carrier γ₂)
    (ha₁ : ContinuousOn a₁ (closure (D.carrier : Set (Space (m+1)))))
    (ha₂ : ContinuousOn a₂ (closure (D.carrier : Set (Space (m+1)))))
    (hne₁ : ∀ x∈frontier (D.carrier : Set (Space (m+1))),a₁ x≠0)
    (hne₂ : ∀ x∈frontier (D.carrier : Set (Space (m+1))),a₂ x≠0)
    (haR₁ : ContDiffOn ℝ ∞ a₁ (boundaryJoinedRegular D.carrier a₁
      (frontier (D.carrier : Set (Space (m+1))))))
    (haR₂ : ContDiffOn ℝ ∞ a₂ (boundaryJoinedRegular D.carrier a₂
      (frontier (D.carrier : Set (Space (m+1))))))
    (hDATA : SingularSource.actualSingularDataForm D hp hp2 γ₁ a₁ hγ₁ ha₁ hne₁=
      SingularSource.actualSingularDataForm D hp hp2 γ₂ a₂ hγ₂ ha₂ hne₂)
    (F : OriginalInwardMetricNormalFamily D
      (linearizedMetric p γ₁ a₁) (linearizedMetric p γ₂ a₂))
    (hOriginalJets : letI : Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set (Space (m+1))) := F.atlas;
      ∀ x : frontier (D.carrier : Set (Space (m+1))),
        FaceRoomInwardNormalMetricJetsAgree (linearizedMetric p γ₁ a₁)
          (linearizedMetric p γ₂ a₂) (F.pair x).e₁ (F.pair x).e₂ (F.pair x).S
          (flatProjection (F.atlas.chart (F.pair x).chartIndex (x : Space (m+1))))) :
    ∃ c : ActualOriginalMetricCommonCollar D
      (linearizedMetric p γ₁ a₁) (linearizedMetric p γ₂ a₂),
      c.normalFamily=F ∧
      ActualOriginalSingularJoinedGreenPackage D hp hp2 γ₁ γ₂ a₁ a₂ hγ₁ hγ₂ ha₁ ha₂ hne₁ hne₂ c := by
  obtain ⟨c,hcF,_hNon,hMatch₁,hMatch₂⟩ :=
    exists_actual_original_weighted_common_collar
      D hn p (by linarith) γ₁ γ₂ a₁ a₂ hγ₁ hγ₂ ha₁ ha₂ hne₁ hne₂ F hOriginalJets
  refine ⟨c,hcF,?_⟩
  exact actual_original_singular_joined_green_package_of_matching
    D hn hp hp2 γ₁ γ₂ a₁ a₂ hγ₁ hγ₂ ha₁ ha₂ hne₁ hne₂
    haR₁ haR₂ hDATA c hMatch₁ hMatch₂


end WeightedCalderon.PhysicalExterior
