module
public import ActualOriginalWeightedCommonCollar
public import ActualOriginalMetricCommonCollarParameters
/-! Retain the true abstract product collar in the original weighted metric construction.
Output strengthening; the matching/nonzero room remains constructed from actual data.
Codex AI, attributed accepted source factory proof retained. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set CalderonN SobolevSpace
open WeightedCalderon.WeakProblem WeightedCalderon.ConductivityMetric
open SobolevSpace.Boundary.Geometry.SurfaceMeasure
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def ActualOriginalCollarParameterHomeomorphs
    {m : ℕ} [Fact (0 < m+1)] [NeZero (m+1)]
    (D : SmoothBoundedDomain (m+1)) {g₁ g₂ : MetricField (m+1)}
    (F : OriginalInwardMetricNormalFamily D g₁ g₂) (δ : ℝ) : Prop :=
  let V := (univ : Set (frontier (D.carrier : Set (X (m+1)))))×ˢIoo (-δ) δ;
  let E₁ := sourceBoundarySharedNormalEndpoint (A := F.atlas) F.flow₁ F.model₁;
  let E₂ := sourceBoundarySharedNormalEndpoint (A := F.atlas) F.flow₂ F.model₂;
  ∃ (H₁ : V≃ₜ(E₁ '' V)) (H₂ : V≃ₜ(E₂ '' V)),
    (∀ q,(H₁ q : X (m+1))=E₁ (q : frontier (D.carrier : Set (X (m+1)))×ℝ)) ∧
    (∀ q,(H₂ q : X (m+1))=E₂ (q : frontier (D.carrier : Set (X (m+1)))×ℝ))

theorem exists_actual_original_weighted_common_collar_with_parameter_homeomorphs
    {m : ℕ} [Fact (0 < m+1)] [NeZero (m+1)]
    (D : SmoothBoundedDomain (m+1)) (hn : 3 ≤ m+1)
    (p : ℝ) (hp : 1<p)
    (γ₁ γ₂ : Space (m+1)→ℝ) (a₁ a₂ : Space (m+1)→Space (m+1))
    (hγ₁ : SmoothPositiveWeight D.carrier γ₁)
    (hγ₂ : SmoothPositiveWeight D.carrier γ₂)
    (ha₁ : ContinuousOn a₁ (closure (D.carrier : Set (Space (m+1)))))
    (ha₂ : ContinuousOn a₂ (closure (D.carrier : Set (Space (m+1)))))
    (hne₁ : ∀ x∈frontier (D.carrier : Set (Space (m+1))),a₁ x≠0)
    (hne₂ : ∀ x∈frontier (D.carrier : Set (Space (m+1))),a₂ x≠0)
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
      (∀ x∈closure (D.carrier : Set (Space (m+1)))∩c.room₁,a₁ x≠0 ∧ a₂ x≠0) ∧
      (∀ x∈(D.carrier : Set (Space (m+1)))∩c.room₁,∀ i j,
        divergenceCoeff c.normalFamily.model₁ x i j=LinearizedLocal.coefficient p γ₁ a₁ i j x) ∧
      (∀ x∈(D.carrier : Set (Space (m+1)))∩c.room₂,∀ i j,
        divergenceCoeff c.metric₂ x i j=LinearizedLocal.coefficient p γ₂ a₂ i j x) ∧
      ActualOriginalCollarParameterHomeomorphs D F c.delta := by
  obtain ⟨N,hN,hΓN,hNF,hNon,_hModel₁,_hModel₂⟩ :=
    exists_actual_original_normal_family_weighted_matching_room
      D (by omega) p hp γ₁ γ₂ a₁ a₂ hγ₁ hγ₂ ha₁ ha₂ hne₁ hne₂ F
  obtain ⟨c,hcF,hcN,hParam⟩ := exists_actual_original_metric_common_collar_with_parameter_homeomorphs
    D _ _ F hOriginalJets N hN hΓN hNF
  have hNonC : ∀ x∈closure (D.carrier : Set (Space (m+1)))∩c.room₁,a₁ x≠0 ∧ a₂ x≠0 := by
    simpa only [hcN] using hNon
  refine ⟨c,hcF,hNonC,?_,?_,hParam⟩
  · intro x hx i j
    have hVal := c.original_metric₁ hx
    have hDJ := divergenceCoeff_linearized (by omega) p hp γ₁ a₁ x
      (hγ₁.2 x (subset_closure hx.1)) (hNonC x ⟨subset_closure hx.1,hx.2⟩).1 i j
    simpa only [divergenceCoeff,chartVolume,hVal] using hDJ
  · intro x hx i j
    have hVal := c.original_metric₂ hx
    have hDJ := divergenceCoeff_linearized (by omega) p hp γ₂ a₂ x
      (hγ₂.2 x (subset_closure hx.1))
      (hNonC x ⟨subset_closure hx.1,c.target_room_subset hx.2⟩).2 i j
    simpa only [divergenceCoeff,chartVolume,hVal] using hDJ

end WeightedCalderon.GreenSource
