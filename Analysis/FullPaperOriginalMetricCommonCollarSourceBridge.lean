module
public import production_contract_full.OriginalMetricCommonCollarVocabulary
public import FullPaperOriginalNormalFamilySourceBridge
public import ActualOriginalMetricCommonCollarParameters
/-! The chosen source collar is the literal pure original-family collar,
including both actual product-strip homeomorphisms. No chart is reselected.
Codex AI, attributed checked common-collar geometry and pullback calculus. -/
@[expose] public noncomputable section
namespace PalomarPaper
open Set Metric SobolevSpace
open WeightedCalderon.GreenSource
open SobolevSpace.Boundary.Geometry.SurfaceMeasure
open scoped ContDiff Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} [Fact (0 < m+1)] [NeZero (m+1)]

def normalStripHomeomorphOfSource
    (D : SmoothBoundedDomain (m+1)) (A : SmoothBoundaryAtlas D)
    (g : MatrixField (m+1)) (hg : SmoothPositiveMatrix univ g)
    (flow : NormalGeodesicPhase (m+1)→ℝ→NormalGeodesicPhase (m+1)) (δ : ℝ)
    (H : normalStrip D (-δ) δ ≃ₜ
      (sourceBoundarySharedNormalEndpoint (A := smoothBoundaryAtlasToNative D A) flow g ''
        normalStrip D (-δ) δ)) :
    normalStrip D (-δ) δ ≃ₜ
      (boundaryNormalEndpoint D A flow g '' normalStrip D (-δ) δ) :=
  H.trans (Homeomorph.setCongr (by
    rw [boundaryNormalEndpoint_eq_source D A g hg flow]))

theorem normalStripHomeomorphOfSource_reading
    (D : SmoothBoundedDomain (m+1)) (A : SmoothBoundaryAtlas D)
    (g : MatrixField (m+1)) (hg : SmoothPositiveMatrix univ g)
    (flow : NormalGeodesicPhase (m+1)→ℝ→NormalGeodesicPhase (m+1)) (δ : ℝ)
    (H : normalStrip D (-δ) δ ≃ₜ
      (sourceBoundarySharedNormalEndpoint (A := smoothBoundaryAtlasToNative D A) flow g ''
        normalStrip D (-δ) δ))
    (hH : ∀ q,(H q : Space (m+1))=
      sourceBoundarySharedNormalEndpoint (A := smoothBoundaryAtlasToNative D A) flow g q) :
    ∀ q,(normalStripHomeomorphOfSource D A g hg flow δ H q : Space (m+1))=
      boundaryNormalEndpoint D A flow g q := by
  intro q
  change (H q : Space (m+1))=boundaryNormalEndpoint D A flow g q
  exact (hH q).trans (congrFun (boundaryNormalEndpoint_eq_source D A g hg flow) q).symm

def originalMetricCommonCollarOfSource
    (D : SmoothBoundedDomain (m+1)) (g₁ g₂ : MatrixField (m+1))
    (F : OriginalInwardNormalFamily D g₁ g₂)
    (c : ActualOriginalMetricCommonCollar (toSourceDomain D) g₁ g₂)
    (hF : c.normalFamily=originalInwardNormalFamilyToSource D g₁ g₂ F)
    (H₁ : normalStrip D (-c.delta) c.delta ≃ₜ
      (boundaryNormalEndpoint D F.atlas F.flow₁ F.model₁ '' normalStrip D (-c.delta) c.delta))
    (H₂ : normalStrip D (-c.delta) c.delta ≃ₜ
      (boundaryNormalEndpoint D F.atlas F.flow₂ F.model₂ '' normalStrip D (-c.delta) c.delta))
    (hH₁ : ∀ q,(H₁ q : Space (m+1))=boundaryNormalEndpoint D F.atlas F.flow₁ F.model₁ q)
    (hH₂ : ∀ q,(H₂ q : Space (m+1))=boundaryNormalEndpoint D F.atlas F.flow₂ F.model₂ q) :
    OriginalMetricCommonCollar D g₁ g₂ F := by
  have he₁ : sourceBoundarySharedNormalEndpoint (A := c.normalFamily.atlas)
      c.normalFamily.flow₁ c.normalFamily.model₁=boundaryNormalEndpoint D F.atlas F.flow₁ F.model₁ := by
    have hh := congrArg (fun C : OriginalInwardMetricNormalFamily (toSourceDomain D) g₁ g₂ =>
      sourceBoundarySharedNormalEndpoint (A := C.atlas) C.flow₁ C.model₁) hF
    exact hh.trans (boundaryNormalEndpoint_eq_source D F.atlas F.model₁ F.model_smooth₁ F.flow₁).symm
  have he₂ : sourceBoundarySharedNormalEndpoint (A := c.normalFamily.atlas)
      c.normalFamily.flow₂ c.normalFamily.model₂=boundaryNormalEndpoint D F.atlas F.flow₂ F.model₂ := by
    have hh := congrArg (fun C : OriginalInwardMetricNormalFamily (toSourceDomain D) g₁ g₂ =>
      sourceBoundarySharedNormalEndpoint (A := C.atlas) C.flow₂ C.model₂) hF
    exact hh.trans (boundaryNormalEndpoint_eq_source D F.atlas F.model₂ F.model_smooth₂ F.flow₂).symm
  exact {
    delta := c.delta
    delta_pos := c.delta_pos
    exterior := c.exterior
    exterior_smooth := c.exterior_smooth
    inverse_smooth := c.inverse_exterior_smooth
    source_bounded := c.source_bounded
    target_bounded := c.target_bounded
    source_parameter := by
      simpa only [he₁,normalStrip] using! c.source_parameter
    target_parameter := by
      simpa only [he₂,normalStrip] using! c.target_parameter
    same_foot_time := by
      simpa only [he₁,he₂] using! c.same_foot_time
    strip_homeomorph₁ := H₁
    strip_homeomorph₂ := H₂
    strip_reading₁ := hH₁
    strip_reading₂ := hH₂
    enlarged₁ := ofSourceDomain c.enlarged₁
    enlarged₂ := ofSourceDomain c.enlarged₂
    closure_inside₁ := c.closure_inside₁
    closure_inside₂ := c.closure_inside₂
    exterior_eq₁ := c.exterior_eq₁
    exterior_eq₂ := c.exterior_eq₂
    frontier_eq₁ := c.frontier_eq₁
    frontier_eq₂ := c.frontier_eq₂
    fixes_frontier := c.fixes_frontier
    metric₂ := c.metric₂
    metric_smooth₂ := c.metric_smooth₂
    room₁ := c.room₁
    room₂ := c.room₂
    room_open₁ := c.room_open₁
    room_open₂ := c.room_open₂
    room_contains₁ := c.room_contains₁
    room_contains₂ := c.room_contains₂
    room_regular := by
      simpa only [hF,originalInwardNormalFamilyToSource] using! c.room_regular
    target_room_subset := c.target_room_subset
    original_metric₁ := by
      simpa only [hF,originalInwardNormalFamilyToSource] using! c.original_metric₁
    original_metric₂ := c.original_metric₂
    metric_pullback := by
      rw [pullbackMetric_eq_source]
      simpa only [hF,originalInwardNormalFamilyToSource] using! c.metric_pullback }

theorem exists_original_metric_common_collar
    (D : SmoothBoundedDomain (m+1)) (g₁ g₂ : MatrixField (m+1))
    (F : OriginalInwardNormalFamily D g₁ g₂) (hJets : OriginalFamilyNormalJetsMatch F) :
    Nonempty (OriginalMetricCommonCollar D g₁ g₂ F) := by
  let Fs := originalInwardNormalFamilyToSource D g₁ g₂ F
  obtain ⟨c,hcF,_hcRoom,H₁,H₂,hH₁,hH₂⟩ :=
    exists_actual_original_metric_common_collar_with_parameter_homeomorphs
      (toSourceDomain D) g₁ g₂ Fs
      (originalFamilyNormalJetsMatch_toSource D g₁ g₂ F hJets)
      F.room F.room_open F.frontier_subset (subset_refl _)
  let HP₁ := normalStripHomeomorphOfSource D F.atlas F.model₁ F.model_smooth₁ F.flow₁ c.delta H₁
  let HP₂ := normalStripHomeomorphOfSource D F.atlas F.model₂ F.model_smooth₂ F.flow₂ c.delta H₂
  exact ⟨originalMetricCommonCollarOfSource D g₁ g₂ F c hcF HP₁ HP₂
    (normalStripHomeomorphOfSource_reading D F.atlas F.model₁ F.model_smooth₁ F.flow₁ c.delta H₁ hH₁)
    (normalStripHomeomorphOfSource_reading D F.atlas F.model₂ F.model_smooth₂ F.flow₂ c.delta H₂ hH₂)⟩

end PalomarPaper
