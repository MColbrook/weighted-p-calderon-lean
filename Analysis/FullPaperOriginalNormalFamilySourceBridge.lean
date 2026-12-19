module
public import FullPaperNormalJetPrimitiveSourceBridge
/-! Literal conversion of the SAME chosen original normal-coordinate family.
The ambient maps, atlas, flows, rooms and full inward jets are retained.
Codex AI; attributed source normal-flow geometry is reused without reselection. -/
@[expose] public noncomputable section
namespace PalomarPaper
open Set Metric SobolevSpace
open WeightedCalderon.GreenSource
open SobolevSpace.Boundary.Geometry.SurfaceMeasure
open scoped ContDiff Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} [Fact (0 < m+1)] [NeZero (m+1)]

def pairedNormalChartToSource
      (D : SmoothBoundedDomain (m+1)) (A : SmoothBoundaryAtlas D)
      (g₁ g₂ : MatrixField (m+1))
      (hg₁ : SmoothPositiveMatrix univ g₁) (hg₂ : SmoothPositiveMatrix univ g₂)
      (F₁ F₂ : NormalGeodesicPhase (m+1)→ℝ→NormalGeodesicPhase (m+1))
      (x : frontier (D.carrier : Set (Space (m+1))))
      (P : PairedNormalChart D A g₁ g₂ F₁ F₂ x) :
      SourceNormalChartPair (A := smoothBoundaryAtlasToNative D A) g₁ g₂ F₁ F₂ x := by
  letI : Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set (Space (m+1))) := smoothBoundaryAtlasToNative D A
  exact {
    chartIndex := P.chartIndex
    e₁ := P.e₁
    e₂ := P.e₂
    S := P.S
    N := P.N
    smooth₁ := P.smooth₁
    smooth₂ := P.smooth₂
    inverse_smooth₁ := P.inverse_smooth₁
    inverse_smooth₂ := P.inverse_smooth₂
    open_S := P.open_S
    source₁ := P.source₁
    source₂ := P.source₂
    open_N := P.open_N
    mem_N := P.mem_N
    chart_domain := P.chart_domain
    coordinate_image := by
      rw [←normalFaceCoordinates_eq_source D A]
      exact P.coordinate_image
    endpoint₁ := by
      simpa only [←normalFaceCoordinates_eq_source,
        ←boundaryNormalEndpoint_eq_source D A g₁ hg₁ F₁] using P.endpoint₁
    endpoint₂ := by
      simpa only [←normalFaceCoordinates_eq_source,
        ←boundaryNormalEndpoint_eq_source D A g₂ hg₂ F₂] using P.endpoint₂
    time_image_open₁ := by
      simpa only [←boundaryNormalEndpoint_eq_source D A g₁ hg₁ F₁] using P.time_image_open₁
    time_image_open₂ := by
      simpa only [←boundaryNormalEndpoint_eq_source D A g₂ hg₂ F₂] using P.time_image_open₂
    face₁ := by
      rw [←normalChartFace_eq_source D A]
      exact P.face₁
    face₂ := by
      rw [←normalChartFace_eq_source D A]
      exact P.face₂
    normal₁ := by simpa only [←metricPair_eq_source] using P.normal₁
    normal₂ := by simpa only [←metricPair_eq_source] using P.normal₂
    side₁ := P.side₁
    side₂ := P.side₂ }

def originalInwardNormalFamilyToSource
    (D : SmoothBoundedDomain (m+1)) (g₁ g₂ : MatrixField (m+1))
    (F : OriginalInwardNormalFamily D g₁ g₂) :
    OriginalInwardMetricNormalFamily (toSourceDomain D) g₁ g₂ where
  room := F.room
  room_open := F.room_open
  frontier_subset := F.frontier_subset
  model₁ := F.model₁
  model₂ := F.model₂
  model_smooth₁ := F.model_smooth₁
  model_smooth₂ := F.model_smooth₂
  model_original₁ := F.model_original₁
  model_original₂ := F.model_original₂
  atlas := smoothBoundaryAtlasToNative D F.atlas
  chart_smooth := F.atlas.smooth
  inverse_chart_smooth := F.atlas.inverse_smooth
  radius₁ := F.radius₁
  radius₂ := F.radius₂
  radius_pos₁ := F.radius_pos₁
  radius_pos₂ := F.radius_pos₂
  flow₁ := F.flow₁
  flow₂ := F.flow₂
  flow_law₁ := (metricNormalGeodesicFlow_iff_source D F.model₁ F.radius₁ F.flow₁).mp F.flow_law₁
  flow_law₂ := (metricNormalGeodesicFlow_iff_source D F.model₂ F.radius₂ F.flow₂).mp F.flow_law₂
  pair := fun x => pairedNormalChartToSource D F.atlas F.model₁ F.model₂
    F.model_smooth₁ F.model_smooth₂ F.flow₁ F.flow₂ x (F.pair x)

theorem originalFamilyNormalJetsMatch_toSource
    (D : SmoothBoundedDomain (m+1)) (g₁ g₂ : MatrixField (m+1))
    (F : OriginalInwardNormalFamily D g₁ g₂) (h : OriginalFamilyNormalJetsMatch F) :
    let Fs := originalInwardNormalFamilyToSource D g₁ g₂ F; letI : Boundary.C1ExtensionAtlas (m+1) ((toSourceDomain D).carrier : Set (Space (m+1))) := Fs.atlas;
    ∀ x : frontier (D.carrier : Set (Space (m+1))),
      FaceRoomInwardNormalMetricJetsAgree g₁ g₂ (Fs.pair x).e₁ (Fs.pair x).e₂
        (Fs.pair x).S
        (flatProjection (Fs.atlas.chart (Fs.pair x).chartIndex (x : Space (m+1)))) := by
  dsimp only
  intro x
  obtain ⟨O,hO,hxO,hOS,hJets⟩ := h x
  refine ⟨O,hO,?_,hOS,?_⟩
  · exact hxO
  · intro k y hy
    have hUpper : WeightedCalderon.InterfaceGluing.upperJetHalfSpace (CalderonN.X m) =
        {q : Space m×ℝ | 0≤q.2} := by
      ext q
      simp [WeightedCalderon.InterfaceGluing.upperJetHalfSpace]
    simpa only [normalCoordinateMetric_eq_source,originalInwardNormalFamilyToSource,
      pairedNormalChartToSource,hUpper] using! hJets k y hy

theorem oneOriginalNormalJetAgreement_toSource
    (D : SmoothBoundedDomain (m+1)) (g₁ g₂ : MatrixField (m+1))
    (h : OneOriginalNormalJetAgreement D g₁ g₂) :
    OneOriginalInwardNormalMetricJetsAgree (toSourceDomain D) g₁ g₂ := by
  obtain ⟨F,hF⟩ := h
  exact ⟨originalInwardNormalFamilyToSource D g₁ g₂ F,
    originalFamilyNormalJetsMatch_toSource D g₁ g₂ F hF⟩

end PalomarPaper
