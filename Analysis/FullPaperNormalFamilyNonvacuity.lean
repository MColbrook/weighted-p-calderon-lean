module
public import FullPaperOriginalNormalFamilySourceBridge
/-! Nonvacuity of the genuine pure normal-family vocabulary.
Actual smooth normal charts are constructed from relative smooth/SPD metrics,
then transferred by their literal atlas, geodesic and physical-side formulas.
Codex AI; no response, kernel, source or normal-jet agreement is assumed. -/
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

def pairedNormalChartOfSource
      (D : SmoothBoundedDomain (m+1)) (A : SmoothBoundaryAtlas D)
      (g₁ g₂ : MatrixField (m+1))
      (hg₁ : SmoothPositiveMatrix univ g₁) (hg₂ : SmoothPositiveMatrix univ g₂)
      (F₁ F₂ : NormalGeodesicPhase (m+1)→ℝ→NormalGeodesicPhase (m+1))
      (x : frontier (D.carrier : Set (Space (m+1))))
      (P : SourceNormalChartPair (A := smoothBoundaryAtlasToNative D A) g₁ g₂ F₁ F₂ x) :
      PairedNormalChart D A g₁ g₂ F₁ F₂ x := by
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
      rw [normalFaceCoordinates_eq_source D A]
      exact P.coordinate_image
    endpoint₁ := by
      simpa only [normalFaceCoordinates_eq_source,
        boundaryNormalEndpoint_eq_source D A g₁ hg₁ F₁] using P.endpoint₁
    endpoint₂ := by
      simpa only [normalFaceCoordinates_eq_source,
        boundaryNormalEndpoint_eq_source D A g₂ hg₂ F₂] using P.endpoint₂
    time_image_open₁ := by
      simpa only [boundaryNormalEndpoint_eq_source D A g₁ hg₁ F₁] using P.time_image_open₁
    time_image_open₂ := by
      simpa only [boundaryNormalEndpoint_eq_source D A g₂ hg₂ F₂] using P.time_image_open₂
    face₁ := by
      rw [normalChartFace_eq_source D A]
      exact P.face₁
    face₂ := by
      rw [normalChartFace_eq_source D A]
      exact P.face₂
    normal₁ := by simpa only [metricPair_eq_source] using P.normal₁
    normal₂ := by simpa only [metricPair_eq_source] using P.normal₂
    side₁ := P.side₁
    side₂ := P.side₂ }

def originalInwardNormalFamilyOfSource
    (D : SmoothBoundedDomain (m+1)) (g₁ g₂ : MatrixField (m+1))
    (F : OriginalInwardMetricNormalFamily (toSourceDomain D) g₁ g₂) :
    OriginalInwardNormalFamily D g₁ g₂ := by
  letI : Boundary.C1ExtensionAtlas (m+1) ((toSourceDomain D).carrier : Set (Space (m+1))) := F.atlas
  let A := smoothBoundaryAtlasFromNative D F.atlas F.chart_smooth F.inverse_chart_smooth
  have hP : ∀ x : frontier (D.carrier : Set (Space (m+1))),
      Nonempty (SourceNormalChartPair (A := smoothBoundaryAtlasToNative D A)
        F.model₁ F.model₂ F.flow₁ F.flow₂ x) := by
    intro x
    simpa only [A,smoothBoundaryAtlasToNative_fromNative] using
      (show Nonempty (SourceNormalChartPair (A := F.atlas) F.model₁ F.model₂ F.flow₁ F.flow₂ x) from ⟨F.pair x⟩)
  exact {
    room := F.room
    room_open := F.room_open
    frontier_subset := F.frontier_subset
    model₁ := F.model₁
    model₂ := F.model₂
    model_smooth₁ := F.model_smooth₁
    model_smooth₂ := F.model_smooth₂
    model_original₁ := F.model_original₁
    model_original₂ := F.model_original₂
    atlas := A
    radius₁ := F.radius₁
    radius₂ := F.radius₂
    radius_pos₁ := F.radius_pos₁
    radius_pos₂ := F.radius_pos₂
    flow₁ := F.flow₁
    flow₂ := F.flow₂
    flow_law₁ := (metricNormalGeodesicFlow_iff_source D F.model₁ F.radius₁ F.flow₁).mpr F.flow_law₁
    flow_law₂ := (metricNormalGeodesicFlow_iff_source D F.model₂ F.radius₂ F.flow₂).mpr F.flow_law₂
    pair := fun x => pairedNormalChartOfSource D A F.model₁ F.model₂
      F.model_smooth₁ F.model_smooth₂ F.flow₁ F.flow₂ x (Classical.choice (hP x)) }

theorem exists_original_inward_normal_family
    (D : SmoothBoundedDomain (m+1))
    (O : Set (Space (m+1))) (hO : IsOpen O)
    (hΓO : frontier (D.carrier : Set (Space (m+1)))⊆O)
    (g₁ g₂ : MatrixField (m+1))
    (hg₁ : ∀ i j,ContDiffOn ℝ ∞ (fun x => g₁ x i j)
      (closure (D.carrier : Set (Space (m+1)))∩O))
    (hg₂ : ∀ i j,ContDiffOn ℝ ∞ (fun x => g₂ x i j)
      (closure (D.carrier : Set (Space (m+1)))∩O))
    (hSym₁ : ∀ x∈closure (D.carrier : Set (Space (m+1)))∩O,(g₁ x).IsSymm)
    (hSym₂ : ∀ x∈closure (D.carrier : Set (Space (m+1)))∩O,(g₂ x).IsSymm)
    (hPos₁ : ∀ x∈frontier (D.carrier : Set (Space (m+1))),(g₁ x).PosDef)
    (hPos₂ : ∀ x∈frontier (D.carrier : Set (Space (m+1))),(g₂ x).PosDef) :
    ∃ F : OriginalInwardNormalFamily D g₁ g₂,F.room⊆O := by
  obtain ⟨F,hF⟩ := exists_actual_original_inward_metric_normal_family
    (toSourceDomain D) O hO hΓO g₁ g₂ hg₁ hg₂ hSym₁ hSym₂ hPos₁ hPos₂
  exact ⟨originalInwardNormalFamilyOfSource D g₁ g₂ F,hF⟩

end PalomarPaper
