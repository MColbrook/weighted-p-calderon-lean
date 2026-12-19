module
public import production_contract_full.NormalJetBoundaryVocabulary
public import FullPaperBoundaryAtlasSourceBridge
public import FullPaperLocalGreenScalingSourceBridge
public import OriginalInwardMetricNormalFamily
/-! Actual formula and genuine ODE bridges for the pure original normal family.
Coordinates and full derivatives are literal; no geodesic, side or normal
agreement certificate is inserted into the comparison theorem.
Codex AI; attributed real normal flow, intrinsic normal and atlas calculus. -/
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

theorem boundaryFlatProjection_eq_source (z : Space (m+1)) :
    boundaryFlatProjection z=flatProjection z := rfl

theorem normalJoin_eq_source (q : Space m×ℝ) :
    normalJoin q=CalderonPatch.BoundaryLayer.signedLayerCoordinates q := rfl

theorem normalAmbientMap_eq_source
    (e : OpenPartialHomeomorph (Space m×ℝ) (Space (m+1))) :
    normalAmbientMap e=(ambientNormalChart e : Space (m+1)→Space (m+1)) := rfl

theorem normalCoordinateMetric_eq_source
    (g : MatrixField (m+1))
    (e : OpenPartialHomeomorph (Space m×ℝ) (Space (m+1))) :
    normalCoordinateMetric g e=
      fun q => CalderonN.pullbackMetric g (ambientNormalChart e)
        (CalderonPatch.BoundaryLayer.signedLayerCoordinates q) := by
  funext q
  rw [normalCoordinateMetric,pullbackMetric_eq_source,
    normalAmbientMap_eq_source,normalJoin_eq_source]

theorem normalGeodesicSpray_eq_source {n : ℕ} (g : MatrixField n)
    (q : NormalGeodesicPhase n) :
    normalGeodesicSpray g q=CalderonN.geodesicSpray (fun _ => g) q := by
  simp only [normalGeodesicSpray,CalderonN.geodesicSpray,
    CalderonN.connection,metricChristoffel_eq_source]

theorem metricNormalGeodesicFlow_iff_source
    (D : SmoothBoundedDomain (m+1)) (g : MatrixField (m+1)) (r : ℝ)
    (F : NormalGeodesicPhase (m+1)→ℝ→NormalGeodesicPhase (m+1)) :
    MetricNormalGeodesicFlow D g r F ↔
      CalderonN.GeodesicFlowOn (fun _ => g)
        (({0} : Set ℝ)×ˢfrontier (D.carrier : Set (Space (m+1)))) r F := by
  constructor
  · intro h
    refine ⟨h.smooth,h.initial,?_,h.parameter,?_,?_⟩
    · rintro ⟨l,x⟩ hp t
      have hl : l=0 := hp.1
      subst l
      exact h.stationary x hp.2 t
    · rintro ⟨l,x⟩ hp v hv t ht
      have hl : l=0 := hp.1
      subst l
      simpa only [normalGeodesicSpray_eq_source] using h.derivative x hp.2 v hv t ht
    · rintro ⟨l,x⟩ hp v hv t ht
      have hl : l=0 := hp.1
      subst l
      simpa only [CalderonN.geodesicPhaseScale_apply] using h.radial x hp.2 v hv t ht
  · intro h
    refine ⟨h.smooth,h.initial,?_,h.parameter,?_,?_⟩
    · intro x hx t
      exact h.stationary (0,x) ⟨rfl,hx⟩ t
    · intro x hx v hv t ht
      simpa only [normalGeodesicSpray_eq_source] using
        h.derivative (0,x) ⟨rfl,hx⟩ v hv t ht
    · intro x hx v hv t ht
      simpa only [CalderonN.geodesicPhaseScale_apply] using
        h.radial (0,x) ⟨rfl,hx⟩ v hv t ht

theorem boundaryMetricNormal_eq_source
    (D : SmoothBoundedDomain (m+1)) (A : SmoothBoundaryAtlas D)
    (g : MatrixField (m+1)) (x : frontier (D.carrier : Set (Space (m+1))))
    (hg : (g (x : Space (m+1))).PosDef) :
    boundaryMetricNormal D A g x=
      sourceBoundaryMetricNormal (A := smoothBoundaryAtlasToNative D A) g x := by
  let i : Fin A.N := Classical.choose (A.cover x x.property)
  have hi : (x : Space (m+1))∈(A.chart i).source :=
    Classical.choose_spec (A.cover x x.property)
  have hSource := sourceBoundaryMetricNormal_eq_chart
    (A := smoothBoundaryAtlasToNative D A) g x hg i hi
  have hlast : PDE.Common.lastIndex (n := m+1)=Fin.last m :=
    Fin.ext (by simp [PDE.Common.lastIndex])
  simpa only [boundaryMetricNormal,physicalChartMetricNormal,
    CalderonPatch.positiveCoordinateNormal,CalderonN.inverseMetricColumn,
    smoothBoundaryAtlasToNative,pullbackMetric_eq_source,hlast,i] using! hSource.symm

theorem boundaryNormalEndpoint_eq_source
    (D : SmoothBoundedDomain (m+1)) (A : SmoothBoundaryAtlas D)
    (g : MatrixField (m+1)) (hg : SmoothPositiveMatrix univ g)
    (F : NormalGeodesicPhase (m+1)→ℝ→NormalGeodesicPhase (m+1)) :
    boundaryNormalEndpoint D A F g=
      sourceBoundarySharedNormalEndpoint (A := smoothBoundaryAtlasToNative D A) F g := by
  funext q
  simp only [boundaryNormalEndpoint,sourceBoundarySharedNormalEndpoint,
    CalderonN.geodesicEndpoint,
    boundaryMetricNormal_eq_source D A g q.1 (hg.2 q.1 (mem_univ _))]

theorem normalFaceCoordinates_eq_source
    (D : SmoothBoundedDomain (m+1)) (A : SmoothBoundaryAtlas D) (i : Fin A.N) :
    normalFaceCoordinates A i=
      sourceFrontierFaceCoordinates (A := smoothBoundaryAtlasToNative D A) i := by
  funext q
  simp only [normalFaceCoordinates,sourceFrontierFaceCoordinates,
    boundaryFlatProjection_eq_source,smoothBoundaryAtlasToNative]
  rfl

theorem normalChartFace_eq_source
    (D : SmoothBoundedDomain (m+1)) (A : SmoothBoundaryAtlas D) (i : Fin A.N) :
    normalChartFace A i=
      sourceSharedNormalFace (A := smoothBoundaryAtlasToNative D A) i := by
  funext y
  simp only [normalChartFace,sourceSharedNormalFace,
    boundaryFlatEmbedding_eq_native,smoothBoundaryAtlasToNative]
  rfl

end PalomarPaper
end
