module
public import FullPaperPhysicalChartQuantizationSourceBridge
/-! The physical formula depends on the actual selected source and boundary
parametrization, not on unrelated atlas charts. Transfer preserves the same
H1 Schwartz inputs before all output tests and the actual normDet Jacobian. -/
@[expose] public noncomputable section
namespace PalomarPaper
open Set MeasureTheory WeightedCalderon
open WeightedCalderon.GreenSource SobolevSpace SobolevSpace.Trace.C1
open SobolevSpace.Boundary.Geometry.SurfaceMeasure
open scoped ContDiff ENNReal SchwartzMap
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem physical_form_quantization_change_selected_geometry {m : ℕ}
    (D : SmoothBoundedDomain (m+1))
    (Q : WeakProblem.BoundaryData (toSourceDomain D) (2 : ℝ) →L[ℝ]
      StrongDual ℝ (WeakProblem.BoundaryData (toSourceDomain D) (2 : ℝ)))
    (E : OpenPartialHomeomorph (Space (m+1)) (Space (m+1)))
    (zeta : Space m → ℂ) (eta : ℝ → ℝ)
    (B : Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set (Space (m+1))))
    (j : Fin B.N) (A : SmoothBoundaryAtlas D) (i : Fin A.N)
    (hSource : (B.chart j).source=(A.chart i).source)
    (hParam : @chartBoundaryParametrization m (D.carrier : Set (Space (m+1))) B j=
      boundaryChartParametrization D A i)
    (hDomain : @chartBoundaryParameterDomain m (D.carrier : Set (Space (m+1))) B j=
      boundaryChartParameterDomain D A i)
    (rho0 : Space m → ℝ) (s : Space m → Space m → ℂ)
    (hNative : PhysicalFormLocalChartQuantization (toSourceDomain D) Q E zeta eta
      B j rho0 s) :
    PhysicalFormLocalChartQuantization (toSourceDomain D) Q E zeta eta
      (smoothBoundaryAtlasToNative D A) i rho0 s := by
  have hParamEq : @chartBoundaryParametrization m
      (D.carrier : Set (Space (m+1))) B j=
      @chartBoundaryParametrization m (D.carrier : Set (Space (m+1)))
        (smoothBoundaryAtlasToNative D A) i := by
    rw [hParam,←boundaryChartParametrization_eq_native]
  have hDomainEq : @chartBoundaryParameterDomain m
      (D.carrier : Set (Space (m+1))) B j=
      @chartBoundaryParameterDomain m (D.carrier : Set (Space (m+1)))
        (smoothBoundaryAtlasToNative D A) i := by
    rw [hDomain,←boundaryChartParameterDomain_eq_native]
  have hJac : @chartBoundaryJacobian m (D.carrier : Set (Space (m+1))) B j=
      @chartBoundaryJacobian m (D.carrier : Set (Space (m+1)))
        (smoothBoundaryAtlasToNative D A) i := by
    funext y
    let L : Space m →L[ℝ] Space (m+1) := flatEmbeddingContinuousLinearMap
    have hd : fderiv ℝ
        (@chartBoundaryParametrization m (D.carrier : Set (Space (m+1))) B j) y=
        (fderiv ℝ (B.chart j).symm (flatEmbedding y)).comp L := by
      have ho := ((B.chart_symm_contDiff j).differentiable (by decide)
        (flatEmbedding y)).hasFDerivAt
      exact (ho.comp y L.hasFDerivAt).fderiv
    calc
      _ = (fderiv ℝ
          (@chartBoundaryParametrization m (D.carrier : Set (Space (m+1))) B j)
          y).toLinearMap.normDet := by
        rw [hd]
        rfl
      _ = boundaryChartSurfaceJacobian D A i y := by rw [hParam]; rfl
      _ = _ := boundaryChartSurfaceJacobian_eq_native D A i y
  intro f
  obtain ⟨Ur,Ui,hUr,hUi,hOutput⟩ := hNative f
  refine ⟨Ur,Ui,hUr,hUi,?_⟩
  intro rho hrho hrhoc hSupp hOne
  obtain ⟨chi,hChi,hFace,hEquation⟩ :=
    hOutput rho hrho hrhoc (by rwa [hDomainEq]) hOne
  refine ⟨chi,?_,?_,?_⟩
  · change tsupport chi.toFun⊆(A.chart i).source
    simpa only [hSource] using hChi
  · simpa only [hDomainEq,hParamEq] using hFace
  · simpa only [hJac] using hEquation

end PalomarPaper
end
