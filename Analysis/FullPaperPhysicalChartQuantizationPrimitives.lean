module
public import production_contract_full.PhysicalChartQuantizationVocabulary
public import FullPaperBoundaryAtlasSourceBridge
public import FullPaperClassicalSymbolSourceBridge
public import PhysicalBoundaryFormChartQuantization
public import PhysicalSchwartzTraceIdentification
/-! Exact actual chart/Schwartz primitives for the pure operator formula.
Codex AI; attributed native zero extension, first-normal coordinates,
true surface derivative and Mathlib calculus/Fourier formulas are reused. -/
@[expose] public noncomputable section
namespace PalomarPaper
open Set MeasureTheory WeightedCalderon
open WeightedCalderon.GreenSource SobolevSpace SobolevSpace.Trace.C1
open SobolevSpace.Boundary.Geometry.SurfaceMeasure
open CalderonPatch.BoundaryLayer
open scoped ContDiff ENNReal SchwartzMap
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem firstNormalEmbedding_eq_native {m : ℕ} :
    (firstNormalEmbedding : Space m × ℝ → Space (m+1)) = signedLayerCoordinates := rfl

theorem firstNormalTangential_eq_native {m : ℕ} (x : Space (m+1)) :
    firstNormalTangential x=(signedLayerCoordinates.symm x).1 := rfl

theorem compactSchwartzBoundaryLift_eq_native {m : ℕ}
    (E : OpenPartialHomeomorph (Space (m+1)) (Space (m+1)))
    (zeta : Space m → ℂ) (eta : ℝ → ℝ) (f : 𝓢(Space m,ℂ)) :
    compactSchwartzBoundaryLift E zeta eta f =
      physicalCompactSchwartzBoundaryLift E zeta eta f := by
  have hzero (z : Space (m+1)) :
      nativeSimplePlaneLift (fun q : Space m × Space m => zeta q.2) eta 1 (0,z) =
        (eta (z 0) : ℂ)*zeta (firstNormalTangential z) := by
    simp only [nativeSimplePlaneLift,ParametricLayerCoefficients.planePhase,
      PiLp.zero_apply,zero_mul,Finset.sum_const_zero,zero_div,
      Complex.ofReal_zero,mul_zero,Complex.exp_zero,mul_one]
    all_goals rfl
  funext x
  unfold compactSchwartzBoundaryLift physicalCompactSchwartzBoundaryLift
    physicalSimplePlaneLift physicalChartZeroExtension
  simp only [Function.comp_apply,hzero]
  all_goals rfl

theorem boundaryChartParametrization_eq_native {m : ℕ}
    (D : SmoothBoundedDomain (m+1)) (A : SmoothBoundaryAtlas D) (i : Fin A.N) :
    boundaryChartParametrization D A i =
      @chartBoundaryParametrization m (D.carrier : Set (Space (m+1)))
        (smoothBoundaryAtlasToNative D A) i := by
  funext y
  exact congrArg (A.chart i).symm (boundaryFlatEmbedding_eq_native y)

theorem boundaryChartParameterDomain_eq_native {m : ℕ}
    (D : SmoothBoundedDomain (m+1)) (A : SmoothBoundaryAtlas D) (i : Fin A.N) :
    boundaryChartParameterDomain D A i =
      @chartBoundaryParameterDomain m (D.carrier : Set (Space (m+1)))
        (smoothBoundaryAtlasToNative D A) i := by
  ext y
  simp only [boundaryChartParameterDomain,chartBoundaryParameterDomain,
    boundaryFlatEmbedding_eq_native]
  rfl

theorem boundaryChartSurfaceJacobian_eq_native {m : ℕ}
    (D : SmoothBoundedDomain (m+1)) (A : SmoothBoundaryAtlas D)
    (i : Fin A.N) (y : Space m) :
    boundaryChartSurfaceJacobian D A i y =
      @chartBoundaryJacobian m (D.carrier : Set (Space (m+1)))
        (smoothBoundaryAtlasToNative D A) i y := by
  let L : Space m →L[ℝ] Space (m+1) := flatEmbeddingContinuousLinearMap
  have hp : boundaryChartParametrization D A i = (A.chart i).symm ∘
      (flatEmbedding : Space m → Space (m+1)) := by
    funext z
    exact congrArg (A.chart i).symm (boundaryFlatEmbedding_eq_native z)
  have hd : fderiv ℝ ((A.chart i).symm ∘
      (flatEmbedding : Space m → Space (m+1))) y =
      (fderiv ℝ (A.chart i).symm (flatEmbedding y)).comp L := by
    have houter := ((A.inverse_smooth i).differentiable (by simp)
      (flatEmbedding y)).hasFDerivAt
    exact (houter.comp y L.hasFDerivAt).fderiv
  change (fderiv ℝ (boundaryChartParametrization D A i) y).toLinearMap.normDet =
    ((fderiv ℝ (A.chart i).symm (flatEmbedding y)).comp L).toLinearMap.normDet
  exact congrArg (fun T : Space m →L[ℝ] Space (m+1) => T.toLinearMap.normDet)
    ((congrArg (fun F : Space m → Space (m+1) => fderiv ℝ F y) hp).trans hd)

theorem compactSchwartzBoundaryLift_smooth_compact {m : ℕ}
    (E : OpenPartialHomeomorph (Space (m+1)) (Space (m+1)))
    (hEi : ContDiff ℝ ∞ E.symm) (zeta : Space m → ℂ)
    (hzeta : ContDiff ℝ ∞ zeta) (hzetac : HasCompactSupport zeta)
    (eta : ContDiffBump (0 : ℝ))
    (hTube : tsupport zeta ×ˢ Set.Icc (-eta.rOut) eta.rOut ⊆
      firstNormalEmbedding ⁻¹' E.source) (f : 𝓢(Space m,ℂ)) :
    ContDiff ℝ ∞ (compactSchwartzBoundaryLift E zeta eta f) ∧
      HasCompactSupport (compactSchwartzBoundaryLift E zeta eta f) := by
  have hTubeNative : tsupport zeta ×ˢ Set.Icc (-eta.rOut) eta.rOut ⊆
      signedLayerCoordinates ⁻¹' E.source := by
    simpa only [firstNormalEmbedding_eq_native] using hTube
  simpa only [compactSchwartzBoundaryLift_eq_native] using
    physicalCompactSchwartzBoundaryLift_smooth_compact E hEi zeta hzeta hzetac eta hTubeNative f

end PalomarPaper
end
