module
public import production_contract_full.CommonClassicalBoundarySymbolStatements
public import FullPaperClassicalSymbolSubtraction
public import FullPaperChartQuantizationGeometryTransfer
public import FullPaperNormalChartSmoothAtlas
public import ActualMatrixClassicalSymbolNearPoint
public import ActualClassicalDNAppendedChart
public import MatrixBoundaryFormCoercivityIndependence
/-! A genuine local smooth-kernel difference constructs BOTH full operator
symbols in ONE actual smooth boundary atlas. Every homogeneous coefficient,
the actual canonical comparison solution and all Schwartz inputs are retained.
This auxiliary transports an actual difference; the final source theorem
constructs that difference from the original weighted variation. -/
@[expose] public noncomputable section
namespace PalomarPaper
open Set MeasureTheory WeightedCalderon CalderonN CalderonPaper
open WeightedCalderon.GreenSource WeightedCalderon.WeakProblem
open WeightedCalderon.ConductivityMetric
open SobolevSpace SobolevSpace.GraphSpace
open scoped ContDiff ENNReal Sobolev SchwartzMap FourierTransform InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 11000000
set_option maxRecDepth 26000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance : NeZero (m+1) := ⟨by omega⟩
local instance : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩

theorem commonClassicalBoundarySymbolAtPoint_of_native_difference
    (D : SmoothBoundedDomain (m+1))
    (A : MatrixField (m+1)) (hA : SmoothPositiveMatrix univ A)
    (theta : SmoothTest (⊤ : TopologicalSpace.Opens (Space (m+1))))
    (T : BoundaryData (toSourceDomain D) 2 →L[ℝ]
      StrongDual ℝ (BoundaryData (toSourceDomain D) 2))
    (hSym : ∀ F G,T F G=T G F)
    (K : Space (m+1) × Space (m+1) → ℝ)
    (hK : ContDiff ℝ ∞ K) (hKc : HasCompactSupport K)
    {beta : ℝ} (hUE0 : AEUniformlyElliptic
      (w1MatrixBase (globalSmoothTensorGraph (toSourceDomain D) A hA 1)) beta)
    (hDiff : physicalBoundaryLocalizeForm (toSourceDomain D) theta
      (T-matrixPhysicalBoundaryForm (toSourceDomain D)
        (w1MatrixBase (globalSmoothTensorGraph (toSourceDomain D) A hA 1)) hUE0)=
      physicalSmoothKernelBoundaryForm (toSourceDomain D) K hK hKc)
    (P : Space (m+1)) (hP : P∈frontier (D.carrier : Set (Space (m+1))))
    (O : Set (Space (m+1))) (hO : IsOpen O) (hPO : P∈O)
    (hOne : ∀ x∈frontier (D.carrier : Set (Space (m+1)))∩O,theta x=1) :
    CommonClassicalBoundarySymbolAtPoint D (boundaryH12FormOfNative D T)
      (boundaryH12FormOfNative D (matrixPhysicalBoundaryForm (toSourceDomain D)
        (w1MatrixBase (globalSmoothTensorGraph (toSourceDomain D) A hA 1)) hUE0)) P O := by
  obtain ⟨E,q,hE,hEi,hBs,hSide,hG,hN,hq,hEq,hPT,hEO,hq0,hFamily⟩ :=
    exists_actual_matrix_classical_symbol_at_boundary_point
      (toSourceDomain D) A hA theta T hSym K hK hKc hUE0 hDiff P hP O hO hPO hOne
  obtain ⟨atlas,i,_hChart,hSource,hParamRaw,hDomainRaw⟩ :=
    exists_pure_smooth_atlas_for_first_normal_chart D E hE hEi hBs hSide
  have hParam : ∀ y,boundaryChartParametrization D atlas i y=
      E (CalderonPatch.BoundaryLayer.signedLayerCoordinates (y,(0 : ℝ))) := by
    intro y
    simpa only [boundaryChartParametrization,normalJoin_eq_source] using hParamRaw y
  have hDomain : boundaryChartParameterDomain D atlas i=
      {y | CalderonPatch.BoundaryLayer.signedLayerCoordinates (y,(0 : ℝ))∈E.source} := by
    simpa only [boundaryChartParameterDomain,normalJoin_eq_source] using hDomainRaw
  unfold CommonClassicalBoundarySymbolAtPoint
  simp only [firstNormalEmbedding_eq_native]
  refine ⟨E,q,atlas,i,hE,hEi,hBs,hSide,hq,hEq,hPT,hEO,hq0,hSource,hParam,hDomain,?_⟩
  intro Y hY hYFace
  obtain ⟨sigma,V,eta,chif,hsigma,hSigmaC,hSupp,hV,hYV,hVF,hSigmaOne,hTube,hSmall,
      hConstructed⟩ := hFamily Y hY hYFace
  obtain ⟨alpha,hUE,Wr,Wi,B,j,a,hActual⟩ := hConstructed
  obtain ⟨ha,hBS,hBj,hBji,hBParam,hBDomain,hQuant,hClass,hRegular⟩ := hActual
  have hSigmaComplex : HasCompactSupport (fun y => (sigma y : ℂ)) := by
    simpa only [Function.comp_def] using!
      hSigmaC.comp_left (g := fun t : ℝ => (t : ℂ)) rfl
  let face : Set (Space m) :=
    {y | CalderonPatch.BoundaryLayer.signedLayerCoordinates (y,(0 : ℝ))∈E.source}
  let sbar := physicalCanonicalDNPlaneSymbol (toSourceDomain D) A E
    Wr.solution Wi.solution
  let s := fun y nu => sbar y nu+a (y,(2*Real.pi)⁻¹ • nu)
  have hFace : IsOpen face := E.open_source.preimage
    (CalderonPatch.BoundaryLayer.signedLayerCoordinates.continuous.comp
      (continuous_id.prodMk continuous_const))
  have hPair : ∀ Z : Set (Space m),IsCompact Z → Z⊆face →
      ∃ (H : CompactClassicalSymbol face Z 1 s)
        (Hbar : CompactClassicalSymbol face Z 1 sbar),
        H.coefficient=Hbar.coefficient := by
    intro Z hZ hZF
    obtain ⟨Hn,_hCoefficient⟩ := hClass Z hZ hZF
    let H := ofNativeCompactClassicalSymbol Hn
    obtain ⟨Hbar,hCoefficient⟩ := compactClassicalSymbol_sub_scaled_smoothing
      hFace hZF sbar a ha (2*Real.pi)⁻¹ (inv_ne_zero (by positivity)) H
    exact ⟨H,Hbar,hCoefficient.symm⟩
  have hClassBar : ∀ Z : Set (Space m),IsCompact Z → Z⊆face →
      Nonempty (CompactClassicalAngularSymbol face Z 1 sbar) := by
    intro Z hZ hZF
    obtain ⟨_H,Hbar,_hCoefficient⟩ := hPair Z hZ hZF
    exact ⟨toNativeCompactClassicalSymbol Hbar⟩
  obtain ⟨Bbar,jbar,_hBChart,hBbarS,_hBb,_hBbi,hBbarParam,hBbarDomain,hWeak⟩ :=
    exists_classical_DN_quantization_with_actual_appended_chart
      (toSourceDomain D) A hA hUE E hE hEi hBs hSide
      (fun y => (sigma y : ℂ))
      (Complex.ofRealCLM.contDiff.comp hsigma)
      hSigmaComplex eta hTube Wr Wi hClassBar
  have hComparisonNative : PhysicalFormLocalChartQuantization (toSourceDomain D)
      (matrixPhysicalBoundaryForm (toSourceDomain D)
        (w1MatrixBase (globalSmoothTensorGraph (toSourceDomain D) A hA 1)) hUE)
      E (fun y => (sigma y : ℂ)) eta Bbar jbar sigma sbar := by
    intro f
    obtain ⟨Ur,Ui,hUr,hUi,hOutput⟩ := hWeak f
    refine ⟨Ur,Ui,hUr,hUi,?_⟩
    intro rho hrho hrhoc hRhoSupp _hRhoOne
    exact hOutput rho hrho hrhoc hRhoSupp
  have hMatrixSame := matrixPhysicalBoundaryForm_independent_coercivity
    (toSourceDomain D)
    (w1MatrixBase (globalSmoothTensorGraph (toSourceDomain D) A hA 1)) hUE hUE0
  rw [hMatrixSame] at hComparisonNative
  have hOrigGeometry := physical_form_quantization_change_selected_geometry
    D T E (fun y => (sigma y : ℂ)) eta B j atlas i
    (hBS.trans hSource.symm) ((funext hBParam).trans (funext hParam).symm)
    (hBDomain.trans hDomain.symm) sigma s hQuant
  have hCompGeometry := physical_form_quantization_change_selected_geometry
    D (matrixPhysicalBoundaryForm (toSourceDomain D)
      (w1MatrixBase (globalSmoothTensorGraph (toSourceDomain D) A hA 1)) hUE0)
    E (fun y => (sigma y : ℂ)) eta Bbar jbar atlas i
    (hBbarS.trans hSource.symm) ((funext hBbarParam).trans (funext hParam).symm)
    (hBbarDomain.trans hDomain.symm) sigma sbar hComparisonNative
  have hTubePure : tsupport (fun y => (sigma y : ℂ)) ×ˢ Icc (-eta.rOut) eta.rOut⊆
      firstNormalEmbedding ⁻¹' E.source := by
    simpa only [firstNormalEmbedding_eq_native] using hTube
  have hOrigPure := formLocalChartQuantization_of_native D T E hEi
    (fun y => (sigma y : ℂ)) (Complex.ofRealCLM.contDiff.comp hsigma)
    hSigmaComplex eta hTubePure atlas i sigma s hOrigGeometry
  have hCompPure := formLocalChartQuantization_of_native D
    (matrixPhysicalBoundaryForm (toSourceDomain D)
      (w1MatrixBase (globalSmoothTensorGraph (toSourceDomain D) A hA 1)) hUE0)
    E hEi (fun y => (sigma y : ℂ)) (Complex.ofRealCLM.contDiff.comp hsigma)
    hSigmaComplex eta hTubePure atlas i sigma sbar hCompGeometry
  refine ⟨sigma,V,eta,s,sbar,a,hsigma,hSigmaC,hSupp,hV,hYV,hVF,hSigmaOne,hTube,
    ha,(fun y nu => rfl),hOrigPure,hCompPure,hPair,?_⟩
  intro f
  have hsbar := physicalSymbolQuantization_contDiffOn hFace hClassBar f
  have hIntbar := physicalSymbolQuantization_frequency_integrableOn hFace hClassBar f
  obtain ⟨hs,hInt⟩ := hRegular f
  refine ⟨hs,hsbar,?_⟩
  intro y hy
  exact ⟨hInt y hy,hIntbar y hy⟩

end PalomarPaper
end
