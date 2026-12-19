module
public import PhysicalKernelPerturbedQuantization
public import ActualClassicalDNAppendedChart
public import ClassicalSymbolSmoothingPerturbation
public import MatrixPhysicalWitnessIndependence
public import ExistsActualUncutMatrixNormalDriftDNClassicalSymbol

/-! The actual smooth comparison Poisson source and its complete classical
expansion are CONSTRUCTED, then joined to a literal smooth-kernel difference
on the SAME physical H1 Schwartz boundary input. Every homogeneous coefficient
is retained, including the actual inverse 2*pi frequency dilation.
The given difference is an ordinary equality of the actual physical forms;
no caller Poisson, symbol, remainder or quantization certificate is used.
Original nonlinear smoothness and comparison matching are not inferred.
Codex AI; attributed native solves, normal atlas and Fourier proofs reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set MeasureTheory TopologicalSpace CalderonN CalderonPaper
open CalderonPatch CalderonPatch.BoundaryLayer
open WeightedCalderon.WeakProblem WeightedCalderon.ConductivityMetric
open WeightedCalderon.DistributionRegularity
open SobolevSpace SobolevSpace.GraphSpace SobolevSpace.Trace.C1
open scoped ContDiff Sobolev ENNReal SchwartzMap FourierTransform Distributions
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}
local instance : NeZero (n+1) := ⟨by omega⟩

theorem exists_actual_matrix_classical_operator_of_smooth_kernel_difference
    (D : SmoothBoundedDomain (n+1))
    (A : MetricField (n+1)) (hA : SmoothMetric univ A)
    (E : OpenPartialHomeomorph (X (n+1)) (X (n+1)))
    (hE : ContDiff ℝ ∞ E) (hEi : ContDiff ℝ ∞ E.symm)
    (hBs : Bornology.IsBounded E.source)
    (hSide : ∀ z∈E.source,E z∈(D.carrier : Set (X (n+1))) ↔ 0<z 0)
    (hG : SmoothMetric E.source (pullbackMetric (matrixPrincipalMetric A) E))
    (hN : HasNormalMetricBlock 0 (pullbackMetric (matrixPrincipalMetric A) E)
      E.source)
    (χf : ContDiffBump (0:X n)) (hχsmall : χf.rOut<(1/2:ℝ))
    (σ : X n → ℝ) (hσ : ContDiff ℝ ∞ σ) (hσc : HasCompactSupport σ)
    (hσV : tsupport σ⊆{y | signedLayerCoordinates (y,(0:ℝ))∈E.source})
    (η : ContDiffBump (0:ℝ))
    (hTube : tsupport (fun y => (σ y:ℂ)) ×ˢ Icc (-η.rOut) η.rOut⊆
      signedLayerCoordinates ⁻¹' E.source)
    (ρ0 : X n → ℝ) (hρ0 : ContDiff ℝ ∞ ρ0)
    (hρ0c : HasCompactSupport ρ0)
    (hρ0V : tsupport ρ0⊆{y | signedLayerCoordinates (y,(0:ℝ))∈E.source})
    (T : BoundaryData D 2 →L[ℝ] StrongDual ℝ (BoundaryData D 2))
    (hSymT : ∀ F G,T F G=T G F)
    (K : Space (n+1) × Space (n+1) → ℝ)
    (hK : ContDiff ℝ ∞ K) (hKc : HasCompactSupport K)
    {β : ℝ} (hUE0 : AEUniformlyElliptic
      (w1MatrixBase (globalSmoothTensorGraph D A hA 1)) β)
    (hDifference : T-matrixPhysicalBoundaryForm D
      (w1MatrixBase (globalSmoothTensorGraph D A hA 1)) hUE0=
        physicalSmoothKernelBoundaryForm D K hK hKc) :
    let C := actualNormalDriftParametricLayerCoefficients E.open_source
      (pullbackMetric (matrixPrincipalMetric A) E) hG
      (matrixChartFirstCoefficient A E)
      (matrixChartFirstCoefficient_contDiffOn A hA E hE hEi hG)
    let b0 := frequencyCutoffAmplitude χf (fun y => (σ y:ℂ))
    let τ := physicalSimplePlaneLift E
      (fun q : X n × X n => (σ q.2:ℂ)) η 1
    ∃ (α : ℝ) (hUE : AEUniformlyElliptic
        (w1MatrixBase (globalSmoothTensorGraph D A hA 1)) α)
      (Wr : PhysicalPoissonComponent D A hA hUE E τ Complex.reCLM)
      (Wi : PhysicalPoissonComponent D A hA hUE E τ Complex.imCLM)
      (B : Boundary.C1ExtensionAtlas (n+1) (D.carrier : Set (Space (n+1))))
      (j : Fin B.N) (a : X n × X n → ℂ),
      letI : Boundary.C1ExtensionAtlas (n+1) (D.carrier : Set (Space (n+1))) := B
      let s := physicalCanonicalDNPlaneSymbol D A E Wr.solution Wi.solution
      let s' := fun y ν => s y ν+a (y,(2*Real.pi)⁻¹ • ν)
      OscillatoryKernel.IsSmoothingSymbol a ∧
      (B.chart j).source=E.target ∧
      ContDiff ℝ ∞ (B.chart j) ∧ ContDiff ℝ ∞ (B.chart j).symm ∧
      (∀ y : X n,chartBoundaryParametrization (m := n) (Ω := D.carrier) j y=
        E (signedLayerCoordinates (y,(0:ℝ)))) ∧
      chartBoundaryParameterDomain (m := n) (Ω := D.carrier) j=
        {y | signedLayerCoordinates (y,(0:ℝ))∈E.source} ∧
      PhysicalFormLocalChartQuantization D T E (fun y => (σ y:ℂ)) η B j ρ0 s' ∧
      (∀ Y : Set (X n),IsCompact Y →
        Y⊆{y | signedLayerCoordinates (y,(0:ℝ))∈E.source} →
        ∃ H : CompactClassicalAngularSymbol
          {y | signedLayerCoordinates (y,(0:ℝ))∈E.source} Y 1 s',
          H.coefficient=homogeneousAngularCoefficient
            (fun k y ν => physicalMatrixTraceCoefficient E
              A C b0 k (ν,y))) ∧
      ∀ f : 𝓢(X n,ℂ),
        ContDiffOn ℝ ∞ (physicalSymbolQuantization s' f)
          {y | signedLayerCoordinates (y,(0:ℝ))∈E.source} ∧
        ∀ y∈{y | signedLayerCoordinates (y,(0:ℝ))∈E.source},
          Integrable (fun ξ : X n =>
            Complex.exp (Complex.I*(inner ℝ ξ ((2*Real.pi) • y):ℂ))*
              s' y ((2*Real.pi) • ξ)*(𝓕 f) ξ) := by
  dsimp only
  have hζs : ContDiff ℝ ∞ (fun y => (σ y:ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hσ
  have hζc : HasCompactSupport (fun y => (σ y:ℂ)) :=
    BoundaryRapid.hasCompactSupport_of_zero_off_compact (tsupport σ) hσc _
      (fun y hy => by rw [image_eq_zero_of_notMem_tsupport hy]; rfl)
  let ζ : 𝓓((⊤ : Opens (X n)),ℂ) :=
    ⟨(fun y => (σ y:ℂ)),hζs,hζc,subset_univ _⟩
  have hζV : tsupport ζ.toFun⊆
      {y | signedLayerCoordinates (y,(0:ℝ))∈E.source} :=
    (tsupport_comp_subset (g := fun t : ℝ => (t:ℂ)) (by simp) σ).trans hσV
  obtain ⟨α,hUE,Wr,Wi,hSymbol⟩ :=
    exists_actual_uncut_matrix_normal_drift_DN_classical_symbol
      D A hA E hE hEi hSide hG hN χf ζ hζV η hTube hχsmall
  let s := physicalCanonicalDNPlaneSymbol D A E Wr.solution Wi.solution
  have hClass : ∀ Y : Set (X n),IsCompact Y →
      Y⊆{y | signedLayerCoordinates (y,(0:ℝ))∈E.source} →
      Nonempty (CompactClassicalAngularSymbol
        {y | signedLayerCoordinates (y,(0:ℝ))∈E.source} Y 1 s) := by
    intro Y hY hYV
    obtain ⟨H,_⟩ := hSymbol Y hY (fun y hy => hYV hy)
    exact ⟨H⟩
  obtain ⟨B,j,_hChart,hSource,he,hs,hParam,hV,hComparison⟩ :=
    exists_classical_DN_quantization_with_actual_appended_chart
      D A hA hUE E hE hEi hBs hSide (fun y => (σ y:ℂ))
        hζs hζc η hTube Wr Wi hClass
  letI : Boundary.C1ExtensionAtlas (n+1) (D.carrier : Set (Space (n+1))) := B
  have hDifferenceA : T-matrixPhysicalBoundaryForm D
      (w1MatrixBase (globalSmoothTensorGraph D A hA 1)) hUE=
      physicalSmoothKernelBoundaryForm D K hK hKc := by
    rw [matrixPhysicalBoundaryForm_witness_independent D _ hUE hUE0]
    exact hDifference
  have hClassB : ∀ Y : Set (X n),IsCompact Y →
      Y⊆(@chartBoundaryParameterDomain n (D.carrier : Set (Space (n+1))) B j) →
      Nonempty (CompactClassicalAngularSymbol
        (@chartBoundaryParameterDomain n (D.carrier : Set (Space (n+1))) B j) Y 1 s) := by
    intro Y hY hYV
    simpa only [hV] using hClass Y hY (by simpa only [hV] using hYV)
  obtain ⟨a,ha,hQuant⟩ := exists_kernel_perturbed_physical_quantization
    D A hA hUE E hEi hSide j he hs hSource hParam hV σ hσ hσc
      (by simpa only [hV] using hσV) η hTube s hComparison hClassB
        T hSymT K hK hKc hDifferenceA ρ0 hρ0 hρ0c
          (by simpa only [hV] using hρ0V)
  have hFace : IsOpen {y | signedLayerCoordinates (y,(0:ℝ))∈E.source} := by
    rw [←hV]
    exact @isOpen_chartBoundaryParameterDomain n
      (D.carrier : Set (Space (n+1))) B j
  have hNew : ∀ Y : Set (X n),IsCompact Y →
      Y⊆{y | signedLayerCoordinates (y,(0:ℝ))∈E.source} →
      ∃ H : CompactClassicalAngularSymbol
        {y | signedLayerCoordinates (y,(0:ℝ))∈E.source} Y 1
        (fun y ν => s y ν+a (y,(2*Real.pi)⁻¹ • ν)),
        H.coefficient=homogeneousAngularCoefficient
          (fun k y ν => physicalMatrixTraceCoefficient E
            A
            (actualNormalDriftParametricLayerCoefficients E.open_source
              (pullbackMetric (matrixPrincipalMetric A) E) hG
              (matrixChartFirstCoefficient A E)
              (matrixChartFirstCoefficient_contDiffOn A hA E hE hEi hG))
            (frequencyCutoffAmplitude χf (fun y => (σ y:ℂ))) k (ν,y)) := by
    intro Y hY hYV
    obtain ⟨H,hCoeff⟩ := hSymbol Y hY (fun y hy => hYV hy)
    obtain ⟨H',hSame⟩ := OscillatoryKernel.classical_symbol_add_scaled_smoothing
      hFace hYV H a ha (2*Real.pi)⁻¹ (inv_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero))
    exact ⟨H',hSame.trans hCoeff⟩
  refine ⟨α,hUE,Wr,Wi,B,j,a,ha,hSource,he,hs,hParam,hV,hQuant,hNew,?_⟩
  intro f
  have hNewClass : ∀ Y : Set (X n),IsCompact Y →
      Y⊆{y | signedLayerCoordinates (y,(0:ℝ))∈E.source} →
      Nonempty (CompactClassicalAngularSymbol
        {y | signedLayerCoordinates (y,(0:ℝ))∈E.source} Y 1
        (fun y ν => s y ν+a (y,(2*Real.pi)⁻¹ • ν))) := by
    intro Y hY hYV
    obtain ⟨H,_⟩ := hNew Y hY hYV
    exact ⟨H⟩
  exact ⟨physicalSymbolQuantization_contDiffOn hFace hNewClass f,
    physicalSymbolQuantization_frequency_integrableOn hFace hNewClass f⟩

end WeightedCalderon.GreenSource
