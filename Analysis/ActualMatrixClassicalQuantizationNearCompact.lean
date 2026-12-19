module
public import ActualLocalizedMatrixClassicalOperator
public import ActualPhysicalDNChartLocalizers

/-! Input/output plateaus equal to one on an open neighborhood of ANY given
compact normal-face set are CONSTRUCTED with a genuine normal tube, before
all Poisson witnesses, frequencies and Schwartz inputs.
The actual smooth comparison Poisson source and its complete classical
expansion are CONSTRUCTED, then joined to a literal smooth-kernel difference
on the SAME physical H1 Schwartz boundary input. Every homogeneous coefficient
is retained, including the actual inverse 2*pi frequency dilation.
The given difference is an ordinary equality of the cutoff physical forms;
that cutoff equals one on the true frontier in the actual chart.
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

theorem exists_actual_matrix_classical_quantization_near_compact
    (D : SmoothBoundedDomain (n+1))
    (A : MetricField (n+1)) (hA : SmoothMetric univ A)
    (E : OpenPartialHomeomorph (X (n+1)) (X (n+1)))
    (hE : ContDiff ℝ ∞ E) (hEi : ContDiff ℝ ∞ E.symm)
    (hBs : Bornology.IsBounded E.source)
    (hSide : ∀ z∈E.source,E z∈(D.carrier : Set (X (n+1))) ↔ 0<z 0)
    (hG : SmoothMetric E.source (pullbackMetric (matrixPrincipalMetric A) E))
    (hN : HasNormalMetricBlock 0 (pullbackMetric (matrixPrincipalMetric A) E)
      E.source)
    (Y : Set (X n)) (hY : IsCompact Y)
    (hYFace : Y⊆{y | signedLayerCoordinates (y,(0:ℝ))∈E.source})
    (θ : 𝓓((⊤ : Opens (Space (n+1))),ℝ))
    (hθ : ∀ x∈frontier (D.carrier : Set (Space (n+1)))∩E.target,θ.toFun x=1)
    (T : BoundaryData D 2 →L[ℝ] StrongDual ℝ (BoundaryData D 2))
    (hSymT : ∀ F G,T F G=T G F)
    (K : Space (n+1) × Space (n+1) → ℝ)
    (hK : ContDiff ℝ ∞ K) (hKc : HasCompactSupport K)
    {β : ℝ} (hUE0 : AEUniformlyElliptic
      (w1MatrixBase (globalSmoothTensorGraph D A hA 1)) β)
    (hDifference : physicalBoundaryLocalizeForm D θ (T-matrixPhysicalBoundaryForm D
      (w1MatrixBase (globalSmoothTensorGraph D A hA 1)) hUE0)=
        physicalSmoothKernelBoundaryForm D K hK hKc) :
    ∃ (σ : X n → ℝ) (V : Set (X n))
      (η : ContDiffBump (0:ℝ)) (χf : ContDiffBump (0:X n)),
      ContDiff ℝ ∞ σ ∧ HasCompactSupport σ ∧
      tsupport σ⊆{y | signedLayerCoordinates (y,(0:ℝ))∈E.source} ∧
      IsOpen V ∧ Y⊆V ∧ V⊆{y | signedLayerCoordinates (y,(0:ℝ))∈E.source} ∧
      (∀ y∈V,σ y=1) ∧
      tsupport (fun y => (σ y:ℂ)) ×ˢ Icc (-η.rOut) η.rOut⊆
        signedLayerCoordinates ⁻¹' E.source ∧
      χf.rOut<(1/2:ℝ) ∧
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
      PhysicalFormLocalChartQuantization D T E (fun y => (σ y:ℂ)) η B j σ s' ∧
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
  obtain ⟨σ,V,η,χf,hσ,hσc,hσV,hV,hYV,hVFace,hOne,hTube,hχsmall⟩ :=
    exists_actual_physical_DN_chart_localizers E Y hY hYFace
  refine ⟨σ,V,η,χf,hσ,hσc,hσV,hV,hYV,hVFace,hOne,hTube,hχsmall,?_⟩
  exact exists_actual_matrix_classical_operator_of_localized_kernel_difference
    D A hA E hE hEi hBs hSide hG hN χf hχsmall σ hσ hσc hσV
      η hTube σ hσ hσc hσV θ hθ T hSymT K hK hKc hUE0 hDifference

end WeightedCalderon.GreenSource
