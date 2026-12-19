module
public import SourceNormalChartInsideOpen
public import ActualMatrixClassicalQuantizationNearCompact
/-! ANY actual bounded symmetric physical form with an actual smooth
comparison-kernel difference has its genuine full classical symbol
near EVERY source boundary point in ANY relatively open eta=1 patch.
The normal chart and global total forward/inverse maps are constructed,
then all Poisson solves/Schwartz quantization/homogeneous coefficients
are constructed. This reusable implication is applied to the actual
source DN forms by the following source assemblies. Codex AI;
attributed normal-chart, metric, native Poisson and Fourier proofs reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set MeasureTheory TopologicalSpace CalderonN CalderonPaper
open CalderonPatch CalderonPatch.BoundaryLayer
open WeightedCalderon.WeakProblem WeightedCalderon.ConductivityMetric
open WeightedCalderon.DistributionRegularity
open SobolevSpace SobolevSpace.GraphSpace SobolevSpace.Trace.C1
open scoped ContDiff Sobolev ENNReal SchwartzMap FourierTransform Distributions
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}
local instance : NeZero (n+1) := ⟨by omega⟩

theorem exists_actual_matrix_classical_symbol_at_boundary_point
    (D : SmoothBoundedDomain (n+1))
    (A : MetricField (n+1)) (hA : SmoothMetric univ A)
    (θ : 𝓓((⊤ : Opens (Space (n+1))),ℝ))
    (T : BoundaryData D 2 →L[ℝ] StrongDual ℝ (BoundaryData D 2))
    (hSymT : ∀ F G,T F G=T G F)
    (K : Space (n+1) × Space (n+1) → ℝ)
    (hK : ContDiff ℝ ∞ K) (hKc : HasCompactSupport K)
    {β : ℝ} (hUE0 : AEUniformlyElliptic
      (w1MatrixBase (globalSmoothTensorGraph D A hA 1)) β)
    (hDifference : physicalBoundaryLocalizeForm D θ (T-matrixPhysicalBoundaryForm D
      (w1MatrixBase (globalSmoothTensorGraph D A hA 1)) hUE0)=
        physicalSmoothKernelBoundaryForm D K hK hKc)
    (P : X (n+1)) (hP : P∈frontier (D.carrier : Set (X (n+1))))
    (O : Set (X (n+1))) (hO : IsOpen O) (hPO : P∈O)
    (hOne : ∀ x∈frontier (D.carrier : Set (X (n+1)))∩O,θ.toFun x=1) :
    ∃ (E : OpenPartialHomeomorph (X (n+1)) (X (n+1))) (q : X (n+1))
      (hE : ContDiff ℝ ∞ E) (hEi : ContDiff ℝ ∞ E.symm)
      (hBs : Bornology.IsBounded E.source)
      (hSide : ∀ z∈E.source,E z∈(D.carrier : Set (X (n+1))) ↔ 0<z 0)
      (hG : SmoothMetric E.source (pullbackMetric (matrixPrincipalMetric A) E))
      (hN : HasNormalMetricBlock 0 (pullbackMetric (matrixPrincipalMetric A) E) E.source),
      q∈E.source ∧ E q=P ∧ P∈E.target ∧ E.target⊆O ∧ q 0=0 ∧
      ∀ (Y : Set (X n)) (hY : IsCompact Y)
        (hYFace : Y⊆{y | signedLayerCoordinates (y,(0:ℝ))∈E.source}),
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
  obtain ⟨E,q,hq,hEq,hPT,hET,hq0,hBs,hBt,hE,hEi,hSide,hG,hN⟩ :=
    exists_source_smooth_total_first_normal_chart_inside_open D (matrixPrincipalMetric A)
      (matrixPrincipalMetric_smooth A hA) P hP O hO hPO
  refine ⟨E,q,hE,hEi,hBs,hSide,hG,hN,hq,hEq,hPT,hET,hq0,?_⟩
  intro Y hY hYFace
  exact exists_actual_matrix_classical_quantization_near_compact
    D A hA E hE hEi hBs hSide hG hN Y hY hYFace θ
      (fun x hx => hOne x ⟨hx.1,hET hx.2⟩) T hSymT K hK hKc hUE0 hDifference

end WeightedCalderon.GreenSource
