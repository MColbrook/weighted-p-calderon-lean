module
public import PhysicalCanonicalSymbolRegularity
public import PhysicalMatrixPoissonResponseSmoothness
public import PhysicalMatrixDriftTrialConormalExpansion
/-! Actual original matrix plane-symbol and computed coefficient smoothness in all dimensions; true density quotient, no symbol certificate. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set CalderonN CalderonPatch CalderonPatch.BoundaryLayer CalderonPaper
open WeightedCalderon.WeakProblem WeightedCalderon.ConductivityMetric
open WeightedCalderon.DistributionRegularity
open scoped ContDiff Topology Distributions
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}
local instance : NeZero (n+1) := ⟨by omega⟩

theorem physicalPairSolutionConormal_matrix_contDiffOn
    (D : SmoothBoundedDomain (n+1))
    (A : MetricField (n+1)) (hA : SmoothMetric univ A)
    (E : OpenPartialHomeomorph (X (n+1)) (X (n+1)))
    (hE : ContDiff ℝ ∞ E)
    (hEi : ContDiff ℝ ∞ E.symm)
    (hSide : ∀ z∈E.source,E z∈(D.carrier : Set (X (n+1))) ↔ 0<z 0)
    (hG : SmoothMetric E.source (pullbackMetric (matrixPrincipalMetric A) E))
    (hN : HasNormalMetricBlock 0
      (pullbackMetric (matrixPrincipalMetric A) E) E.source)
    {α : ℝ} (hUE : SobolevSpace.GraphSpace.AEUniformlyElliptic
      (w1MatrixBase (globalSmoothTensorGraph D A hA 1)) α)
    (τ : X n × X (n+1) → ℂ)
    (Wr : PhysicalPoissonComponent D A hA hUE E τ Complex.reCLM)
    (Wi : PhysicalPoissonComponent D A hA hUE E τ Complex.imCLM) :
    ContDiffOn ℝ ∞ (physicalPairSolutionConormal D A E Wr.solution Wi.solution)
      ((univ : Set (X n)) ×ˢ {y | signedLayerCoordinates (y,(0:ℝ))∈E.source}) := by
  have hr := physicalFamilyConormalTrace_matrix_contDiffOn_closure D A hA E hE hEi hSide hG hN
    (fun q => Wr.solution q.1 q.2)
    (physicalPoissonComponent_solution_relative_smooth D A hA hUE E τ _ Wr)
    (fun ν => (Wr.solution ν).contDiff)
  have hi := physicalFamilyConormalTrace_matrix_contDiffOn_closure D A hA E hE hEi hSide hG hN
    (fun q => Wi.solution q.1 q.2)
    (physicalPoissonComponent_solution_relative_smooth D A hA hUE E τ _ Wi)
    (fun ν => (Wi.solution ν).contDiff)
  exact realImagPair_contDiffOn hr hi

theorem physicalCanonicalDNPlaneSymbol_matrix_contDiffOn
    (D : SmoothBoundedDomain (n+1))
    (A : MetricField (n+1)) (hA : SmoothMetric univ A)
    (E : OpenPartialHomeomorph (X (n+1)) (X (n+1)))
    (hE : ContDiff ℝ ∞ E)
    (hEi : ContDiff ℝ ∞ E.symm)
    (hSide : ∀ z∈E.source,E z∈(D.carrier : Set (X (n+1))) ↔ 0<z 0)
    (hG : SmoothMetric E.source (pullbackMetric (matrixPrincipalMetric A) E))
    (hN : HasNormalMetricBlock 0
      (pullbackMetric (matrixPrincipalMetric A) E) E.source)
    {α : ℝ} (hUE : SobolevSpace.GraphSpace.AEUniformlyElliptic
      (w1MatrixBase (globalSmoothTensorGraph D A hA 1)) α)
    (τ : X n × X (n+1) → ℂ)
    (Wr : PhysicalPoissonComponent D A hA hUE E τ Complex.reCLM)
    (Wi : PhysicalPoissonComponent D A hA hUE E τ Complex.imCLM) :
    ContDiffOn ℝ ∞ (Function.uncurry (physicalCanonicalDNPlaneSymbol D A E Wr.solution Wi.solution))
      ({y | signedLayerCoordinates (y,(0:ℝ))∈E.source} ×ˢ (univ : Set (X n))) := by
  have hRead := physicalPairSolutionConormal_matrix_contDiffOn D A hA E hE hEi hSide hG hN hUE τ Wr Wi
  exact (((physicalPlaneDephase_contDiff 1).contDiffOn.mul hRead).comp
    (contDiff_snd.prodMk contDiff_fst).contDiffOn (fun q hq => ⟨mem_univ _,hq.1⟩))

theorem physicalMatrixTraceCoefficient_contDiffOn
    (E : OpenPartialHomeomorph (X (n+1)) (X (n+1)))
    (hE : ContDiff ℝ ∞ E) (hEi : ContDiff ℝ ∞ E.symm)
    (A : MetricField (n+1)) (hA : SmoothMetric univ A)
    (hg : SmoothMetric E.source (pullbackMetric (matrixPrincipalMetric A) E))
    (B : ParametricLayerCoefficients (n := n) (actualMetricLayerBase E.source))
    {K₀ : Set (X n × X n)} (hK₀ : IsClosed K₀)
    (a : X n × X n → ℂ) (ha : ContDiffOn ℝ ∞ a (actualMetricLayerBase E.source))
    (ha0 : ∀ q∉K₀,a q=0) (k : ℕ) :
    ContDiffOn ℝ ∞ (physicalMatrixTraceCoefficient E A B a k) (actualMetricLayerBase E.source) := by
  let Z := fun q : X n × X n => signedLayerCoordinates (q.2,(0:ℝ))
  have hZ : ContDiff ℝ ∞ Z := signedLayerCoordinates.contDiff.comp (contDiff_snd.prodMk contDiff_const)
  have hc : ContDiffOn ℝ ∞ (fun q : X n × X n => -matrixNormalPhysicalFluxFactor E A (Z q))
      (actualMetricLayerBase E.source) :=
    ((matrixNormalPhysicalFluxFactor_smooth_positive E hE hEi A hA hg).1.comp hZ.contDiffOn (fun q hq => hq.2)).neg
  exact (Complex.ofRealCLM.contDiff.comp_contDiffOn hc).mul
    (B.traceCoefficient_contDiffOn (actualMetricLayerBase_open E.open_source) hK₀ a ha ha0 k)


end WeightedCalderon.GreenSource
