module
public import ActualCanonicalPhysicalFiniteExpansion
public import Proof.Manuscript.MovingTrace.CompactPowerSeriesTail

/-! The true canonical DN plane symbol and its actual transport coefficients
are smooth in the genuine physical face coordinates. The underlying weak
solutions are the constructed canonical H1 states. The normalization identity
uses literal plane phases. Codex AI; actual trace chains
and the attributed pinned classical angular expansion calculus are reused. -/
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

def physicalCanonicalDNPlaneSymbol (D : SmoothBoundedDomain (n+1))
    (A : MetricField (n+1)) (E : OpenPartialHomeomorph (X (n+1)) (X (n+1)))
    (ψr ψi : X n → 𝓓((⊤ : TopologicalSpace.Opens (X (n+1))),ℝ))
    (y ξ : X n) : ℂ :=
  physicalPlaneDephase 1 (ξ,y)*physicalPairSolutionConormal D A E ψr ψi (ξ,y)

theorem physicalPlaneDephase_scaled (h : ℝ) (q : X n × X n) :
    physicalPlaneDephase h q=physicalPlaneDephase 1 (h⁻¹ • q.1,q.2) := by
  unfold physicalPlaneDephase
  congr 3
  simp only [ParametricLayerCoefficients.planePhase,PiLp.smul_apply,smul_eq_mul,
    div_one,div_eq_mul_inv,inv_one,mul_one,Finset.mul_sum]
  apply congrArg (fun r : ℝ => (r:ℂ))
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem physicalPairSolutionConormal_contDiffOn
    (D : SmoothBoundedDomain (n+1)) (hn : 2 < n+1)
    (A : MetricField (n+1)) (hA : SmoothMetric univ A)
    (E : OpenPartialHomeomorph (X (n+1)) (X (n+1)))
    (hE : ContDiff ℝ ∞ E)
    (hEi : ContDiff ℝ ∞ E.symm)
    (hSide : ∀ z∈E.source,E z∈(D.carrier : Set (X (n+1))) ↔ 0<z 0)
    (hG : SmoothMetric E.source (pullbackMetric (conductivityMetricField A) E))
    (hN : HasNormalMetricBlock 0
      (pullbackMetric (conductivityMetricField A) E) E.source)
    {α : ℝ} (hUE : SobolevSpace.GraphSpace.AEUniformlyElliptic
      (w1MatrixBase (globalSmoothTensorGraph D A hA 1)) α)
    (τ : X n × X (n+1) → ℂ)
    (Wr : PhysicalPoissonComponent D A hA hUE E τ Complex.reCLM)
    (Wi : PhysicalPoissonComponent D A hA hUE E τ Complex.imCLM) :
    ContDiffOn ℝ ∞ (physicalPairSolutionConormal D A E Wr.solution Wi.solution)
      ((univ : Set (X n)) ×ˢ {y | signedLayerCoordinates (y,(0:ℝ))∈E.source}) := by
  have hr := physicalFamilyConormalTrace_contDiffOn_closure D hn A hA E hE hEi hSide hG hN
    (fun q => Wr.solution q.1 q.2)
    (physicalPoissonComponent_solution_relative_smooth D A hA hUE E τ _ Wr)
    (fun ν => (Wr.solution ν).contDiff)
  have hi := physicalFamilyConormalTrace_contDiffOn_closure D hn A hA E hE hEi hSide hG hN
    (fun q => Wi.solution q.1 q.2)
    (physicalPoissonComponent_solution_relative_smooth D A hA hUE E τ _ Wi)
    (fun ν => (Wi.solution ν).contDiff)
  exact realImagPair_contDiffOn hr hi

theorem physicalCanonicalDNPlaneSymbol_contDiffOn
    (D : SmoothBoundedDomain (n+1)) (hn : 2 < n+1)
    (A : MetricField (n+1)) (hA : SmoothMetric univ A)
    (E : OpenPartialHomeomorph (X (n+1)) (X (n+1)))
    (hE : ContDiff ℝ ∞ E)
    (hEi : ContDiff ℝ ∞ E.symm)
    (hSide : ∀ z∈E.source,E z∈(D.carrier : Set (X (n+1))) ↔ 0<z 0)
    (hG : SmoothMetric E.source (pullbackMetric (conductivityMetricField A) E))
    (hN : HasNormalMetricBlock 0
      (pullbackMetric (conductivityMetricField A) E) E.source)
    {α : ℝ} (hUE : SobolevSpace.GraphSpace.AEUniformlyElliptic
      (w1MatrixBase (globalSmoothTensorGraph D A hA 1)) α)
    (τ : X n × X (n+1) → ℂ)
    (Wr : PhysicalPoissonComponent D A hA hUE E τ Complex.reCLM)
    (Wi : PhysicalPoissonComponent D A hA hUE E τ Complex.imCLM) :
    ContDiffOn ℝ ∞ (Function.uncurry (physicalCanonicalDNPlaneSymbol D A E Wr.solution Wi.solution))
      ({y | signedLayerCoordinates (y,(0:ℝ))∈E.source} ×ˢ (univ : Set (X n))) := by
  have hRead := physicalPairSolutionConormal_contDiffOn D hn A hA E hE hEi hSide hG hN hUE τ Wr Wi
  exact (((physicalPlaneDephase_contDiff 1).contDiffOn.mul hRead).comp
    (contDiff_snd.prodMk contDiff_fst).contDiffOn (fun q hq => ⟨mem_univ _,hq.1⟩))

theorem physicalMetricTraceCoefficient_contDiffOn
    (E : OpenPartialHomeomorph (X (n+1)) (X (n+1)))
    (hE : ContDiff ℝ ∞ E) (hEi : ContDiff ℝ ∞ E.symm)
    (g : MetricField (n+1)) (hg : SmoothMetric E.source (pullbackMetric g E))
    (B : ParametricLayerCoefficients (n := n) (actualMetricLayerBase E.source))
    {K₀ : Set (X n × X n)} (hK₀ : IsClosed K₀)
    (a : X n × X n → ℂ) (ha : ContDiffOn ℝ ∞ a (actualMetricLayerBase E.source))
    (ha0 : ∀ q∉K₀,a q=0) (k : ℕ) :
    ContDiffOn ℝ ∞ (physicalMetricTraceCoefficient E g B a k) (actualMetricLayerBase E.source) := by
  let Z := fun q : X n × X n => signedLayerCoordinates (q.2,(0:ℝ))
  have hZ : ContDiff ℝ ∞ Z := signedLayerCoordinates.contDiff.comp (contDiff_snd.prodMk contDiff_const)
  have hc : ContDiffOn ℝ ∞ (fun q : X n × X n => -normalMetricPhysicalFluxFactor E g (Z q))
      (actualMetricLayerBase E.source) :=
    ((normalMetricPhysicalFluxFactor_smooth_positive E hE hEi g hg).1.comp hZ.contDiffOn (fun q hq => hq.2)).neg
  exact (Complex.ofRealCLM.contDiff.comp_contDiffOn hc).mul
    (B.traceCoefficient_contDiffOn (actualMetricLayerBase_open E.open_source) hK₀ a ha ha0 k)

end WeightedCalderon.GreenSource
