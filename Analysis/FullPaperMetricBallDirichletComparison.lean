module
public import production_contract_full.CoupledMetricKernelVocabulary
public import FullPaperMetricBallDirichletComparisonSourceBridge
public import FullPaperNativeDirichletMatrixKernelSourceBridge
public import FullPaperDirichletMatrixCoefficientTransfer
public import FullPaperMetricGreenMatrixKernelPropertiesSourceBridge
public import FullPaperKernelSmoothDifferenceDistribution
/-! Every compactly contained genuine ball has the SAME native zero-Dirichlet
kernel, now with its full pure contract, and an entire-product smooth correction.
No Dirichlet inverse, comparison kernel or coefficient certificate is input. -/
@[expose] public noncomputable section
namespace PalomarPaper
open Set MeasureTheory TopologicalSpace Metric
open WeightedCalderon.PhysicalExterior WeightedCalderon.GreenSource
open WeightedCalderon.ConductivityMetric
open scoped ContDiff ENNReal
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}

theorem metric_ball_dirichlet_comparison_of_greenGerm
    (hn : 2 ≤ m+1) (T : Opens (Space (m+1))) (g : MatrixField (m+1))
    (hg : SmoothPositiveMatrix (T : Set (Space (m+1))) g)
    (H : Space (m+1)×Space (m+1)→ℝ)
    (hGerm : CalderonN.GreenGerm (T : Set (Space (m+1))) g H)
    (hJoint : LocallyIntegrableOn H ((T : Set (Space (m+1)))×ˢT) volume) :
    HasMetricBallDirichletComparison T g H := by
  intro P r hr hBall
  dsimp only
  let D := toSourceDomain (ballSmoothBoundedDomain P r hr)
  let W : Opens (Space (m+1)) := ⟨ball P r,isOpen_ball⟩
  have hWT : (W : Set (Space (m+1)))⊆T :=
    (ball_subset_closedBall : ball P r⊆closedBall P r).trans hBall
  have hgW : SmoothPositiveMatrix (W : Set (Space (m+1))) g :=
    ⟨fun i j => (hg.1 i j).mono hWT,fun x hx => hg.2 x (hWT hx)⟩
  obtain ⟨G,hG,hEq,α,hA,hRest⟩ :=
    exists_actual_native_ball_dirichlet_green_full_smooth_comparison
      hn T g hg H hGerm hJoint P r hr hBall
  let hCG := smoothMetric_divergenceCoeff_global G hG
  let GB := actualMatrixSourceKernel D (CalderonN.divergenceCoeff G) hCG hA
    (D.carrier : Set (Space (m+1))) D.carrier.isOpen (subset_refl _)
  obtain ⟨hGB,hJointB,C,hC,hOff,_hDist⟩ := hRest
  have hPropsB := matrixKernelProperties_of_metric_greenGerm W g hgW GB hGB hJointB
  have hDirG := actualMatrixSourceKernel_isDirichletMatrixKernel
    D (CalderonN.divergenceCoeff G) hCG hA
  have hCoeff : EqOn (CalderonN.divergenceCoeff G) (metricConductivity g)
      (W : Set (Space (m+1))) := by
    intro x hx
    have h := hEq (subset_closure hx)
    exact congrArg (fun M : Matrix (Fin (m+1)) (Fin (m+1)) ℝ =>
      Real.sqrt M.det • M⁻¹) h
  have hDir := isDirichletMatrixKernel_of_coefficient_eq W
    (CalderonN.divergenceCoeff G) (metricConductivity g) hCoeff GB hDirG hPropsB
  have hOffPure : ∀ x∈W,∀ y∈W,x≠y → H (x,y)-GB (x,y)=C (x,y) :=
    fun x hx y hy hxy => hOff ⟨hx,hy,hxy⟩
  refine ⟨GB,C,hDir,hC,hOffPure,?_⟩
  apply kernelDistribution_add_of_off_diagonal W H GB C
  · exact hJoint.mono_set (fun z hz => ⟨hWT hz.1,hWT hz.2⟩)
  · exact hJointB
  · exact hC
  · exact hOffPure
end PalomarPaper
