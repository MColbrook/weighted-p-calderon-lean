module
public import MatrixKernelDistributionSourceReadout

/-! SOURCE-ONLY actual two-variable matrix Green distribution. ONE
derived native/pointwise ellipticity witness fixes Q, its actual kernel
and its genuine function distribution before ALL product tests or
sources. Full first/second variable delta laws and symmetry are proved,
and the literal tensor readout is the SAME native H01 Dirichlet inverse.
No caller distribution, kernel, local L1, point-source, covering or
inverse-action certificate is supplied. Codex AI;
all attributed native/Mathlib source, slice, Fatou, DCT and Fubini proofs
are reused. Metric-density/physical matching and full paper conclusions
are subsequent obligations. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open WeightedCalderon.ConductivityMetric WeightedCalderon.DistributionRegularity
open WeightedCalderon.SuperquadraticSource (regularOffDiagonal)
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Sobolev ContDiff Distributions InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 10000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}

theorem exists_actual_matrix_kernel_distribution
    (D : SmoothBoundedDomain (m+1))
    (C : CalderonN.MetricField (m+1)) (hC : CalderonN.SmoothMetric univ C) :
    ∃ (α : ℝ) (hA : AEUniformlyElliptic
        (w1MatrixBase (globalSmoothTensorGraph D C hC 1)) α),
      let Q := matrixDirichletSource (Nat.succ_pos m) D.bounded
        (w1MatrixBase (globalSmoothTensorGraph D C hC 1)) hA
      let Kern := actualMatrixSourceKernel D C hC hA
        (D.carrier : Set (Space (m+1))) D.carrier.isOpen (subset_refl _)
      let T := actualMatrixKernelDistribution D C hC hA
      let μD := SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))
      let O := nativeProductDomain D.carrier D.carrier
      let op := firstVariableMatrixOperatorCLM (Nat.succ_pos m) D.carrier D.carrier
        (fun i j x => C x i j) (fun i j => (hC.1 i j).mono
          (subset_univ (D.carrier : Set (Space (m+1)))))
      ContDiffOn ℝ ∞ Kern (regularOffDiagonal (D.carrier : Set (Space (m+1)))) ∧
      Measurable Kern ∧ (∀ z,0 ≤ Kern z) ∧
      LocallyIntegrableOn Kern
        ((D.carrier : Set (Space (m+1)))×ˢ(D.carrier : Set (Space (m+1)))) volume ∧
      (∀ Ψ : 𝓓(O,ℝ),Integrable (fun z => Ψ z*Kern z) (μD.prod μD) ∧
        T Ψ=∫ z,Ψ z*Kern z ∂μD.prod μD) ∧
      (∀ Ψ : 𝓓(O,ℝ),T Ψ=T (nativeProductTestSwap D.carrier D.carrier Ψ)) ∧
      (∀ Ψ : 𝓓(O,ℝ),T (op Ψ)=∫ x,Ψ (x,x) ∂μD) ∧
      (∀ Ψ : 𝓓(O,ℝ),T (nativeProductTestSwap D.carrier D.carrier
        (op (nativeProductTestSwap D.carrier D.carrier Ψ)))=∫ x,Ψ (x,x) ∂μD) ∧
      ∀ φ f : SmoothTest D.carrier,
        T (nativeTensorTest D.carrier D.carrier φ f)=
          ⟪compactTestSource D.carrier D.bounded φ,
            baseCoordCLM (Q (compactTestSource D.carrier D.bounded f))⟫_ℝ := by
  obtain ⟨α,hA,hPoint⟩ := exists_joint_native_pointwise_ellipticity D C hC
  refine ⟨α,hA,?_⟩
  dsimp only
  have hp := actualMatrixSourceKernel_properties D C hC hA
    (D.carrier : Set (Space (m+1))) D.carrier.isOpen (subset_refl _)
  refine ⟨hp.1,hp.2.1,hp.2.2.2.2.1,
    matrixKernel_joint_locallyIntegrable D C hC hA hPoint,?_,?_,?_,?_,?_⟩
  · exact fun Ψ => ⟨actualMatrixKernelDistribution_integrable_test D C hC hA hPoint Ψ,
      actualMatrixKernelDistribution_apply D C hC hA hPoint Ψ⟩
  · exact actualMatrixKernelDistribution_swap D C hC hA hPoint
  · exact actualMatrixKernelDistribution_first_variable_point_source D C hC hA hPoint
  · exact actualMatrixKernelDistribution_second_variable_point_source D C hC hA hPoint
  · exact actualMatrixKernelDistribution_tensor_native_inverse D C hC hA hPoint

end WeightedCalderon.PhysicalExterior
