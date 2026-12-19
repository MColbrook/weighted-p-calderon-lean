module
public import MatrixKernelJointIntegrability
public import NativeProductTestSwap

/-! The genuine two-variable LF distribution of the SOURCE-CONSTRUCTED
matrix kernel. Actual joint local L1 proves that the real function
distribution reads the kernel on EVERY compact product-domain test.
True integrability and actual native kernel symmetry give its full
distributional swap law. No supplied distribution or symmetry certificate.
Codex AI; native LF function-distribution,
compact tests and Mathlib product/swap integration retain attribution. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.GraphSpace.BoundaryRegularity
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open WeightedCalderon.ConductivityMetric WeightedCalderon.DistributionRegularity
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Sobolev ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
variable (D : SmoothBoundedDomain (m+1))
variable (C : CalderonN.MetricField (m+1)) (hC : CalderonN.SmoothMetric univ C)
variable {α : ℝ} (hA : AEUniformlyElliptic
  (w1MatrixBase (globalSmoothTensorGraph D C hC 1)) α)
local notation "Kern" => actualMatrixSourceKernel D C hC hA
  (D.carrier : Set (Space (m+1))) D.carrier.isOpen (subset_refl _)
local notation "μD" => SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))
local notation "O" => nativeProductDomain D.carrier D.carrier

def actualMatrixKernelDistribution : 𝓓'(O,ℝ) :=
  Distribution.ofFun O Kern (volume.restrict (O : Set (Space (m+1) × Space (m+1)))) ⊤

variable (hPoint : ∀ x∈(D.carrier : Set (Space (m+1))),
  MatrixEllipticLowerBound (C x) α)
include hPoint
local notation "T" => actualMatrixKernelDistribution D C hC hA

omit hPoint in
private theorem actualMatrixKernel_product_measure :
    ((μD).prod μD)=volume.restrict (O : Set (Space (m+1) × Space (m+1))) := by
  change (volume.restrict (D.carrier : Set (Space (m+1)))).prod
    (volume.restrict (D.carrier : Set (Space (m+1))))=
      volume.restrict ((D.carrier : Set (Space (m+1)))×ˢ(D.carrier : Set (Space (m+1))))
  rw [Measure.prod_restrict,←Measure.volume_eq_prod]

theorem actualMatrixKernelDistribution_integrable_test
    (Ψ : 𝓓(O,ℝ)) :
    Integrable (fun z => Ψ z*Kern z) (((μD).prod μD)) := by
  rw [actualMatrixKernel_product_measure D]
  change Integrable (fun z => Ψ z*Kern z)
    (volume.restrict ((D.carrier : Set (Space (m+1)))×ˢ(D.carrier : Set (Space (m+1)))))
  have hI := Ψ.integrable_smul
    (matrixKernel_joint_locallyIntegrable_restrict D C hC hA hPoint)
  simpa only [smul_eq_mul,nativeProductDomain] using hI

theorem actualMatrixKernelDistribution_apply
    (Ψ : 𝓓(O,ℝ)) :
    T Ψ=∫ z,Ψ z*Kern z ∂((μD).prod μD) := by
  rw [actualMatrixKernel_product_measure D]
  exact Distribution.ofFun_apply
    (matrixKernel_joint_locallyIntegrable_restrict D C hC hA hPoint)

theorem actualMatrixKernelDistribution_swap
    (Ψ : 𝓓(O,ℝ)) :
    T Ψ=T (nativeProductTestSwap D.carrier D.carrier Ψ) := by
  rw [actualMatrixKernelDistribution_apply D C hC hA hPoint,
    actualMatrixKernelDistribution_apply D C hC hA hPoint]
  calc
    _ = ∫ z,Ψ z.swap*Kern z.swap ∂((μD).prod μD) :=
      (integral_prod_swap (μ := μD) (ν := μD) (fun z => Ψ z*Kern z)).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with z
      rw [nativeProductTestSwap_apply]
      exact congrArg (fun t : ℝ => Ψ (z.2,z.1)*t)
        ((actualMatrixSourceKernel_properties D C hC hA
          (D.carrier : Set (Space (m+1))) D.carrier.isOpen (subset_refl _)).2.2.1 z.2 z.1)

end WeightedCalderon.PhysicalExterior
