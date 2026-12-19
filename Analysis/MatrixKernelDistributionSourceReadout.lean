module
public import MatrixKernelDistributionPointLaw

/-! The actual two-variable matrix-kernel distribution is bound to the
SAME native Dirichlet source inverse by its literal tensor readout.
True joint test integrability and Fubini reduce it to the proved
compact-source point representation, then actual L2 representatives
give the exact native inverse pairing. No substitute fundamental
distribution or tensor-source identity is supplied.
Codex AI; attributed source/kernel, Mathlib
Fubini and actual compact-source/native graph pairings are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.GraphSpace.BoundaryRegularity
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open WeightedCalderon.ConductivityMetric WeightedCalderon.DistributionRegularity
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Sobolev ContDiff Distributions InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
variable (D : SmoothBoundedDomain (m+1))
variable (C : CalderonN.MetricField (m+1)) (hC : CalderonN.SmoothMetric univ C)
variable {α : ℝ} (hA : AEUniformlyElliptic
  (w1MatrixBase (globalSmoothTensorGraph D C hC 1)) α)
variable (hPoint : ∀ x∈(D.carrier : Set (Space (m+1))),
  MatrixEllipticLowerBound (C x) α)
local notation "Kern" => actualMatrixSourceKernel D C hC hA
  (D.carrier : Set (Space (m+1))) D.carrier.isOpen (subset_refl _)
local notation "μD" => SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))
local notation "T" => actualMatrixKernelDistribution D C hC hA
local notation "Q" => matrixDirichletSource (Nat.succ_pos m) D.bounded
  (w1MatrixBase (globalSmoothTensorGraph D C hC 1)) hA
include hPoint

theorem actualMatrixKernelDistribution_tensor_native_inverse
    (φ f : SmoothTest D.carrier) :
    T (nativeTensorTest D.carrier D.carrier φ f)=
      ⟪compactTestSource D.carrier D.bounded φ,
        baseCoordCLM (Q (compactTestSource D.carrier D.bounded f))⟫_ℝ := by
  let reading := matrixSmoothSourceReading D C hC hA hPoint f
  have hI := actualMatrixKernelDistribution_integrable_test D C hC hA hPoint
    (nativeTensorTest D.carrier D.carrier φ f)
  have hcolumn (x : Space (m+1)) (hx : x∈D.carrier) :
      (∫ y,(φ x*f y)*Kern (x,y) ∂μD)=φ x*reading x := by
    calc
      _ = φ x*(∫ y,Kern (x,y)*f y ∂μD) := by
        rw [←integral_const_mul]
        apply integral_congr_ae
        filter_upwards with y
        ring
      _ = _ := congrArg (fun t : ℝ => φ x*t)
        (matrixKernel_represents_every_compact_smooth_source D C hC hA hPoint x hx f).2
  calc
    _ = ∫ z,(φ z.1*f z.2)*Kern z ∂((μD).prod μD) := by
      rw [actualMatrixKernelDistribution_apply D C hC hA hPoint]
      rfl
    _ = ∫ x,∫ y,(φ x*f y)*Kern (x,y) ∂μD ∂μD :=
      integral_prod _ hI
    _ = ∫ x,φ x*reading x ∂μD := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx
      exact hcolumn x hx
    _ = _ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [compactTestSource_ae D.carrier D.bounded φ,
        matrixSmoothSourceReading_ae D C hC hA hPoint f] with x hφ hf
      change φ x*reading x=_
      rw [hφ,←hf]
      simp only [RCLike.inner_apply,conj_trivial,mul_comm,reading]

end WeightedCalderon.PhysicalExterior
