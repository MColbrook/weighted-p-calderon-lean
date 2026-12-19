module
public import MatrixKernelLocalIntegrability

/-! The actual locally integrable matrix-kernel row is a positive linear
functional on compact smooth sources, including sources meeting the pole.
The genuine inverse point functional agrees off the pole. A proved
positive-functional shrinking lemma isolates the possible scalar point
residual; its vanishing is a subsequent actual operator-test proof.
Codex AI; functional algebra adapted with
attribution from UniformColumnFunctional and PositiveSourceResidual. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.GraphSpace.BoundaryRegularity
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open WeightedCalderon.ConductivityMetric
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Sobolev InnerProductSpace ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
variable (D : SmoothBoundedDomain (m+1))
variable (C : CalderonN.MetricField (m+1)) (hC : CalderonN.SmoothMetric univ C)
variable {α : ℝ} (hA : AEUniformlyElliptic
  (w1MatrixBase (globalSmoothTensorGraph D C hC 1)) α)
variable (hPoint : ∀ x∈(D.carrier : Set (Space (m+1))),MatrixEllipticLowerBound (C x) α)
local notation "G" => actualMatrixSourceKernel D C hC hA
  (D.carrier : Set (Space (m+1))) D.carrier.isOpen (subset_refl _)
local notation "props" => actualMatrixSourceKernel_properties D C hC hA
  (D.carrier : Set (Space (m+1))) D.carrier.isOpen (subset_refl _)
local notation "point" => matrixSourcePointValue D C hC hA hPoint
include hPoint in
def matrixKernelColumnIntegral (q : Space (m+1)) (hq : q∈D.carrier) :
    SmoothTest D.carrier →ₗ[ℝ] ℝ where
  toFun φ := ∫ y,G (q,y)*φ y ∂SobolevSpace.domainMeasure (m+1)
    (D.carrier : Set (Space (m+1)))
  map_add' φ ψ := by
    change (∫ y,G (q,y)*(φ y+ψ y) ∂SobolevSpace.domainMeasure (m+1)
      (D.carrier : Set (Space (m+1))))=_
    simp only [mul_add,integral_add
      (matrixKernel_integrable_mul_smoothTest D C hC hA hPoint q hq φ)
      (matrixKernel_integrable_mul_smoothTest D C hC hA hPoint q hq ψ)]
  map_smul' t φ := by
    change (∫ y,G (q,y)*(t*φ y) ∂SobolevSpace.domainMeasure (m+1)
      (D.carrier : Set (Space (m+1))))=_
    simp only [mul_left_comm (G _),integral_const_mul,smul_eq_mul,RingHom.id_apply]

local notation "column" => matrixKernelColumnIntegral D C hC hA hPoint

theorem matrixKernelColumnIntegral_nonnegative
    (q : Space (m+1)) (hq : q∈D.carrier)
    (φ : SmoothTest D.carrier) (hφ : ∀ x∈D.carrier,0 ≤ φ x) :
    0 ≤ column q hq φ := by
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem D.carrier.isOpen.measurableSet] with y hy
  exact mul_nonneg (props.2.2.2.2.1 (q,y)) (hφ y hy)

theorem matrixSourcePointValue_residual_eq_mul_value
    (q : Space (m+1)) (hq : q∈D.carrier)
    (η : SmoothTest D.carrier) (hηq : η q=1) (φ : SmoothTest D.carrier) :
    point q hq φ-column q hq φ =
      φ q*(point q hq η-column q hq η) := by
  exact positive_source_residual_eq_mul_value
    (point q hq) (column q hq)
    (matrixSourcePointValue_nonnegative D C hC hA hPoint q hq)
    (matrixKernelColumnIntegral_nonnegative D C hC hA hPoint q hq)
    q hq (fun ψ hψ => (matrixKernel_represents_smooth_source_off_pole
      D C hC hA hPoint q hq ψ hψ).2.symm) η hηq φ

end WeightedCalderon.PhysicalExterior
