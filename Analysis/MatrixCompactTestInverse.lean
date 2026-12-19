module
public import MatrixKernelColumnFunctional
public import NativeMatrixCompactTestInverse

/-! Actual compact-test inversion for the SAME native smooth-SPD matrix
Dirichlet source. Genuine H1 compact-test integration by parts and actual
coefficient symmetry give the equation against ALL H01 tests directly;
coercive uniqueness then identifies the actual inverse and every smooth
reading. No inverse-action or point-source certificate is assumed.
Codex AI; reuses attributed NativeMatrixTestPairing,
UniformLocalSource and UniformSourceTestInverse proofs. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.GraphSpace.BoundaryRegularity
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open WeightedCalderon.ConductivityMetric WeightedCalderon.DistributionRegularity
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Sobolev InnerProductSpace Distributions ContDiff
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 8000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
variable (D : SmoothBoundedDomain (m+1))
variable (C : CalderonN.MetricField (m+1)) (hC : CalderonN.SmoothMetric univ C)
variable {α : ℝ} (hA : AEUniformlyElliptic
  (w1MatrixBase (globalSmoothTensorGraph D C hC 1)) α)
local notation "A" => w1MatrixBase (globalSmoothTensorGraph D C hC 1)
local notation "Q" => matrixDirichletSource (Nat.succ_pos m) D.bounded A hA
local notation "a" => (fun i j x => C x i j)
local notation "ha" => (fun i j => contDiffOn_univ.mp (hC.1 i j))
local notation "op" => matrixTestOperator a ha D.carrier

theorem matrixDirichletSource_compact_test_inverse (φ : SmoothTest D.carrier) :
    Q (compactTestSource D.carrier D.bounded (op φ))=
      nativeTestH10 D.carrier φ := by
  have hs : ∀ i j x,C x i j=C x j i := by
    intro i j x
    simpa only [star_trivial] using
      (hC.2 x (mem_univ x)).isHermitian.apply j i
  rw [←nativeCompactTestSource_eq_compactTestSource D (op φ)]
  exact nativeMatrixSource_compact_test_inverse D.carrier (Nat.succ_pos m) D.bounded
    A a ha hs (fun i j => globalSmoothTensorGraph_base_ae D C hC 1 i j) hA φ

theorem matrixDirichletSource_compact_test_base_ae (φ : SmoothTest D.carrier) :
    (baseCoordCLM (Q (compactTestSource D.carrier D.bounded (op φ))) :
      Space (m+1) → ℝ) =ᵐ[SobolevSpace.domainMeasure (m+1)
        (D.carrier : Set (Space (m+1)))] φ := by
  rw [matrixDirichletSource_compact_test_inverse D C hC hA φ]
  unfold nativeTestH10
  exact baseCoordCLM_testFunction_apply_ae _

theorem matrixSourcePointValue_compact_test_operator
    (hPoint : ∀ x∈(D.carrier : Set (Space (m+1))),
      MatrixEllipticLowerBound (C x) α)
    (q : Space (m+1)) (hq : q∈D.carrier) (φ : SmoothTest D.carrier) :
    matrixSourcePointValue D C hC hA hPoint q hq (op φ)=φ q := by
  have he : matrixSmoothSourceReading D C hC hA hPoint (op φ)
      =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))] φ :=
    Filter.EventuallyEq.trans (matrixSmoothSourceReading_ae D C hC hA hPoint (op φ))
      (matrixDirichletSource_compact_test_base_ae D C hC hA φ)
  exact Measure.eqOn_open_of_ae_eq he D.carrier.isOpen
    (matrixSmoothSourceReading_spec D C hC hA hPoint (op φ)).1.continuous.continuousOn
    φ.continuous.continuousOn hq

end WeightedCalderon.PhysicalExterior
