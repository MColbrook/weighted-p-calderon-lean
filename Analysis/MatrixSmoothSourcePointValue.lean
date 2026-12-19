module
public import JointSmoothTensorEllipticity
public import MatrixSourcePointwiseBoundary
public import CompactTestSources
public import NativeCompactTestSource
public import PhysicalReadoutAlgebra
public import PositiveRieszRows

/-! Actual smooth-source point evaluations of the SAME fixed arbitrary
smooth-SPD native matrix Dirichlet inverse. Genuine global elliptic
regularity and the actual H01 trace construct compact ambient smooth
readings with the true classical source equation and zero boundary.
Only compact SMOOTH sources are point-evaluated; no bounded evaluation
on all L2 sources or L2 pole row is assumed.
Codex AI; native strong source proofs by the
separate submission agent, and point-reading linearity/positivity strategy
in UniformPointSources, are reused with attribution. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.GraphSpace.BoundaryRegularity
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open WeightedCalderon.ConductivityMetric WeightedCalderon.DistributionRegularity
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Sobolev InnerProductSpace Distributions ContDiff
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
variable (D : SmoothBoundedDomain (m+1))
variable (C : CalderonN.MetricField (m+1)) (hC : CalderonN.SmoothMetric univ C)
variable {α : ℝ} (hA : AEUniformlyElliptic
  (w1MatrixBase (globalSmoothTensorGraph D C hC 1)) α)
variable (hPoint : ∀ x∈(D.carrier : Set (Space (m+1))),MatrixEllipticLowerBound (C x) α)
local notation "Q" => matrixDirichletSource (Nat.succ_pos m) D.bounded
  (w1MatrixBase (globalSmoothTensorGraph D C hC 1)) hA

theorem nativeCompactTestSource_eq_compactTestSource
    (φ : SmoothTest D.carrier) :
    nativeCompactTestSource (D.carrier : Set (Space (m+1)))
      (globalizeNativeTest φ)=compactTestSource D.carrier D.bounded φ := by
  apply Lp.ext
  exact (nativeCompactTestSource_ae (D.carrier : Set (Space (m+1)))
    (globalizeNativeTest φ)).trans (compactTestSource_ae D.carrier D.bounded φ).symm

include hPoint in
theorem matrix_compact_source_exists_actual_smooth_reading
    (φ : SmoothTest D.carrier) :
    ∃ v : Space (m+1) → ℝ,ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧
      v =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))]
        (baseCoordCLM (Q (compactTestSource D.carrier D.bounded φ)) : Space (m+1) → ℝ) ∧
      (∀ x∈frontier (D.carrier : Set (Space (m+1))),v x=0) ∧
      ∀ x∈(D.carrier : Set (Space (m+1))),
        -(CalderonN.Elliptic.Lop (fun i j x => C x i j) v x)=φ x := by
  obtain ⟨v,hv,hvc,_hvO,hrep,hzero,hPDE⟩ :=
    matrixDirichletSource_exists_compact_smooth_zero_boundary_source
      D (w1MatrixBase (globalSmoothTensorGraph D C hC 1)) hA
      (fun i j x => C x i j)
      (fun i j => contDiffOn_univ.mp (hC.1 i j))
      (fun i j => globalSmoothTensorGraph_base_ae D C hC 1 i j)
      hPoint univ isOpen_univ (subset_univ _) (globalizeNativeTest φ)
  rw [nativeCompactTestSource_eq_compactTestSource D φ] at hrep
  exact ⟨v,hv,hvc,hrep,hzero,hPDE⟩

def matrixSmoothSourceReading (φ : SmoothTest D.carrier) : Space (m+1) → ℝ :=
  (matrix_compact_source_exists_actual_smooth_reading D C hC hA hPoint φ).choose

local notation "reading" => matrixSmoothSourceReading D C hC hA hPoint

theorem matrixSmoothSourceReading_spec (φ : SmoothTest D.carrier) :
    ContDiff ℝ ∞ (reading φ) ∧ HasCompactSupport (reading φ) ∧
      reading φ =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))]
        (baseCoordCLM (Q (compactTestSource D.carrier D.bounded φ)) : Space (m+1) → ℝ) ∧
      (∀ x∈frontier (D.carrier : Set (Space (m+1))),reading φ x=0) ∧
      ∀ x∈(D.carrier : Set (Space (m+1))),
        -(CalderonN.Elliptic.Lop (fun i j x => C x i j) (reading φ) x)=φ x :=
  (matrix_compact_source_exists_actual_smooth_reading D C hC hA hPoint φ).choose_spec

theorem matrixSmoothSourceReading_ae (φ : SmoothTest D.carrier) :
    reading φ =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))]
      (baseCoordCLM (Q (compactTestSource D.carrier D.bounded φ)) : Space (m+1) → ℝ) :=
  (matrixSmoothSourceReading_spec D C hC hA hPoint φ).2.2.1

def matrixSourcePointValue (q : Space (m+1)) (hq : q∈D.carrier) :
    SmoothTest D.carrier →ₗ[ℝ] ℝ where
  toFun φ := reading φ q
  map_add' φ ψ := by
    have hsum : reading (φ+ψ) =ᵐ[SobolevSpace.domainMeasure (m+1)
        (D.carrier : Set (Space (m+1)))]
        (baseCoordCLM (Q (compactTestSource D.carrier D.bounded φ+
          compactTestSource D.carrier D.bounded ψ)) : Space (m+1) → ℝ) := by
      simpa only [map_add] using matrixSmoothSourceReading_ae D C hC hA hPoint (φ+ψ)
    exact source_continuous_readings_add (D.carrier : Set (Space (m+1)))
      D.carrier.isOpen (h10SubtypeL.comp Q)
      (compactTestSource D.carrier D.bounded φ) (compactTestSource D.carrier D.bounded ψ)
      (reading φ) (reading ψ) (reading (φ+ψ))
      (matrixSmoothSourceReading_spec D C hC hA hPoint φ).1.continuous.continuousOn
      (matrixSmoothSourceReading_spec D C hC hA hPoint ψ).1.continuous.continuousOn
      (matrixSmoothSourceReading_spec D C hC hA hPoint (φ+ψ)).1.continuous.continuousOn
      (matrixSmoothSourceReading_ae D C hC hA hPoint φ)
      (matrixSmoothSourceReading_ae D C hC hA hPoint ψ) hsum hq
  map_smul' t φ := by
    have hsmul : reading (t • φ) =ᵐ[SobolevSpace.domainMeasure (m+1)
        (D.carrier : Set (Space (m+1)))]
        (baseCoordCLM (Q (t • compactTestSource D.carrier D.bounded φ)) : Space (m+1) → ℝ) := by
      simpa only [map_smul] using matrixSmoothSourceReading_ae D C hC hA hPoint (t • φ)
    exact source_continuous_readings_smul (D.carrier : Set (Space (m+1)))
      D.carrier.isOpen (h10SubtypeL.comp Q) t (compactTestSource D.carrier D.bounded φ)
      (reading φ) (reading (t • φ))
      (matrixSmoothSourceReading_spec D C hC hA hPoint φ).1.continuous.continuousOn
      (matrixSmoothSourceReading_spec D C hC hA hPoint (t • φ)).1.continuous.continuousOn
      (matrixSmoothSourceReading_ae D C hC hA hPoint φ) hsmul hq

theorem matrixSourcePointValue_nonnegative
    (q : Space (m+1)) (hq : q∈D.carrier)
    (φ : SmoothTest D.carrier) (hφ : ∀ x∈D.carrier,0 ≤ φ x) :
    0 ≤ matrixSourcePointValue D C hC hA hPoint q hq φ := by
  have hF : ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))),
      0 ≤ compactTestSource D.carrier D.bounded φ x := by
    filter_upwards [compactTestSource_ae D.carrier D.bounded φ,
      ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx hxD
    rw [hx]
    exact hφ x hxD
  have hp := matrixDirichletSource_nonnegative (Nat.succ_pos m)
    (D.carrier : Set (Space (m+1))) D.carrier.isOpen D.bounded
      (w1MatrixBase (globalSmoothTensorGraph D C hC 1)) hA _ hF
  have hread : ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))),
      0 ≤ reading φ x := by
    filter_upwards [matrixSmoothSourceReading_ae D C hC hA hPoint φ,hp] with x hx hz
    rw [hx]
    exact hz
  exact continuous_nonnegative_of_ae (D.carrier : Set (Space (m+1))) D.carrier.isOpen
    (reading φ) (matrixSmoothSourceReading_spec D C hC hA hPoint φ).1.continuous.continuousOn
      hread q hq

theorem matrixSourcePointValue_mono
    (q : Space (m+1)) (hq : q∈D.carrier)
    (φ ψ : SmoothTest D.carrier) (hφψ : ∀ x∈D.carrier,φ x ≤ ψ x) :
    matrixSourcePointValue D C hC hA hPoint q hq φ ≤
      matrixSourcePointValue D C hC hA hPoint q hq ψ := by
  have h := matrixSourcePointValue_nonnegative D C hC hA hPoint q hq (ψ-φ)
    (fun x hx => sub_nonneg.mpr (hφψ x hx))
  rw [map_sub] at h
  exact sub_nonneg.mp h

end WeightedCalderon.PhysicalExterior
