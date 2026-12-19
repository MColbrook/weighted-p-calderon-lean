module
public import MatrixKernelPoleIntegrability

/-! True local L1 integrability of the source-constructed matrix kernel,
including compact sets containing the pole. ONE actual smooth inverse
majorant is chosen before all poles. Codex AI;
support/measure bounds adapted with attribution from
UniformGreenLocalIntegrability and UniformColumnFunctional. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.GraphSpace.BoundaryRegularity
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open WeightedCalderon.ConductivityMetric
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Sobolev InnerProductSpace ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 2800000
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

include hPoint

theorem matrixKernel_compact_column_bound
    (K : Set (Space (m+1))) (hK : IsCompact K)
    (hKD : K⊆(D.carrier : Set (Space (m+1)))) :
    ∃ g : Space (m+1) → ℝ,ContDiff ℝ ∞ g ∧
      ∀ q∈D.carrier,Integrable (fun y => G (q,y))
        (SobolevSpace.domainMeasure (m+1) K) ∧
        (∫ y,G (q,y) ∂SobolevSpace.domainMeasure (m+1) K) ≤ g q := by
  obtain ⟨χ,V,hχ,hχc,hχD,hV,hKV,_hVD,hχone,hχrange⟩ :=
    WeightedCalderon.Extension.exists_cutoff_one_near_compact
      K (D.carrier : Set (Space (m+1))) hK D.carrier.isOpen hKD
  let χt : SmoothTest D.carrier := ⟨χ,hχ,hχc,hχD⟩
  let g := matrixSmoothSourceReading D C hC hA hPoint χt
  refine ⟨g,(matrixSmoothSourceReading_spec D C hC hA hPoint χt).1,?_⟩
  intro q hq
  obtain ⟨hi,hb⟩ := matrixKernel_weighted_integrable_at_pole
    D C hC hA hPoint χt (fun y _ => (hχrange y).1) q hq
  have hμ : (SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))).restrict K =
      SobolevSpace.domainMeasure (m+1) K := by
    rw [SobolevSpace.domainMeasure,Measure.restrict_restrict hK.measurableSet,
      inter_eq_left.mpr hKD]
  have hiK : Integrable (fun y => G (q,y)*χ y)
      (SobolevSpace.domainMeasure (m+1) K) := by
    have h := hi.integrableOn (s := K)
    change Integrable (fun y => G (q,y)*χ y)
      ((SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))).restrict K) at h
    rw [hμ] at h
    exact h
  have heq : (fun y => G (q,y)*χ y) =ᵐ[SobolevSpace.domainMeasure (m+1) K]
      fun y => G (q,y) := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with y hy
    rw [hχone (hKV hy),mul_one]
  refine ⟨hiK.congr heq,?_⟩
  calc
    _ = ∫ y,G (q,y)*χ y ∂SobolevSpace.domainMeasure (m+1) K :=
      (integral_congr_ae heq).symm
    _ ≤ ∫ y,G (q,y)*χ y ∂SobolevSpace.domainMeasure (m+1)
        (D.carrier : Set (Space (m+1))) := by
      rw [←hμ]
      apply setIntegral_le_integral hi
      exact .of_forall fun y => mul_nonneg (props.2.2.2.2.1 (q,y)) (hχrange y).1
    _ ≤ g q := hb

theorem matrixKernel_integrable_on_compact
    (q : Space (m+1)) (hq : q∈D.carrier)
    (K : Set (Space (m+1))) (hK : IsCompact K)
    (hKD : K⊆(D.carrier : Set (Space (m+1)))) :
    Integrable (fun y => G (q,y)) (SobolevSpace.domainMeasure (m+1) K) := by
  obtain ⟨g,_hg,hbound⟩ := matrixKernel_compact_column_bound D C hC hA hPoint K hK hKD
  exact (hbound q hq).1

theorem matrixKernel_integrable_mul_smoothTest
    (q : Space (m+1)) (hq : q∈D.carrier) (φ : SmoothTest D.carrier) :
    Integrable (fun y => G (q,y)*φ y)
      (SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))) := by
  let K := tsupport (φ : Space (m+1) → ℝ)
  have hK : IsCompact K := φ.hasCompactSupport
  have hKD : K⊆(D.carrier : Set (Space (m+1))) := φ.tsupport_subset
  have hI := matrixKernel_integrable_on_compact D C hC hA hPoint q hq K hK hKD
  obtain ⟨B,hB⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
  have hprod := hI.mul_bdd φ.continuous.aestronglyMeasurable (.of_forall hB)
  have hμ : (SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))).restrict K =
      SobolevSpace.domainMeasure (m+1) K := by
    rw [SobolevSpace.domainMeasure,Measure.restrict_restrict hK.measurableSet,
      inter_eq_left.mpr hKD]
  have hi : IntegrableOn (fun y => G (q,y)*φ y) K
      (SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))) := by
    change Integrable _ ((SobolevSpace.domainMeasure (m+1)
      (D.carrier : Set (Space (m+1)))).restrict K)
    rw [hμ]
    exact hprod
  apply hi.integrable_of_forall_notMem_eq_zero
  intro y hy
  rw [image_eq_zero_of_notMem_tsupport hy,mul_zero]

end WeightedCalderon.PhysicalExterior
