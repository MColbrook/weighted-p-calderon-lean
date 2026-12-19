module
public import MatrixSmoothSourcePointValue
public import PositiveSourceResidual
public import EuclideanPoleCutoffs
public import NonnegativeIntegralLimit

/-! Actual pole integrability for the genuine fixed arbitrary smooth-SPD
matrix inverse kernel. Exact compact off-pole readouts and the actual
smooth-source maximum principle bound shrinking-cutoff integrals.
Mathlib's kernel-checked Fatou theorem gives true weighted L1 at the
pole; no pole-row L2 premise or desired Green law is supplied.
Codex AI; actual cutoff/Fatou argument adapted
with attribution from UniformGreenWeightedIntegrability and the pinned
OpenAICalderon GreenColumnIntegrability strategy. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.GraphSpace.BoundaryRegularity
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open WeightedCalderon.ConductivityMetric WeightedCalderon.DistributionRegularity
open WeightedCalderon.SuperquadraticSource (regularOffDiagonal)
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Sobolev InnerProductSpace Distributions ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 3400000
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
local notation "G" => actualMatrixSourceKernel D C hC hA
  (D.carrier : Set (Space (m+1))) D.carrier.isOpen (subset_refl _)
local notation "props" => actualMatrixSourceKernel_properties D C hC hA
  (D.carrier : Set (Space (m+1))) D.carrier.isOpen (subset_refl _)
local notation "reading" => matrixSmoothSourceReading D C hC hA hPoint
local notation "point" => matrixSourcePointValue D C hC hA hPoint

theorem matrixKernel_represents_smooth_source_off_pole
    (q : Space (m+1)) (hq : q∈D.carrier)
    (φ : SmoothTest D.carrier) (hqφ : q∉tsupport (φ : Space (m+1) → ℝ)) :
    Integrable (fun y => G (q,y)*φ y)
      (SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))) ∧
      (∫ y,G (q,y)*φ y ∂SobolevSpace.domainMeasure (m+1)
        (D.carrier : Set (Space (m+1))))=point q hq φ := by
  let F := compactTestSource D.carrier D.bounded φ
  have hF : ∀ᵐ y ∂SobolevSpace.domainMeasure (m+1)
      (D.carrier : Set (Space (m+1))),y∉tsupport (φ : Space (m+1) → ℝ) → F y=0 := by
    filter_upwards [compactTestSource_ae D.carrier D.bounded φ] with y hy hout
    exact hy.trans (image_eq_zero_of_notMem_tsupport hout)
  obtain ⟨V,hqV,hVD,f,hf,hfrep,hi,he⟩ :=
    props.2.2.2.2.2 (tsupport (φ : Space (m+1) → ℝ))
      φ.hasCompactSupport φ.tsupport_subset F hF q hq hqφ
  have hread : f =ᵐ[SobolevSpace.domainMeasure (m+1) (V : Set (Space (m+1)))]
      reading φ :=
    Filter.EventuallyEq.trans hfrep
      ((matrixSmoothSourceReading_ae D C hC hA hPoint φ).filter_mono
        (ae_mono (domainMeasure_le hVD))).symm
  have hsame : f q=reading φ q := Measure.eqOn_open_of_ae_eq hread
    V.isOpen hf.continuous.continuousOn
      (matrixSmoothSourceReading_spec D C hC hA hPoint φ).1.continuous.continuousOn hqV
  have hprod : (fun y => F y*G (q,y)) =ᵐ[SobolevSpace.domainMeasure (m+1)
      (D.carrier : Set (Space (m+1)))] fun y => G (q,y)*φ y := by
    filter_upwards [compactTestSource_ae D.carrier D.bounded φ] with y hy
    rw [show F y=φ y from hy,mul_comm]
  exact ⟨hi.congr hprod,(integral_congr_ae hprod).symm.trans (he.trans hsame)⟩

theorem matrixKernel_weighted_integrable_at_pole
    (χ : SmoothTest D.carrier) (hχ : ∀ y∈D.carrier,0 ≤ χ y) :
    ∀ q∈D.carrier,Integrable (fun y => G (q,y)*χ y)
      (SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))) ∧
      (∫ y,G (q,y)*χ y ∂SobolevSpace.domainMeasure (m+1)
        (D.carrier : Set (Space (m+1)))) ≤ reading χ q := by
  intro q hq
  obtain ⟨β,hβ,_hβc,_hβD,hβrange,hβone,_hβshrink,hβoff⟩ :=
    exists_euclidean_pole_cutoffs (D.carrier : Set (Space (m+1))) D.carrier.isOpen q hq
  let φ (k : ℕ) : SmoothTest D.carrier :=
    smoothTestMul (fun y => 1-β k y) (contDiff_const.sub (hβ k)) χ
  have hφnonneg (k : ℕ) (y : Space (m+1)) (hy : y∈D.carrier) : 0 ≤ φ k y :=
    mul_nonneg (sub_nonneg.mpr (hβrange k y).2) (hχ y hy)
  have hφle (k : ℕ) (y : Space (m+1)) (hy : y∈D.carrier) : φ k y ≤ χ y := by
    change (1-β k y)*χ y ≤ χ y
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (sub_le_self 1 (hβrange k y).1) (hχ y hy)
  have hcheck (k : ℕ) : Integrable (fun y => G (q,y)*φ k y)
      (SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))) ∧
      (∫ y,G (q,y)*φ k y ∂SobolevSpace.domainMeasure (m+1)
        (D.carrier : Set (Space (m+1)))) ≤ reading χ q := by
    have hqK : q∉tsupport (φ k : Space (m+1) → ℝ) := by
      rw [notMem_tsupport_iff_eventuallyEq]
      filter_upwards [hβone k] with y hy
      change (1-β k y)*χ y=0
      rw [hy,sub_self,zero_mul]
    obtain ⟨hi,he⟩ := matrixKernel_represents_smooth_source_off_pole
      D C hC hA hPoint q hq (φ k) hqK
    exact ⟨hi,he.trans_le (matrixSourcePointValue_mono
      D C hC hA hPoint q hq (φ k) χ (hφle k))⟩
  have hGmeas : Measurable (fun y => G (q,y)) :=
    props.2.1.comp (measurable_const.prodMk measurable_id)
  have hGnonneg : ∀ y,0 ≤ G (q,y) := fun y => props.2.2.2.2.1 (q,y)
  have hdiag : G (q,q)=0 :=
    props.2.2.2.1 (q,q) (by simp [regularOffDiagonal])
  have hstable (y : Space (m+1)) :
      ∀ᶠ k : ℕ in atTop,G (q,y)*φ k y=G (q,y)*χ y := by
    by_cases hy : y=q
    · subst y
      filter_upwards with k
      rw [hdiag]
      simp only [zero_mul]
    · filter_upwards [hβoff y hy] with k hk
      change G (q,y)*((1-β k y)*χ y)=G (q,y)*χ y
      rw [hk,sub_zero,one_mul]
  apply WeightedCalderon.integrable_limit_of_nonnegative_integral_bound
    (fun y => G (q,y)*χ y) (fun k y => G (q,y)*φ k y) (reading χ q)
    (hGmeas.mul χ.continuous.measurable).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem D.carrier.isOpen.measurableSet] with y hy
    exact mul_nonneg (hGnonneg y) (hχ y hy)
  · exact fun k => (hcheck k).1
  · intro k
    filter_upwards [ae_restrict_mem D.carrier.isOpen.measurableSet] with y hy
    exact mul_nonneg (hGnonneg y) (hφnonneg k y hy)
  · exact .of_forall fun y => by
      rw [tendsto_congr' (hstable y)]
      exact tendsto_const_nhds
  · exact fun k => (hcheck k).2

end WeightedCalderon.PhysicalExterior
