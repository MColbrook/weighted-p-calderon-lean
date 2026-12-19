module
public import MatrixCompactTestInverse
public import ShrinkingMatrixTests
public import MatrixKernelColumnShrinking

/-! Genuine arbitrary smooth-SPD matrix-kernel point-source law.
Constructed shrinking quadratic operator tests, exact native inverse
action and true pole-row L1 dominated convergence remove the possible
point residual. No point-source, shrinking-family or inverse certificate
is supplied. Codex AI; residual algebra adapts
UniformResidualVanishing and retains its attributed OpenAICalderon
Green-pole strategy and actual native/Mathlib analytic proofs. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.GraphSpace.BoundaryRegularity
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open WeightedCalderon.ConductivityMetric WeightedCalderon.DistributionRegularity
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Sobolev InnerProductSpace Distributions ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8000
set_option quotPrecheck false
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
local notation "point" => matrixSourcePointValue D C hC hA hPoint
local notation "column" => matrixKernelColumnIntegral D C hC hA hPoint
local notation "op" => matrixTestOperator (fun i j x => C x i j)
  (fun i j => contDiffOn_univ.mp (hC.1 i j)) D.carrier

include hPoint

theorem matrixKernelColumn_eq_actual_inverse_point
    (q : Space (m+1)) (hq : q∈D.carrier) :
    ∀ ψ : SmoothTest D.carrier,column q hq ψ=point q hq ψ := by
  obtain ⟨φ,κ,B,K,_hκtrace,hκ,_hB,hK,hKD,hjets,hzero⟩ :=
    exists_shrinking_uniform_matrix_tests D C hC q hq
  obtain ⟨β,hβ,hβc,hβD,_hβrange,hβone,_hβsmall,_hβzero⟩ :=
    exists_euclidean_pole_cutoffs (D.carrier : Set (Space (m+1))) D.carrier.isOpen q hq
  let η : SmoothTest D.carrier := ⟨β 0,hβ 0,hβc 0,hβD 0⟩
  have hηq : η q=1 := by
    have h : {y : Space (m+1) | β 0 y=1} ∈ 𝓝 q := hβone 0
    exact (mem_of_mem_nhds h : q∈{y : Space (m+1) | β 0 y=1})
  let b := point q hq η-column q hq η
  have hr (ψ : SmoothTest D.carrier) : point q hq ψ-column q hq ψ=ψ q*b :=
    matrixSourcePointValue_residual_eq_mul_value D C hC hA hPoint q hq η hηq ψ
  have hv (k : ℕ) : point q hq (op (φ k))=0 :=
    (matrixSourcePointValue_compact_test_operator D C hC hA hPoint q hq (φ k)).trans
      (hjets k).1
  have he (k : ℕ) : column q hq (op (φ k))= -(κ*b) := by
    have h := hr (op (φ k))
    rw [hv,(hjets k).2.1] at h
    linarith
  have hT := matrixKernelColumnIntegral_tendsto_zero D C hC hA hPoint
    q hq K hK hKD (fun k => op (φ k)) (fun k => (hjets k).2.2.1)
    B (fun k => (hjets k).2.2.2) hzero
  have hb : b=0 := by
    have hc : Tendsto (fun k => column q hq (op (φ k))) atTop (𝓝 (-(κ*b))) :=
      tendsto_const_nhds.congr (fun k => (he k).symm)
    have hz : κ*b=0 := neg_eq_zero.mp (tendsto_nhds_unique hc hT)
    exact (mul_eq_zero.mp hz).resolve_left (ne_of_gt hκ)
  intro ψ
  have h := hr ψ
  rw [hb,mul_zero] at h
  exact (sub_eq_zero.mp h).symm

theorem matrixKernel_represents_every_compact_smooth_source
    (q : Space (m+1)) (hq : q∈D.carrier) (φ : SmoothTest D.carrier) :
    Integrable (fun y => Kern (q,y)*φ y)
      (SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))) ∧
      (∫ y,Kern (q,y)*φ y ∂SobolevSpace.domainMeasure (m+1)
        (D.carrier : Set (Space (m+1))))=
          matrixSmoothSourceReading D C hC hA hPoint φ q :=
  ⟨matrixKernel_integrable_mul_smoothTest D C hC hA hPoint q hq φ,
    matrixKernelColumn_eq_actual_inverse_point D C hC hA hPoint q hq φ⟩

theorem matrixKernel_distribution_point_source
    (q : Space (m+1)) (hq : q∈D.carrier) (φ : SmoothTest D.carrier) :
    Integrable (fun y => Kern (q,y)*
      (-(CalderonN.Elliptic.Lop (fun i j x => C x i j) φ y)))
      (SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))) ∧
      (∫ y,Kern (q,y)*(-(CalderonN.Elliptic.Lop
        (fun i j x => C x i j) φ y))
        ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))))=φ q := by
  refine ⟨matrixKernel_integrable_mul_smoothTest D C hC hA hPoint q hq (op φ),?_⟩
  exact (matrixKernelColumn_eq_actual_inverse_point D C hC hA hPoint q hq (op φ)).trans
    (matrixSourcePointValue_compact_test_operator D C hC hA hPoint q hq φ)

end WeightedCalderon.PhysicalExterior
