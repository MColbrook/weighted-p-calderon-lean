module
public import MatrixKernelFunctionDistribution
public import MatrixKernelPointSource
public import RootFirstVariableMatrixSlice

/-! Full two-variable distribution point-source laws for the actual
source-constructed arbitrary smooth-SPD matrix kernel. Actual compact
slices commute with the genuine first-variable LF matrix operator.
The proved pole law applies to each true slice; joint local L1 supplies
the genuine product-test integrability and Bochner Fubini exchange.
The second-variable equation follows from actual distribution symmetry.
No supplied distribution, tensor-only density, point law or Fubini
certificate. Codex AI; attributed root native
slice/operator proofs and Mathlib actual distribution/Fubini are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.GraphSpace.BoundaryRegularity
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open WeightedCalderon.ConductivityMetric WeightedCalderon.DistributionRegularity
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Sobolev ContDiff Distributions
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
local notation "μD" => SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))
local notation "O" => nativeProductDomain D.carrier D.carrier
local notation "T" => actualMatrixKernelDistribution D C hC hA
local notation "a" => (fun i j x => C x i j)
local notation "ha" => (fun i j => (hC.1 i j).mono
  (subset_univ (D.carrier : Set (Space (m+1)))))
local notation "op" => firstVariableMatrixOperatorCLM
  (Nat.succ_pos m) D.carrier D.carrier a ha
include hPoint

theorem actualMatrixKernelDistribution_first_variable_point_source
    (Ψ : 𝓓(O,ℝ)) :
    T (op Ψ)=∫ x,Ψ (x,x) ∂μD := by
  have hI := actualMatrixKernelDistribution_integrable_test D C hC hA hPoint (op Ψ)
  have hrow (y : Space (m+1)) (hy : y∈D.carrier) :
      (∫ x,op Ψ (x,y)*Kern (x,y) ∂μD)=Ψ (y,y) := by
    let φ := firstVariableSliceTest D.carrier D.carrier Ψ y
    have hslice (x : Space (m+1)) : op Ψ (x,y)=
        -(CalderonN.Elliptic.Lop a φ x) := by
      have hs := congrArg (fun f : SmoothTest D.carrier => f x)
        (firstVariableMatrixOperatorCLM_slice (Nat.succ_pos m)
          D.carrier D.carrier a ha Ψ y)
      exact hs.trans (nativeLocalMatrixOperatorCLM_apply
        (Nat.succ_pos m) D.carrier a ha φ x)
    have hp := matrixKernel_distribution_point_source D C hC hA hPoint y hy φ
    calc
      _ = ∫ x,Kern (y,x)*(-(CalderonN.Elliptic.Lop a φ x)) ∂μD := by
        apply integral_congr_ae
        filter_upwards with x
        rw [hslice]
        have hs := (actualMatrixSourceKernel_properties D C hC hA
          (D.carrier : Set (Space (m+1))) D.carrier.isOpen (subset_refl _)).2.2.1 x y
        rw [hs,mul_comm]
      _ = Ψ (y,y) := hp.2
  rw [actualMatrixKernelDistribution_apply D C hC hA hPoint]
  calc
    _ = ∫ y,∫ x,op Ψ (x,y)*Kern (x,y) ∂μD ∂μD :=
      integral_prod_symm (fun z => op Ψ z*Kern z) hI
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem D.carrier.isOpen.measurableSet] with y hy
      exact hrow y hy

theorem actualMatrixKernelDistribution_second_variable_point_source
    (Ψ : 𝓓(O,ℝ)) :
    T (nativeProductTestSwap D.carrier D.carrier
      (op (nativeProductTestSwap D.carrier D.carrier Ψ)))=
        ∫ x,Ψ (x,x) ∂μD := by
  rw [←actualMatrixKernelDistribution_swap D C hC hA hPoint]
  have h := actualMatrixKernelDistribution_first_variable_point_source
    D C hC hA hPoint (nativeProductTestSwap D.carrier D.carrier Ψ)
  simpa only [nativeProductTestSwap_apply] using h

end WeightedCalderon.PhysicalExterior
