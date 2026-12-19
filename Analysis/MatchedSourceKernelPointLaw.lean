module
public import MatchedSourceKernelCore
public import ResidualKernelDistributionHomogeneous

/-! Genuine local two-variable Green equations for the native inverse
kernel PLUS the ACTUAL homogeneous residual kernel. The same native
inverse/ellipticity witness is retained. Actual native product-test
inclusion, diagonal measure restriction and the derived ALL-test
residual equation prove the point-source law. No Green distribution,
density or residual PDE certificate is supplied.
Codex AI; attributed native matrix pole,
tensor-density residual and genuine test restriction proofs reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open WeightedCalderon.ConductivityMetric WeightedCalderon.DistributionRegularity
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Sobolev ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
variable (D : SmoothBoundedDomain (m+1))
variable (C : CalderonN.MetricField (m+1)) (hC : CalderonN.SmoothMetric univ C)
variable {α : ℝ} (hA : AEUniformlyElliptic
  (w1MatrixBase (globalSmoothTensorGraph D C hC 1)) α)
variable (R : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))) →L[ℝ]
  Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (D.carrier : Set (Space (m+1))))
variable (V : Set (Space (m+1)))
variable (hR : ∀ F,∀ σ : 𝓓((⊤ : Opens (Space (m+1))),ℝ),
  tsupport σ.toFun⊆V → ∀ u : Wkp0SpaceOn (m+1) 1 (2 : ENNReal)
    (D.carrier : Set (Space (m+1))),
  variableCoeffForm (multiplicationCoefficientOperator
    (w1MatrixBase (globalSmoothTensorGraph D C hC 1))) (R F)
      (cutoffH10 D.carrier.isOpen σ u)=0)
variable (ψ : 𝓓((⊤ : Opens (Space (m+1))),ℝ))
variable (N : Opens (Space (m+1))) (hND : N≤D.carrier)
variable (hNV : (N : Set (Space (m+1)))⊆V)
variable (hψone : EqOn ψ.toFun (fun _ => 1) (N : Set (Space (m+1))))
variable (K : Space (m+1)×Space (m+1) → ℝ)
variable (hK : ContDiffOn ℝ ∞ K
  (closure (D.carrier : Set (Space (m+1)))×ˢclosure (D.carrier : Set (Space (m+1)))))
local notation "μD" => SobolevSpace.domainMeasure (m+1)
  (D.carrier : Set (Space (m+1)))
variable (hRep : ∀ F : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))),
  (∀ x,Integrable (fun y => F y*K (x,y)) (SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))))) ∧
  (fun x => ∫ y,F y*K (x,y) ∂(SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))))) =ᵐ[(SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))))]
    fun x => ψ x*baseCoordCLM (R (mulLpLeft
      (testFunctionLpTop (Ω := (D.carrier : Set (Space (m+1)))) ψ) F)) x)
local notation "TA" => actualMatrixKernelDistribution D C hC hA
local notation "TK" => smoothResidualKernelDistribution D K
local notation "T" => matchedSourceKernelDistribution D C hC hA K N
local notation "I" => (TestFunction.monoCLM ℝ :
  𝓓(nativeProductDomain N N,ℝ) →L[ℝ] 𝓓(nativeProductDomain D.carrier D.carrier,ℝ))
local notation "a" => (fun i j x => C x i j)
local notation "haN" => (fun i j => (hC.1 i j).mono (subset_univ (N : Set (Space (m+1)))))
local notation "haD" => (fun i j => (hC.1 i j).mono (subset_univ (D.carrier : Set (Space (m+1)))))
local notation "op" => firstVariableMatrixOperatorCLM (Nat.succ_pos m) N N a haN
include hR hRep hND hNV hψone hK

theorem matchedSourceKernelDistribution_first_variable_point_source
    (Ψ : 𝓓(nativeProductDomain N N,ℝ)) :
    T (op Ψ)=∫ x,Ψ (x,x) ∂volume.restrict (N : Set (Space (m+1))) := by
  have hPoint := native_smooth_tensor_pointwise_elliptic_of_ae D C hC hA
  have hk := smoothResidualKernelDistribution_homogeneous_on_plateau
    D C hC R V hR ψ N hND hNV hψone K hK hRep Ψ
  change TA (I (op Ψ))+TK (I (op Ψ))=_
  rw [hk,add_zero]
  rw [←firstVariableMatrixOperatorCLM_inclusion (Nat.succ_pos m)
    N D.carrier hND a haN haD]
  rw [actualMatrixKernelDistribution_first_variable_point_source D C hC hA hPoint]
  have hd := native_product_diagonal_pairing_restrict N D.carrier hND (fun _ => (1 : ℝ)) Ψ
  simpa only [native_test_inclusion_apply (nativeProductDomain_mono hND),mul_one] using hd

theorem matchedSourceKernelDistribution_second_variable_point_source
    (hSym : ∀ x y,K (x,y)=K (y,x))
    (Ψ : 𝓓(nativeProductDomain N N,ℝ)) :
    T (nativeProductTestSwap N N (op (nativeProductTestSwap N N Ψ)))=
      ∫ x,Ψ (x,x) ∂volume.restrict (N : Set (Space (m+1))) := by
  rw [←matchedSourceKernelDistribution_swap D C hC hA K N hND hK hSym]
  have h := matchedSourceKernelDistribution_first_variable_point_source
    D C hC hA R V hR ψ N hND hNV hψone K hK hRep (nativeProductTestSwap N N Ψ)
  simpa only [nativeProductTestSwap_apply] using h

end WeightedCalderon.PhysicalExterior
