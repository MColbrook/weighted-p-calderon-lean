module
public import SmoothResidualKernelDistribution
public import NativeSmoothEllipticityPointwise
public import NativeMatrixProductRestriction
public import PhysicalH10ResidualDensity

/-! The actual native Dirichlet kernel PLUS the genuine smooth physical
residual kernel gives one local LF distribution, with literal joint
function reading and symmetry. The EXACT already selected native
ellipticity witness/inverse is retained. Source/operator identification
and local Green equations are proved in the subsequent leaves.
Codex AI; attributed actual inverse/residual
function distributions, true native restriction and full-support
pointwise ellipticity are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open WeightedCalderon.ConductivityMetric WeightedCalderon.DistributionRegularity
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Sobolev ContDiff Distributions InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
variable (D : SmoothBoundedDomain (m+1))
variable (C : CalderonN.MetricField (m+1)) (hC : CalderonN.SmoothMetric univ C)
variable {α : ℝ} (hA : AEUniformlyElliptic
  (w1MatrixBase (globalSmoothTensorGraph D C hC 1)) α)
variable (K : Space (m+1)×Space (m+1) → ℝ)
variable (N : Opens (Space (m+1)))
local notation "μD" => SobolevSpace.domainMeasure (m+1)
  (D.carrier : Set (Space (m+1)))
local notation "TA" => actualMatrixKernelDistribution D C hC hA
local notation "TK" => smoothResidualKernelDistribution D K
local notation "Kern" => actualMatrixSourceKernel D C hC hA
  (D.carrier : Set (Space (m+1))) D.carrier.isOpen (subset_refl _)
local notation "I" => (TestFunction.monoCLM ℝ :
  𝓓(nativeProductDomain N N,ℝ) →L[ℝ] 𝓓(nativeProductDomain D.carrier D.carrier,ℝ))

def matchedSourceKernelDistribution : 𝓓'(nativeProductDomain N N,ℝ) :=
  (TA+TK).comp I

variable (hND : N≤D.carrier)
variable (hK : ContDiffOn ℝ ∞ K
  (closure (D.carrier : Set (Space (m+1)))×ˢclosure (D.carrier : Set (Space (m+1)))))
include hND hK

theorem matchedSourceKernelDistribution_apply
    (Ψ : 𝓓(nativeProductDomain N N,ℝ)) :
    Integrable (fun z => Ψ z*(Kern z+K z)) ((μD).prod μD) ∧
      matchedSourceKernelDistribution D C hC hA K N Ψ=
        ∫ z,Ψ z*(Kern z+K z) ∂((μD).prod μD) := by
  have hPoint := native_smooth_tensor_pointwise_elliptic_of_ae D C hC hA
  have hIa := actualMatrixKernelDistribution_integrable_test D C hC hA hPoint (I Ψ)
  have hIk := smoothResidualKernelDistribution_integrable_test D K hK (I Ψ)
  have heq : (fun z => Ψ z*(Kern z+K z))=
      (fun z => I Ψ z*Kern z+I Ψ z*K z) := by
    funext z
    rw [native_test_inclusion_apply (nativeProductDomain_mono hND)]
    ring
  refine ⟨heq.symm ▸ hIa.add hIk,?_⟩
  change TA (I Ψ)+TK (I Ψ)=_
  rw [actualMatrixKernelDistribution_apply D C hC hA hPoint,
    smoothResidualKernelDistribution_apply D K hK,←integral_add hIa hIk]
  rw [heq]

theorem matchedSourceKernelDistribution_swap
    (hSym : ∀ x y,K (x,y)=K (y,x))
    (Ψ : 𝓓(nativeProductDomain N N,ℝ)) :
    matchedSourceKernelDistribution D C hC hA K N Ψ=
      matchedSourceKernelDistribution D C hC hA K N (nativeProductTestSwap N N Ψ) := by
  have hPoint := native_smooth_tensor_pointwise_elliptic_of_ae D C hC hA
  change TA (I Ψ)+TK (I Ψ)=TA (I (nativeProductTestSwap N N Ψ))+
    TK (I (nativeProductTestSwap N N Ψ))
  rw [←nativeProductTestSwap_inclusion N D.carrier hND Ψ]
  rw [←actualMatrixKernelDistribution_swap D C hC hA hPoint,
    ←smoothResidualKernelDistribution_swap D K hK hSym]

end WeightedCalderon.PhysicalExterior
