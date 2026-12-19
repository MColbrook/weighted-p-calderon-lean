module
public import MatchedSourceKernelCore
public import CompactSourcePlateau

/-! The local kernel distribution is bound to the EXACT original
physical source Q, not a replaceable fundamental solution. The residual
is literally Q minus the SAME native inverse used to construct the
classical kernel. Actual source/cutoff fixed-point identities on the
true plateau remove both cutoffs in the tensor action, then native
linearity cancels that identical inverse. No Q readout equality or
Green source certificate is assumed.
Codex AI; attributed native inverse/residual
tensor readings, true compact sources and plateau multipliers reused. -/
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
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
variable (D : SmoothBoundedDomain (m+1))
variable (C : CalderonN.MetricField (m+1)) (hC : CalderonN.SmoothMetric univ C)
variable {α : ℝ} (hA : AEUniformlyElliptic
  (w1MatrixBase (globalSmoothTensorGraph D C hC 1)) α)
variable (Q : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))) →L[ℝ]
  Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (D.carrier : Set (Space (m+1))))
variable (ψ : 𝓓((⊤ : Opens (Space (m+1))),ℝ))
variable (N : Opens (Space (m+1))) (hND : N≤D.carrier)
variable (hψone : EqOn ψ.toFun (fun _ => 1) (N : Set (Space (m+1))))
variable (K : Space (m+1)×Space (m+1) → ℝ)
variable (hK : ContDiffOn ℝ ∞ K
  (closure (D.carrier : Set (Space (m+1)))×ˢclosure (D.carrier : Set (Space (m+1)))))
local notation "μD" => SobolevSpace.domainMeasure (m+1)
  (D.carrier : Set (Space (m+1)))
local notation "A" => w1MatrixBase (globalSmoothTensorGraph D C hC 1)
local notation "S" => matrixDirichletSource (Nat.succ_pos m) D.bounded A hA
local notation "R" => matchedPhysicalSourceResidual (Nat.succ_pos m) D.bounded A hA Q
local notation "Mψ" => mulLpLeft
  (testFunctionLpTop (Ω := (D.carrier : Set (Space (m+1)))) ψ)
variable (hRep : ∀ F : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))),
  (∀ x,Integrable (fun y => F y*K (x,y)) (SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))))) ∧
  (fun x => ∫ y,F y*K (x,y) ∂(SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))))) =ᵐ[(SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))))]
    fun x => ψ x*baseCoordCLM (matchedPhysicalSourceResidual (Nat.succ_pos m) D.bounded (w1MatrixBase (globalSmoothTensorGraph D C hC 1)) hA Q (mulLpLeft (testFunctionLpTop (Ω := (D.carrier : Set (Space (m+1)))) ψ) F)) x)
local notation "inc" => (TestFunction.monoCLM ℝ :
  𝓓(N,ℝ) →L[ℝ] 𝓓(D.carrier,ℝ))
include hND hψone hK hRep

theorem matchedSourceKernelDistribution_tensor_actual_source
    (φ f : SmoothTest N) :
    matchedSourceKernelDistribution D C hC hA K N (nativeTensorTest N N φ f)=
      ⟪compactTestSource D.carrier D.bounded (inc φ),
        baseCoordCLM (Q (compactTestSource D.carrier D.bounded (inc f)))⟫_ℝ := by
  have hPoint := native_smooth_tensor_pointwise_elliptic_of_ae D C hC hA
  have hφfun : ((inc φ) : Space (m+1) → ℝ)=φ :=
    funext (native_test_inclusion_apply hND φ)
  have hffun : ((inc f) : Space (m+1) → ℝ)=f :=
    funext (native_test_inclusion_apply hND f)
  have hφN : tsupport ((inc φ) : Space (m+1) → ℝ)⊆(N : Set (Space (m+1))) := by
    rw [hφfun]
    exact φ.tsupport_subset
  have hfN : tsupport ((inc f) : Space (m+1) → ℝ)⊆(N : Set (Space (m+1))) := by
    rw [hffun]
    exact f.tsupport_subset
  have hFix := compactTestSource_fixed_by_actual_plateau D ψ
    (N : Set (Space (m+1))) hψone (inc f) hfN
  change actualMatrixKernelDistribution D C hC hA
      ((TestFunction.monoCLM ℝ :
        𝓓(nativeProductDomain N N,ℝ) →L[ℝ]
          𝓓(nativeProductDomain D.carrier D.carrier,ℝ)) (nativeTensorTest N N φ f))+
    smoothResidualKernelDistribution D K
      ((TestFunction.monoCLM ℝ :
        𝓓(nativeProductDomain N N,ℝ) →L[ℝ]
          𝓓(nativeProductDomain D.carrier D.carrier,ℝ)) (nativeTensorTest N N φ f))=_
  rw [nativeTensorTest_inclusion N D.carrier hND]
  rw [actualMatrixKernelDistribution_tensor_native_inverse D C hC hA hPoint,
    smoothResidualKernelDistribution_tensor_source D K hK R ψ hRep,hFix]
  rw [compactTestSource_cutoff_pairing_on_actual_plateau D ψ
    (N : Set (Space (m+1))) hψone (inc φ) hφN]
  change ⟪compactTestSource D.carrier D.bounded (inc φ),
      baseCoordCLM (S (compactTestSource D.carrier D.bounded (inc f)))⟫_ℝ+
    ⟪compactTestSource D.carrier D.bounded (inc φ),
      baseCoordCLM (Q (compactTestSource D.carrier D.bounded (inc f))-
        S (compactTestSource D.carrier D.bounded (inc f)))⟫_ℝ=_
  rw [map_sub,inner_sub_right]
  ring

end WeightedCalderon.PhysicalExterior
