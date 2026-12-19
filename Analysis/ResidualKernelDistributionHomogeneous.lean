module
public import SmoothResidualKernelDistribution
public import ResidualCutoffCompactTestEquation
public import NativeMatrixProductRestriction
public import NativeTensorDensity

/-! The constructed smooth residual kernel satisfies the actual local
matrix distribution equation against EVERY product test on the true
cutoff plateau. The proof first derives the compact tensor-source
pairing from the ALL-cutoff-H01 weak equation, then uses the proved
native LF tensor extensionality. No product-test density, distribution
PDE or kernel column law is supplied.
Codex AI; attributed actual residual kernel,
native matrix/cutoff IBP and genuine native tensor-density proofs reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open WeightedCalderon.ConductivityMetric WeightedCalderon.DistributionRegularity
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Sobolev ContDiff Distributions InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 10000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}

theorem smoothResidualKernelDistribution_homogeneous_on_plateau
    (D : SmoothBoundedDomain (m+1))
    (C : CalderonN.MetricField (m+1)) (hC : CalderonN.SmoothMetric univ C)
    (R : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))) →L[ℝ]
      Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (D.carrier : Set (Space (m+1))))
    (V : Set (Space (m+1)))
    (hR : ∀ F,∀ σ : 𝓓((⊤ : Opens (Space (m+1))),ℝ),
      tsupport σ.toFun⊆V → ∀ u : Wkp0SpaceOn (m+1) 1 (2 : ENNReal)
        (D.carrier : Set (Space (m+1))),
      variableCoeffForm (multiplicationCoefficientOperator
        (w1MatrixBase (globalSmoothTensorGraph D C hC 1))) (R F)
          (cutoffH10 D.carrier.isOpen σ u)=0)
    (ψ : 𝓓((⊤ : Opens (Space (m+1))),ℝ))
    (N : Opens (Space (m+1))) (hND : N≤D.carrier)
    (hNV : (N : Set (Space (m+1)))⊆V)
    (hψone : EqOn ψ.toFun (fun _ => 1) (N : Set (Space (m+1))))
    (K : Space (m+1)×Space (m+1) → ℝ)
    (hK : ContDiffOn ℝ ∞ K
      (closure (D.carrier : Set (Space (m+1)))×ˢclosure (D.carrier : Set (Space (m+1)))))
    (hRep : ∀ F : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))),
      (∀ x,Integrable (fun y => F y*K (x,y))
        (SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))))) ∧
      (fun x => ∫ y,F y*K (x,y) ∂SobolevSpace.domainMeasure (m+1)
        (D.carrier : Set (Space (m+1)))) =ᵐ[SobolevSpace.domainMeasure (m+1)
          (D.carrier : Set (Space (m+1)))]
        fun x => ψ x*baseCoordCLM (R (mulLpLeft
          (testFunctionLpTop (Ω := (D.carrier : Set (Space (m+1)))) ψ) F)) x) :
    ∀ Ψ : 𝓓(nativeProductDomain N N,ℝ),
      smoothResidualKernelDistribution D K
        ((TestFunction.monoCLM ℝ :
          𝓓(nativeProductDomain N N,ℝ) →L[ℝ]
            𝓓(nativeProductDomain D.carrier D.carrier,ℝ))
          (firstVariableMatrixOperatorCLM (Nat.succ_pos m) N N
            (fun i j x => C x i j)
            (fun i j => (hC.1 i j).mono (subset_univ _)) Ψ))=0 := by
  letI : NeZero (m+1) := ⟨Nat.succ_ne_zero m⟩
  let a := fun i j x => C x i j
  let ha := fun i j => contDiffOn_univ.mp (hC.1 i j)
  let haN := fun i j => (hC.1 i j).mono (subset_univ (N : Set (Space (m+1))))
  let haD := fun i j => (hC.1 i j).mono (subset_univ (D.carrier : Set (Space (m+1))))
  let inc : 𝓓(N,ℝ) →L[ℝ] 𝓓(D.carrier,ℝ) := TestFunction.monoCLM ℝ
  let I : 𝓓(nativeProductDomain N N,ℝ) →L[ℝ]
      𝓓(nativeProductDomain D.carrier D.carrier,ℝ) := TestFunction.monoCLM ℝ
  let op := firstVariableMatrixOperatorCLM (Nat.succ_pos m) N N a haN
  let Tloc := (smoothResidualKernelDistribution D K).comp I
  have hz : Tloc.comp op=0 := by
    apply native_distribution_eq_zero_of_tensor_tests N N
    intro φ f
    change smoothResidualKernelDistribution D K
      (I (op (nativeTensorTest N N φ f)))=0
    rw [firstVariableMatrixOperatorCLM_tensor,nativeTensorTest_inclusion N D.carrier hND]
    rw [←nativeLocalMatrixOperatorCLM_inclusion (Nat.succ_pos m)
      N D.carrier hND a haN haD φ]
    rw [nativeLocalMatrixOperatorCLM_eq_global_test (Nat.succ_pos m) D.carrier a ha]
    rw [smoothResidualKernelDistribution_tensor_source D K hK R ψ hRep]
    have hφfun : ((inc φ) : Space (m+1) → ℝ)=φ :=
      funext (native_test_inclusion_apply hND φ)
    have hφN : tsupport ((inc φ) : Space (m+1) → ℝ)⊆(N : Set (Space (m+1))) := by
      rw [hφfun]
      exact φ.tsupport_subset
    exact actual_residual_cutoff_compact_matrix_source_pairing_zero
      D C hC R V hR ψ (N : Set (Space (m+1))) N.isOpen hNV hψone
      (mulLpLeft (testFunctionLpTop (Ω := (D.carrier : Set (Space (m+1)))) ψ)
        (compactTestSource D.carrier D.bounded (inc f))) (inc φ) hφN
  intro Ψ
  have he := congrArg (fun T : 𝓓'(nativeProductDomain N N,ℝ) => T Ψ) hz
  exact he

end WeightedCalderon.PhysicalExterior
