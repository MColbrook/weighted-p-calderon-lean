module
public import HomogeneousCollarKernel

/-! The constructed joint collar kernel represents the original
same-cutoff operator as a literal L2 integral, with no supplied point
reading. Both pole/source variables may approach the physical boundary.
This forgets the internal Riesz reader only AFTER proving its actual AE
identity. Within-closure smoothness remains distinct from an ambient
smooth extension. Imported proofs retain attribution. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.ConductivityMetric
open scoped ENNReal InnerProductSpace Sobolev Distributions ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {m : ℕ}

 theorem actual_symmetric_homogeneous_collar_kernel_representation
    (D : SmoothBoundedDomain (m+1)) (G : CalderonN.MetricField (m+1))
    (hG : CalderonN.SmoothMetric univ G)
    (R : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))) →L[ℝ]
      H¹₀((D.carrier : Set (Space (m+1)))))
    (hsym : ∀ F H : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))),
      ⟪baseCoordCLM (R F),H⟫_ℝ = ⟪F,baseCoordCLM (R H)⟫_ℝ)
    (V : Set (Space (m+1)))
    (hR : ∀ z,∀ σ : 𝓓((⊤ : Opens (Space (m+1))),ℝ),
      tsupport σ.toFun ⊆ V → ∀ v : H¹₀((D.carrier : Set (Space (m+1)))),
      variableCoeffForm (multiplicationCoefficientOperator
        (w1MatrixBase (globalSmoothTensorGraph D G hG 1))) (R z)
        (cutoffH10 D.carrier.isOpen σ v) = 0)
    (η : 𝓓((⊤ : Opens (Space (m+1))),ℝ)) (hηV : tsupport η.toFun ⊆ V)
    (W : Set (Space (m+1))) (hW : IsOpen W) (hηone : EqOn η.toFun (fun _ => 1) W)
    (ψ : 𝓓((⊤ : Opens (Space (m+1))),ℝ)) (hψ : tsupport ψ.toFun ⊆ W) :
    ∃ K : Space (m+1) × Space (m+1) → ℝ,
      ContDiffOn ℝ ∞ K (closure (D.carrier : Set (Space (m+1))) ×ˢ
        closure (D.carrier : Set (Space (m+1)))) ∧
      (∀ x y,K (x,y) = K (y,x)) ∧
      ∀ F : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))),
        (∀ x,Integrable (fun y => F y*K (x,y))
          (SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))))) ∧
        (fun x => ∫ y,F y*K (x,y) ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))))
          =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))]
            fun x => ψ.toFun x*baseCoordCLM (R (mulLpLeft
              (testFunctionLpTop (Ω := (D.carrier : Set (Space (m+1)))) ψ) F)) x := by
  obtain ⟨e,K,he,hK,hs,heAE,hKAE,hrep⟩ :=
    actual_symmetric_homogeneous_collar_exists_joint_kernel D G hG R hsym V hR η hηV W hW hηone ψ hψ
  refine ⟨K,hK,hs,?_⟩
  intro F
  refine ⟨fun x => (hrep x F).1,?_⟩
  filter_upwards [heAE (readoutDenseMap (baseCoordCLM.comp R)
    (mulLpLeft (testFunctionLpTop (Ω := (D.carrier : Set (Space (m+1)))) ψ) F))] with x hx
  exact (hrep x F).2.trans hx

end WeightedCalderon.GreenSource
