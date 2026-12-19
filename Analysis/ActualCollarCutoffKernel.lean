module
public import HomogeneousCollarKernelRepresentation
public import CompactSmoothMetricExtension

/-! Constructed nested physical collar cutoffs and a genuine joint smooth
kernel of an actual symmetric homogeneous residual. Compactness of the
original whole frontier and an actual open homogeneous window are the only
localization inputs. Cutoffs and kernel are constructed, not supplied.
Codex AI. Reuses the attributed cutoff, true native
matrix Dirichlet regularity, Hilbert/Riesz and collar-kernel proofs. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open WeightedCalderon.ConductivityMetric
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Sobolev InnerProductSpace Distributions ContDiff
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}

theorem exists_actual_whole_frontier_cutoff_residual_kernel
    (D Dhat : SmoothBoundedDomain (m+1))
    (C : CalderonN.MetricField (m+1)) (hC : CalderonN.SmoothMetric univ C)
    (R : DerivLp (m+1) 2 (Dhat.carrier : Set (Space (m+1))) →L[ℝ]
      Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (Dhat.carrier : Set (Space (m+1))))
    (hsym : ∀ F H,⟪baseCoordCLM (R F),H⟫_ℝ = ⟪F,baseCoordCLM (R H)⟫_ℝ)
    (V : Set (Space (m+1))) (hV : IsOpen V)
    (hΓV : frontier (D.carrier : Set (Space (m+1)))⊆V)
    (hR : ∀ F,∀ σ : 𝓓((⊤ : Opens (Space (m+1))),ℝ),
      tsupport σ.toFun⊆V → ∀ v : Wkp0SpaceOn (m+1) 1 (2 : ENNReal)
        (Dhat.carrier : Set (Space (m+1))),
      variableCoeffForm (multiplicationCoefficientOperator
        (w1MatrixBase (globalSmoothTensorGraph Dhat C hC 1))) (R F)
          (cutoffH10 Dhat.carrier.isOpen σ v)=0) :
    ∃ (η ψ : 𝓓((⊤ : Opens (Space (m+1))),ℝ))
      (V0 V1 : Set (Space (m+1))) (h0 : IsOpen V0) (h1 : IsOpen V1),
      frontier (D.carrier : Set (Space (m+1)))⊆V1 ∧ V1⊆V0 ∧ V0⊆V ∧
      tsupport η.toFun⊆V ∧ EqOn η.toFun (fun _ => 1) V0 ∧
      tsupport ψ.toFun⊆V0 ∧ EqOn ψ.toFun (fun _ => 1) V1 ∧
      (∀ x,0≤η.toFun x ∧ η.toFun x≤1) ∧
      (∀ x,0≤ψ.toFun x ∧ ψ.toFun x≤1) ∧
      ∃ K : Space (m+1) × Space (m+1) → ℝ,
        ContDiffOn ℝ ∞ K (closure (Dhat.carrier : Set (Space (m+1))) ×ˢ
          closure (Dhat.carrier : Set (Space (m+1)))) ∧
        (∀ x y,K (x,y)=K (y,x)) ∧
        ∀ F : DerivLp (m+1) 2 (Dhat.carrier : Set (Space (m+1))),
          (∀ x,Integrable (fun y => F y*K (x,y))
            (SobolevSpace.domainMeasure (m+1) (Dhat.carrier : Set (Space (m+1))))) ∧
          (fun x => ∫ y,F y*K (x,y) ∂SobolevSpace.domainMeasure (m+1)
            (Dhat.carrier : Set (Space (m+1))))
            =ᵐ[SobolevSpace.domainMeasure (m+1) (Dhat.carrier : Set (Space (m+1)))]
              fun x => ψ.toFun x*baseCoordCLM (R (mulLpLeft
                (testFunctionLpTop (Ω := (Dhat.carrier : Set (Space (m+1)))) ψ) F)) x := by
  have hK : IsCompact (frontier (D.carrier : Set (Space (m+1)))) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_frontier
      (D.bounded.closure.subset frontier_subset_closure)
  obtain ⟨η0,V0,hη,hηc,hηV,h0,hΓ0,h0V,hηone,hηrange⟩ :=
    WeightedCalderon.Extension.exists_cutoff_one_near_compact
      (frontier (D.carrier : Set (Space (m+1)))) V hK hV hΓV
  obtain ⟨ψ0,V1,hψ,hψc,hψ0,h1,hΓ1,h10,hψone,hψrange⟩ :=
    WeightedCalderon.Extension.exists_cutoff_one_near_compact
      (frontier (D.carrier : Set (Space (m+1)))) V0 hK h0 hΓ0
  let η : 𝓓((⊤ : Opens (Space (m+1))),ℝ) := ⟨η0,hη,hηc,subset_univ _⟩
  let ψ : 𝓓((⊤ : Opens (Space (m+1))),ℝ) := ⟨ψ0,hψ,hψc,subset_univ _⟩
  obtain ⟨K,hKs,hKsym,hKrep⟩ :=
    actual_symmetric_homogeneous_collar_kernel_representation
      Dhat C hC R hsym V hR η hηV V0 h0 hηone ψ hψ0
  exact ⟨η,ψ,V0,V1,h0,h1,hΓ1,h10,h0V,hηV,hηone,hψ0,hψone,
    hηrange,hψrange,K,hKs,hKsym,hKrep⟩

end WeightedCalderon.PhysicalExterior
