module
public import TwoCutoffHomogeneousSource
public import MatrixSameCutoffSymmetry
public import HomogeneousCollarKernelRepresentation

/-! A genuine jointly smooth kernel for the separated two-cutoff block
of the ACTUAL arbitrary smooth-SPD native matrix Dirichlet inverse.
The inverse, ellipticity, symmetry, local homogeneous block equation
and true kernel are constructed from the original matrix field and
the actual cutoff/room geometry. No inverse, Green germ, Riesz reader,
homogeneity or kernel certificate is supplied. Cross-room identification
with the original source is a separate exact readout step.
Codex AI; attributed native matrix solve, genuine
two-room weak cutoff calculation and actual homogeneous Riesz/Morrey
kernel ladder reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open WeightedCalderon.ConductivityMetric
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Sobolev InnerProductSpace Distributions ContDiff
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 10000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}

theorem exists_matrix_inverse_two_room_cutoff_kernel
    (D : SmoothBoundedDomain (m+1))
    (C : CalderonN.MetricField (m+1)) (hC : CalderonN.SmoothMetric univ C)
    (V W : Opens (Space (m+1)))
    (hVD : (V : Set (Space (m+1)))⊆D.carrier)
    (hWD : (W : Set (Space (m+1)))⊆D.carrier)
    (χ η : 𝓓((⊤ : Opens (Space (m+1))),ℝ))
    (hχV : EqOn χ.toFun (fun _ => 1) (V : Set (Space (m+1))))
    (hχW : EqOn χ.toFun (fun _ => 0) (W : Set (Space (m+1))))
    (hηV : EqOn η.toFun (fun _ => 0) (V : Set (Space (m+1))))
    (hηW : EqOn η.toFun (fun _ => 1) (W : Set (Space (m+1))))
    (hzero : ∀ x,χ.toFun x*η.toFun x=0)
    (ρ : 𝓓((⊤ : Opens (Space (m+1))),ℝ))
    (hρ : tsupport ρ.toFun⊆(V : Set (Space (m+1)))∪(W : Set (Space (m+1))))
    (Z : Set (Space (m+1))) (hZ : IsOpen Z)
    (hρone : EqOn ρ.toFun (fun _ => 1) Z)
    (ψ : 𝓓((⊤ : Opens (Space (m+1))),ℝ)) (hψ : tsupport ψ.toFun⊆Z) :
    let A := w1MatrixBase (globalSmoothTensorGraph D C hC 1)
    ∃ (α : ℝ) (hA : AEUniformlyElliptic A α),
      let Q := matrixDirichletSource (Nat.succ_pos m) D.bounded A hA
      let R := symmetricTwoCutoffSource D Q χ η
      ∃ K : Space (m+1) × Space (m+1) → ℝ,
        ContDiffOn ℝ ∞ K (closure (D.carrier : Set (Space (m+1))) ×ˢ
          closure (D.carrier : Set (Space (m+1)))) ∧
        (∀ x y,K (x,y)=K (y,x)) ∧
        ∀ F : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))),
          (∀ x,Integrable (fun y => F y*K (x,y))
            (SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))))) ∧
          (fun x => ∫ y,F y*K (x,y) ∂SobolevSpace.domainMeasure (m+1)
            (D.carrier : Set (Space (m+1))))
            =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))]
              fun x => ψ.toFun x*baseCoordCLM (R (mulLpLeft
                (testFunctionLpTop (Ω := (D.carrier : Set (Space (m+1)))) ψ) F)) x := by
  dsimp only
  let A := w1MatrixBase (globalSmoothTensorGraph D C hC 1)
  obtain ⟨α,hA⟩ := globalSmoothTensorGraph_exists_uniformlyElliptic D C hC 1
  change AEUniformlyElliptic A α at hA
  let Q := matrixDirichletSource (Nat.succ_pos m) D.bounded A hA
  let R := symmetricTwoCutoffSource D Q χ η
  have hSym : ∀ F H,⟪baseCoordCLM (R F),H⟫_ℝ =
      ⟪F,baseCoordCLM (R H)⟫_ℝ :=
    symmetricTwoCutoffSource_selfadjoint D Q
      (matrixDirichletSource_value_symmetry (Nat.succ_pos m) D.bounded A hA
        (smoothTensor_native_matrix_symmetric D C hC)) χ η
  have hHom : ∀ F,∀ σ : 𝓓((⊤ : Opens (Space (m+1))),ℝ),
      tsupport σ.toFun⊆(V : Set (Space (m+1)))∪(W : Set (Space (m+1))) →
      ∀ v : Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (D.carrier : Set (Space (m+1))),
        variableCoeffForm (multiplicationCoefficientOperator A) (R F)
          (cutoffH10 D.carrier.isOpen σ v)=0 := by
    exact symmetricTwoCutoffSource_homogeneous D A Q univ
      (fun F σ _ v => matrixDirichletSource_weak (Nat.succ_pos m) D.bounded A hA
        F (cutoffH10 D.carrier.isOpen σ v))
      V W hVD hWD (subset_univ _) χ η hχV hχW hηV hηW hzero
  refine ⟨α,hA,?_⟩
  exact actual_symmetric_homogeneous_collar_kernel_representation
    D C hC R hSym ((V : Set (Space (m+1)))∪(W : Set (Space (m+1))))
      hHom ρ hρ Z hZ hρone ψ hψ

end WeightedCalderon.PhysicalExterior
