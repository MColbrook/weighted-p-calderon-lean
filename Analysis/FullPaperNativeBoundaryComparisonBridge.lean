module
public import production_contract_full.BoundarySymbolComparisonStatements
public import FullPaperCommonClassicalBoundarySymbolSourceBridge
public import FullPaperCommonClassicalSymbolCongruence
public import FullPaperMatrixBoundaryFormSourceBridge
public import FullPaperBoundaryKernelSourceBridge
public import FullPaperBoundaryKernelDifferenceCongruence
/-! A native difference constructed for EVERY comparison matrix and cutoff
gives the full rough kernel and TWO operator-symbol association. The comparison
form is fixed before ALL cutoffs. Numerical coercivity witnesses are identified
by actual weak uniqueness. Final strict-p adapters construct the native data. -/
@[expose] public noncomputable section
namespace PalomarPaper
open Set MeasureTheory WeightedCalderon SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open WeightedCalderon.ConductivityMetric
open scoped ContDiff ENNReal Sobolev Distributions
set_option autoImplicit false
set_option maxHeartbeats 7500000
set_option maxRecDepth 24000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance : NeZero (m+1) := ⟨by omega⟩
local instance : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩

theorem classical_boundary_comparison_of_native_differences
    (D : SmoothBoundedDomain (m+1)) (p : ℝ)
    (gamma : Space (m+1)→ℝ) (a : Space (m+1)→Space (m+1))
    (B : (frontier (D.carrier : Set (Space (m+1)))→ℝ)→
      (frontier (D.carrier : Set (Space (m+1)))→ℝ)→ℝ)
    (O : Set (Space (m+1))) (eta0 : Space (m+1)→ℝ)
    (T : BoundaryData (toSourceDomain D) 2 →L[ℝ]
      StrongDual ℝ (BoundaryData (toSourceDomain D) 2))
    (hSym : ∀ F G,T F G=T G F)
    (hEq : ∀ f g,MemBoundaryH12 D f → MemBoundaryH12 D g →
      B f g=boundaryH12FormOfNative D T f g)
    (hNative : ∀ (A : MatrixField (m+1)) (hA : SmoothPositiveMatrix univ A),
      ∀ U : Set (Space (m+1)),IsOpen U →
        EqOn A (linearizedConductivity p gamma a)
          ((D.carrier : Set (Space (m+1)))∩U) →
      ∀ theta : SmoothTest (⊤ : TopologicalSpace.Opens (Space (m+1))),
        frontier (D.carrier : Set (Space (m+1)))∩tsupport theta.toFun⊆U∩O →
        (∀ x∈frontier (D.carrier : Set (Space (m+1)))∩tsupport theta.toFun,a x≠0) →
        (∀ x∈frontier (D.carrier : Set (Space (m+1)))∩tsupport theta.toFun,eta0 x=1) →
      ∃ (alpha : ℝ) (hUE : AEUniformlyElliptic
          (w1MatrixBase (globalSmoothTensorGraph (toSourceDomain D) A hA 1)) alpha)
        (K : Space (m+1)×Space (m+1)→ℝ) (hK : ContDiff ℝ ∞ K)
        (hKc : HasCompactSupport K),
        physicalBoundaryLocalizeForm (toSourceDomain D) theta
          (T-matrixPhysicalBoundaryForm (toSourceDomain D)
            (w1MatrixBase (globalSmoothTensorGraph (toSourceDomain D) A hA 1)) hUE)=
          physicalSmoothKernelBoundaryForm (toSourceDomain D) K hK hKc) :
    HasClassicalBoundaryComparison D p gamma a B O eta0 := by
  intro A hA U hU hMatch
  obtain ⟨alpha0,hUE0⟩ := globalSmoothTensorGraph_exists_uniformlyElliptic
    (toSourceDomain D) A hA 1
  let Qbar := matrixPhysicalBoundaryForm (toSourceDomain D)
    (w1MatrixBase (globalSmoothTensorGraph (toSourceDomain D) A hA 1)) hUE0
  let Bbar := boundaryH12FormOfNative D Qbar
  have hBarSym : ∀ F G,Qbar F G=Qbar G F :=
    matrixPhysicalBoundaryForm_symmetric (toSourceDomain D) _
      hUE0 (smoothTensor_native_matrix_symmetric (toSourceDomain D) A hA)
  refine ⟨Bbar,matrixPhysicalBoundaryForm_is_matrix_boundary_form D A hA hUE0,?_⟩
  intro theta hSupp hNon hEta
  obtain ⟨alpha,hUE,K,hK,hKc,hDiff⟩ := hNative A hA U hU hMatch theta hSupp hNon hEta
  have hSame := matrixPhysicalBoundaryForm_independent_coercivity (toSourceDomain D)
    (w1MatrixBase (globalSmoothTensorGraph (toSourceDomain D) A hA 1)) hUE hUE0
  rw [hSame] at hDiff
  have hKernel := smooth_boundary_kernel_difference_of_native
    D theta T Qbar hSym hBarSym K hK hKc hDiff
  have hKernelGiven := hasSmoothBoundaryKernelDifference_of_eq_on_H12 D
    B Bbar (boundaryH12FormOfNative D T) Bbar theta.toFun K hEq
    (fun _ _ _ _ => rfl) hKernel
  refine ⟨K,hK,hKc,hKernelGiven,?_⟩
  intro P hP W hW hPW _hWU hOne
  have hCommon := commonClassicalBoundarySymbolAtPoint_of_native_difference
    D A hA theta T hSym K hK hKc hUE0 hDiff P hP W hW hPW hOne
  exact commonClassicalBoundarySymbolAtPoint_congr_on_H12 D
    (boundaryH12FormOfNative D T) Bbar B Bbar
    (fun f g hf hg => (hEq f g hf hg).symm)
    (fun _ _ _ _ => rfl) P W hCommon

end PalomarPaper
end
