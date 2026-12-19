module
public import LocalSymmetricPhysicalSourceKernelRectangle
public import MatchedSourceLocalEquation
public import ActualSourceKernelRectangle
/-! Actual source rectangles of the SAME measured Q from its constructed
matched residual. The actual local source equation is recovered from Q-S,
then genuine two-cutoff homogeneity constructs a joint compact smooth kernel
with BOTH whole rough-L2 cross readings of Q. No new operator or desired
Green/kernel/rectangle certificate is supplied.
Codex AI; attributed matched source algebra and
separately reviewed source-kernel rectangle schema/construction reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open Set MeasureTheory TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open WeightedCalderon.ConductivityMetric
open scoped Sobolev ENNReal InnerProductSpace Distributions ContDiff
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}

theorem exists_actual_matched_source_kernel_rectangle_at
    (D : SmoothBoundedDomain (m+1))
    (C : CalderonN.MetricField (m+1)) (hC : CalderonN.SmoothMetric univ C)
    {α : ℝ} (hA : AEUniformlyElliptic
      (w1MatrixBase (globalSmoothTensorGraph D C hC 1)) α)
    (Q : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))) →L[ℝ]
      Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (D.carrier : Set (Space (m+1))))
    (T : Set (Space (m+1))) (hT : IsOpen T) (hTD : T⊆D.carrier)
    (hSym : ∀ F H,
      ⟪baseCoordCLM (matchedPhysicalSourceResidual (Nat.succ_pos m) D.bounded
        (w1MatrixBase (globalSmoothTensorGraph D C hC 1)) hA Q F),H⟫_ℝ=
      ⟪F,baseCoordCLM (matchedPhysicalSourceResidual (Nat.succ_pos m) D.bounded
        (w1MatrixBase (globalSmoothTensorGraph D C hC 1)) hA Q H)⟫_ℝ)
    (hLocal : ∀ F,∀ σ : 𝓓((⊤ : Opens (Space (m+1))),ℝ),
      tsupport σ.toFun⊆T →
      ∀ v : Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (D.carrier : Set (Space (m+1))),
        variableCoeffForm (multiplicationCoefficientOperator
          (w1MatrixBase (globalSmoothTensorGraph D C hC 1)))
          (matchedPhysicalSourceResidual (Nat.succ_pos m) D.bounded
            (w1MatrixBase (globalSmoothTensorGraph D C hC 1)) hA Q F)
          (cutoffH10 D.carrier.isOpen σ v)=0)
    (x y : Space (m+1)) (hx : x∈T) (hy : y∈T) (hne : x≠y) :
    ∃ r : ActualSourceKernelRectangle D Q T,x∈r.V ∧ y∈r.U := by
  let A := w1MatrixBase (globalSmoothTensorGraph D C hC 1)
  have hQSym := actual_source_value_symmetry_of_matched_residual D A hA
    (smoothTensor_native_matrix_symmetric D C hC) Q hSym
  have hQ := actual_source_local_equation_of_matched_residual D A hA Q T hLocal
  obtain ⟨V,U,hxV,hyU,hVc,hUc,hVT,hUT,hsep,K,hK,hKc,hKsym,hLp,hCol,hF,hR⟩ :=
    exists_actual_local_symmetric_source_kernel_rectangle D C hC Q hQSym
      T hT hTD hQ x y hx hy hne
  refine ⟨{
    U := U,V := V,compactU := hUc,compactV := hVc,
    closureU := hUT,closureV := hVT,
    insideU := subset_closure.trans (hUT.trans hTD),
    insideV := subset_closure.trans (hVT.trans hTD),
    separated := hsep.symm,kernel := K,smooth := hK,
    compactKernel := hKc,symmetric := hKsym,
    sourceLp := hLp,reverseLp := ?_,forward := hF,reverse := hR },hxV,hyU⟩
  intro a
  have heq : (fun b => K (a,b))=(fun b => K (b,a)) :=
    funext (fun b => hKsym a b)
  rw [heq]
  exact hCol a

end WeightedCalderon.PhysicalExterior
