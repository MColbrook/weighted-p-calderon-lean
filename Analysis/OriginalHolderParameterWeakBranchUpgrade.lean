module
public import OriginalHolderParameterBranchData
public import OriginalHolderNonlinearSolutionReading
public import ActualCommonTraceWeakDirichletUniqueness
/-! Weak-solution upgrade of an ACTUAL open-graph parameter branch.
This is an auxiliary implication: its branch/control premises are all
constructed from original data in the final source theorem. It
constructs ONE actual coefficient representative before all unknowns,
then the SAME fixed-boundary original ALL-W01p solution, the literal
uniform half-minimum floor, and uniqueness for EVERY original weak
state with that datum. No infinite smoothness of perturbed weights
is assumed. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.HolderBanach
open Set MeasureTheory
open WeightedCalderon.WeakProblem
open scoped ContDiff Gradient
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local notation "E" => Space (m+1)

theorem originalHolder_actual_parameter_branch_weak_upgrade
    (D : SmoothBoundedDomain (m+1)) (hn : 2 ≤ m+1)
    (a p : ℝ) (hp : 1 < p)
    (gamma fBoundary u : E → ℝ) (g : E → E)
    (hfBoundary : ContDiff ℝ ∞ fBoundary)
    (B : OriginalHolderNonlinearBackground D a p gamma fBoundary u g)
    (hInv : (originalHolderPartialDerivative D a p gamma fBoundary u g B).IsInvertible)
    (e m0 : ℝ) (he : 0 < e) (hm0 : 0 < m0)
    (hMinimum : ∃ x0 : E,x0∈closure (D.carrier : Set E) ∧ ‖gradient B.psi x0‖=m0 ∧
      ∀ x∈closure (D.carrier : Set E),m0≤‖gradient B.psi x‖)
    (O : Set (OriginalHolder1 D a×OriginalHolderZero D a))
    (hOpen : IsOpen O) (hBase : (B.coefficient,0)∈O)
    (hC1 : ContDiffOn ℝ 1
      (originalHolderNonlinearMap D a p B.scalar B.reciprocal B.power0 B.power1) O)
    (hControls : ∀ z∈O,
      (∀ x : closure (D.carrier : Set E),e≤holderScalarValue _ z.1.val.1 x) ∧
      ‖holderNormalizedSquaredLength (closure (D.carrier : Set E)) (m+1) a
        B.scalar.val.2.1 B.reciprocal
        (holderFull2Shift (closure (D.carrier : Set E)) (m+1)
          (originalHolderClosureRetraction D) (D.carrier : Set E) D.carrier.isOpen a
          {x | (x : E)∈frontier (D.carrier : Set E)} B.scalar z.2).val.2.1‖ < 1 ∧
      ∀ x : closure (D.carrier : Set E),
        m0/2≤‖originalHolderClosedGradient D a
          (holderFull2Shift (closure (D.carrier : Set E)) (m+1)
            (originalHolderClosureRetraction D) (D.carrier : Set E) D.carrier.isOpen a
            {x | (x : E)∈frontier (D.carrier : Set E)} B.scalar z.2) x‖)
    (S : OriginalHolder1 D a → OriginalHolderZero D a)
    (W : Set (OriginalHolder1 D a))
    (hBranch : IsOpen W ∧ B.coefficient∈W ∧ S B.coefficient=0 ∧ ContDiffOn ℝ 1 S W ∧
      ∀ c∈W,(c,S c)∈O ∧
        originalHolderNonlinearMap D a p B.scalar B.reciprocal B.power0 B.power1 (c,S c)=0) :
    ∃ Gamma : OriginalHolder1 D a → E → ℝ,
      OriginalHolderParameterBranch D a p gamma fBoundary u g B Gamma m0 S W := by
  let Gamma (c : OriginalHolder1 D a) : E → ℝ :=
    Classical.choose (originalHolder_nonlinear_zero_actual_weak_reading
      D a p hp gamma fBoundary u g hfBoundary B c)
  have hGammaData (c : OriginalHolder1 D a) :=
    Classical.choose_spec (originalHolder_nonlinear_zero_actual_weak_reading
      D a p hp gamma fBoundary u g hfBoundary B c)
  have hGraph := hBranch.2.2.2.2
  have hDatum : MemW1p D.carrier p fBoundary (gradient fBoundary) :=
    actual_global_C1_memW1p D p fBoundary (hfBoundary.of_le (by simp))
  refine ⟨Gamma,hInv,hm0,hMinimum,?_,
    hBranch.1,hBranch.2.1,hBranch.2.2.1,hBranch.2.2.2.1,?_,?_⟩
  · intro c
    exact ⟨(hGammaData c).1,(hGammaData c).2.1,(hGammaData c).2.2.1⟩
  · refine ⟨O,e,he,hOpen,hBase,hC1,?_⟩
    intro c hc
    refine ⟨(hGraph c hc).1,(hGraph c hc).2,?_⟩
    intro x
    exact ((hControls (c,S c) (hGraph c hc).1).1 x).trans_eq
      ((hGammaData c).2.2.1 x).symm
  · intro c hc
    have hControl := hControls (c,S c) (hGraph c hc).1
    have hSolution := (hGammaData c).2.2.2 (S c) hControl.2.1 (hGraph c hc).2
    let F := Classical.choose hSolution
    have hData := Classical.choose_spec hSolution
    have hGradient (i : Fin (m+1)) (x : closure (D.carrier : Set E)) :=
      hData.2.2.2.2.1 i x
    have hWeak := hData.2.2.2.2.2.2.1
    have hTrace := hData.2.2.2.2.2.2.2
    have hVector (x : closure (D.carrier : Set E)) :
        gradient F x=originalHolderClosedGradient D a
          (holderFull2Shift (closure (D.carrier : Set E)) (m+1)
            (originalHolderClosureRetraction D) (D.carrier : Set E) D.carrier.isOpen a
            {x | (x : E)∈frontier (D.carrier : Set E)} B.scalar (S c)) x := by
      ext i
      exact hGradient i x
    have hPositiveAE : ∀ᵐ x∂domainMeasure D.carrier,0 < Gamma c x := by
      filter_upwards [ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx
      exact lt_of_lt_of_le he
        (((hControl.1 ⟨x,subset_closure hx⟩).trans_eq
          ((hGammaData c).2.2.1 ⟨x,subset_closure hx⟩).symm))
    refine ⟨F,hData.1,hData.2.1,hData.2.2.1,hData.2.2.2.1,
      hGradient,?_,hWeak,hTrace,?_⟩
    · intro x hx
      exact (hControl.2.2 ⟨x,hx⟩).trans_eq (congrArg norm (hVector ⟨x,hx⟩)).symm
    · intro v h hv htv
      exact actual_weak_Dirichlet_unique_of_common_trace
        D hn hv hWeak hDatum htv hTrace hPositiveAE

end WeightedCalderon.HolderBanach
end
