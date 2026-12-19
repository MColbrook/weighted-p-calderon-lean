module
public import OriginalHolderParameterBranchData
public import OriginalHolderParameterClassCongruence
/-! Actual physical-weight reading of the SAME stored original IFT
branch. This accessor never reselects a boundary datum, seed minimum,
neighborhood or Banach solution map. Only the raw coefficient
representative is changed using its literal closed values. Codex AI. -/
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

theorem actual_original_IFT_branch_solution_for_same_coefficient_class
    (D : SmoothBoundedDomain (m+1)) (a p : ℝ)
    (gamma fBoundary u : E → ℝ) (g : E → E)
    (B : OriginalHolderNonlinearBackground D a p gamma fBoundary u g)
    (Gamma : OriginalHolder1 D a → E → ℝ) (m0 : ℝ)
    (S : OriginalHolder1 D a → OriginalHolderZero D a)
    (W : Set (OriginalHolder1 D a))
    (hBranch : OriginalHolderParameterBranch D a p gamma fBoundary u g B Gamma m0 S W)
    (d : OriginalHolder1 D a) (hd : d∈W) (xi : E → ℝ)
    (hXi : ∀ x : closure (D.carrier : Set E),holderScalarValue _ d.val.1 x=xi x) :
    ∃ F : E → ℝ,
      ContDiff ℝ 2 F ∧ HasCompactSupport F ∧
      EqOn F fBoundary (frontier (D.carrier : Set E)) ∧
      IsWeakSolution D.carrier p xi F (gradient F) ∧
      SameTrace D.carrier p F fBoundary (gradient F) (gradient fBoundary) ∧
      (∀ x∈closure (D.carrier : Set E),m0/2≤‖gradient F x‖) ∧
      ∀ (v : E → ℝ) (h : E → E),
        IsWeakSolution D.carrier p xi v h →
        SameTrace D.carrier p v fBoundary h (gradient fBoundary) →
        v=ᵐ[domainMeasure D.carrier] F ∧ h=ᵐ[domainMeasure D.carrier] gradient F := by
  have hGamma := hBranch.2.2.2.1
  have hSolutions := hBranch.2.2.2.2.2.2.2.2.2
  have hSolution := hSolutions d hd
  let F := Classical.choose hSolution
  have hData := Classical.choose_spec hSolution
  have hWeight : xi=ᵐ[domainMeasure D.carrier] Gamma d := by
    filter_upwards [ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx
    exact (hXi ⟨x,subset_closure hx⟩).symm.trans
      ((hGamma d).2.2 ⟨x,subset_closure hx⟩).symm
  have hActual := actual_isWeakSolution_of_weight_ae_eq
    D.carrier p xi (Gamma d) F (gradient F) hData.2.2.2.2.2.2.1 hWeight
  refine ⟨F,hData.1,hData.2.1,hData.2.2.1,hActual,
    hData.2.2.2.2.2.2.2.1,hData.2.2.2.2.2.1,?_⟩
  intro v h hv htv
  exact hData.2.2.2.2.2.2.2.2 v h
    (actual_isWeakSolution_of_weight_ae_eq D.carrier p (Gamma d) xi v h hv hWeight.symm) htv

end WeightedCalderon.HolderBanach
end
