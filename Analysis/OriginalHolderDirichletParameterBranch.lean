module
public import OriginalHolderParameterBranchData
public import OriginalHolderDirichletIsomorphism
public import OriginalHolderParameterOpenNeighborhood
public import OriginalHolderNonlinearSolutionReading
public import FullHolderOpaqueC1IFTApplication
public import OriginalHolderParameterWeakBranchUpgrade
public import ActualCommonTraceWeakDirichletUniqueness
/-! Actual original-data Banach parameter IFT, fixed boundary datum and
ALL-W01p weak-solution identification. The positive coefficient room,
attained gradient minimum, nonlinear derivative and its true bounded
inverse are constructed internally. No inverse/solver/regularity
certificate is input. Accepted Schauder inverse by Root and actual
same-alpha boundary regularity by Boundary/Physical are reused. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.HolderBanach
open Set Filter MeasureTheory
open WeightedCalderon.WeakProblem
open scoped Topology ContDiff Gradient
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local notation "E" => Space (m+1)

theorem exists_original_holder_parameter_branch_of_original_background
    (D : SmoothBoundedDomain (m+1)) (hn : 2 ≤ m+1)
    (alpha : NNReal) (halpha0 : 0 < alpha) (halpha1 : alpha < 1)
    (p : ℝ) (hp : 1 < p)
    (gamma fBoundary u : E → ℝ) (g : E → E)
    (hgamma : SmoothPositiveWeight D.carrier gamma)
    (hfBoundary : ContDiff ℝ ∞ fBoundary)
    (B : OriginalHolderNonlinearBackground D (alpha : ℝ) p gamma fBoundary u g) :
    ∃ (Gamma : OriginalHolder1 D (alpha : ℝ) → E → ℝ) (m0 : ℝ)
      (S : OriginalHolder1 D (alpha : ℝ) → OriginalHolderZero D (alpha : ℝ))
      (W : Set (OriginalHolder1 D (alpha : ℝ))),
      OriginalHolderParameterBranch D (alpha : ℝ) p gamma fBoundary u g
        B Gamma m0 S W := by
  have hInv := originalHolderPartialDerivative_isInvertible_of_original_background
    D alpha halpha0 halpha1 p hp gamma fBoundary u g hgamma B
  have hRoomExists := exists_original_holder_open_positive_noncritical_domain
    D (alpha : ℝ) p gamma fBoundary u g hgamma B
  let O := Classical.choose hRoomExists
  let e := Classical.choose (Classical.choose_spec hRoomExists)
  let m0 := Classical.choose (Classical.choose_spec (Classical.choose_spec hRoomExists))
  let delta := Classical.choose (Classical.choose_spec
    (Classical.choose_spec (Classical.choose_spec hRoomExists)))
  have hRoom := Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (Classical.choose_spec hRoomExists)))
  have hOpen : IsOpen O := hRoom.2.2.2.2.2.1
  have hBase : (B.coefficient,0)∈O := hRoom.2.2.2.2.2.2.1
  have hC1 := hRoom.2.2.2.2.2.2.2.1
  have hControls := hRoom.2.2.2.2.2.2.2.2
  let F : (OriginalHolder1 D (alpha : ℝ)×OriginalHolderZero D (alpha : ℝ)) →
      OriginalHolderScalar D (alpha : ℝ) :=
    originalHolderNonlinearMap D (alpha : ℝ) p
      B.scalar B.reciprocal B.power0 B.power1
  have hF0 : ContDiffAt ℝ 1 F (B.coefficient,0) :=
    hC1.contDiffAt (hOpen.mem_nhds hBase)
  have hInv0 : (actualSecondVariableDerivative F (B.coefficient,0)).IsInvertible := hInv
  have hZero : F (B.coefficient,0)=0 := B.residual_zero
  have hIFT := fullHolder_actual_C1_IFT_opaque_function
    (closure (D.carrier : Set E)) (m+1) (originalHolderClosureRetraction D)
    (D.carrier : Set E) D.carrier.isOpen (alpha : ℝ)
    {x | (x : E)∈frontier (D.carrier : Set E)}
    F B.coefficient hF0 hZero hInv0 O hOpen hBase
  let S := Classical.choose hIFT
  let W := Classical.choose (Classical.choose_spec hIFT)
  have hBranch := Classical.choose_spec (Classical.choose_spec hIFT)
  have hUpgrade := originalHolder_actual_parameter_branch_weak_upgrade
    D hn (alpha : ℝ) p hp gamma fBoundary u g hfBoundary B hInv
    e m0 hRoom.1 hRoom.2.1 hRoom.2.2.2.2.1 O hOpen hBase hC1
    (fun z hz => ⟨(hControls z hz).1,(hControls z hz).2.2.1,(hControls z hz).2.2.2⟩)
    S W hBranch
  obtain ⟨Gamma,hGamma⟩ := hUpgrade
  exact ⟨Gamma,m0,S,W,hGamma⟩

end WeightedCalderon.HolderBanach
end
