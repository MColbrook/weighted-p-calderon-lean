module
public import PhysicalExteriorFrontierFixing
public import PhysicalBoundaryIdentityDerivativeSide
/-! Genuine local physical boundary fixing, identity differential and
interior-side preservation, all derived from actual smooth agreement
on the true open exterior. Codex AI; true
source-frontier and physical flattening/mean-value proofs reused.
No boundary-fixing, first-jet or side certificate is supplied. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open Set Filter Metric
open WeightedCalderon.WeakProblem
open scoped ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local notation "E" => Space (m+1)

theorem exists_boundary_fixed_interior_preserving_neighborhood_of_exterior_agreement
    (D0 D : SmoothBoundedDomain (m+1)) (O : TopologicalSpace.Opens E)
    (hFront : frontier (O : Set E)=frontier (D0.carrier : Set E)∪
      frontier (D.carrier : Set E))
    {S U : Set E} (hS : IsOpen S) (hU : IsOpen U)
    (F : E→E) (hF : ContDiffOn ℝ ∞ F U)
    (hFix : EqOn F id (((O : Set E)∩S)∩U))
    (P : E) (hPS : P∈S) (hPU : P∈U)
    (hP : P∈frontier (D0.carrier : Set E)) :
    ∃ V : Set E,IsOpen V ∧ P∈V ∧ V⊆U∩S ∧
      EqOn F id (V∩frontier (D0.carrier : Set E)) ∧
      (∀ x∈V∩frontier (D0.carrier : Set E),
        fderiv ℝ F x=ContinuousLinearMap.id ℝ E) ∧
      MapsTo F (V∩(D0.carrier : Set E)) (D0.carrier : Set E) := by
  let N : Set E:=U∩S
  have hN : IsOpen N:=hU.inter hS
  have hPN : P∈N:=⟨hPU,hPS⟩
  have hFN : ContDiffOn ℝ ∞ F N:=hF.mono inter_subset_left
  have hFixN : EqOn F id ((O : Set E)∩N):=by
    intro x hx
    exact hFix ⟨⟨hx.1,hx.2.2⟩,hx.2.1⟩
  have hBoundary:=physical_frontier_fixing_of_exterior_agreement D0 D O hFront hN F hFN hFixN
  have hDerivative:=physical_frontier_derivative_identity_of_exterior_agreement
    D0 D O hFront hN F hFN hFixN
  obtain ⟨V,hV,hPV,hVN,hSide⟩:=
    exists_physical_boundary_side_neighborhood_of_identity_derivative
      D0 hN F hFN hBoundary P hPN hP (hDerivative P ⟨hPN,hP⟩)
  exact ⟨V,hV,hPV,hVN,(fun _ hx => hBoundary ⟨hVN hx.1,hx.2⟩),
    (fun x hx => hDerivative x ⟨hVN hx.1,hx.2⟩),hSide⟩

end WeightedCalderon.PhysicalExterior
