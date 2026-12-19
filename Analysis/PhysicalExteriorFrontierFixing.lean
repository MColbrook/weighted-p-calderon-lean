module
public import GeometricBoundary
public import PairedSmoothCharts
/-! Genuine nearby frontier fixing and actual identity differential
from a smooth map's agreement on the physical open exterior. The true
exterior frontier is used; dense-open or boundary-jet agreement is not
assumed. Codex AI reuses the attributed actual
closure-contact and smooth-germ equality proofs. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open Set Filter TopologicalSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open scoped ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local notation "E" => Space (m+1)

theorem physical_frontier_fixing_of_exterior_agreement
    (D0 D : SmoothBoundedDomain (m+1)) (O : Opens E)
    (hFront : frontier (O : Set E)=frontier (D0.carrier : Set E)∪
      frontier (D.carrier : Set E))
    {U : Set E} (hU : IsOpen U) (F : E→E)
    (hF : ContDiffOn ℝ ∞ F U)
    (hFix : EqOn F id ((O : Set E)∩U)) :
    EqOn F id (U∩frontier (D0.carrier : Set E)) := by
  intro x hx
  have hxFront : x∈frontier (O : Set E):=by
    rw [hFront]
    exact Or.inl hx.2
  have hxCl : x∈closure ((O : Set E)∩U):=
    sourceContact_mem_closure_inter (frontier_subset_closure hxFront) (hU.mem_nhds hx.1)
  exact eq_at_closure_of_continuousAt_eqOn hxCl
    (hF.continuousOn.continuousAt (hU.mem_nhds hx.1)) continuousAt_id hFix

theorem physical_frontier_derivative_identity_of_exterior_agreement
    (D0 D : SmoothBoundedDomain (m+1)) (O : Opens E)
    (hFront : frontier (O : Set E)=frontier (D0.carrier : Set E)∪
      frontier (D.carrier : Set E))
    {U : Set E} (hU : IsOpen U) (F : E→E)
    (hF : ContDiffOn ℝ ∞ F U)
    (hFix : EqOn F id ((O : Set E)∩U)) :
    ∀ x∈U∩frontier (D0.carrier : Set E),
      fderiv ℝ F x=ContinuousLinearMap.id ℝ E := by
  intro x hx
  have hxFront : x∈frontier (O : Set E):=by
    rw [hFront]
    exact Or.inl hx.2
  have hxCl : x∈closure ((O : Set E)∩U):=
    sourceContact_mem_closure_inter (frontier_subset_closure hxFront) (hU.mem_nhds hx.1)
  have hd:=fderiv_eq_at_closure_of_smooth_eqOn hU (O.isOpen.inter hU)
    hF contDiff_id.contDiffOn hx.1 hxCl hFix
  simpa only [fderiv_id] using hd

end WeightedCalderon.PhysicalExterior
