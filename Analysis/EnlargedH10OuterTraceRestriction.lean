module
public import CoupledEnlargedZeroTrace
public import ExteriorH1Gluing

/-! Actual enlarged H01 tests restrict to the whole exterior H1 class with
outer trace zero, while the original inner face remains free. The true
shared Hausdorff trace and genuine global zero extension supply the
restriction, without smooth support or a partial-trace certificate.
Codex AI; actual trace density/kernel, shared
surface measure and complete Sobolev graph restriction proofs reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace SobolevSpace.Trace.C1
open SobolevSpace.GraphSpace.ZeroTrace
open SobolevSpace.Boundary.Geometry.SurfaceMeasure
open WeightedCalderon.WeakProblem
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Sobolev
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} [Fact (0 < m+1)]

theorem innerSurfaceTrace_zero_iff_outer_partial
    (Dhat : SmoothBoundedDomain (m+1)) (O : Opens (Space (m+1)))
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (O : Set (Space (m+1)))]
    (hΓO : frontier (Dhat.carrier : Set (Space (m+1)))⊆frontier (O : Set (Space (m+1))))
    (u : HkSpaceOn (m+1) 1 (O : Set (Space (m+1)))) :
    innerSurfaceTrace Dhat O hΓO u=0 ↔
      u∈partialDirichletH1 O (frontier (Dhat.carrier : Set (Space (m+1)))) := by
  constructor
  · intro hz
    apply (mem_partialDirichletH1_iff O _ u).mpr
    rw [surfaceMeasure_restrict_shared_frontier Dhat O hΓO]
    have hr := Lp.restrictionCLMOfLE_apply_ae
      (surfaceMeasure_le_of_frontier_subset Dhat O hΓO)
      (trace (m := m) (Ω := (O : Set (Space (m+1)))) u)
    have hzero : (innerSurfaceTrace Dhat O hΓO u : Space (m+1) → ℝ)
        =ᵐ[surfaceMeasure (Dhat.carrier : Set (Space (m+1)))] (fun _ => 0) := by
      rw [hz]
      exact Lp.coeFn_zero ℝ 2 (surfaceMeasure (Dhat.carrier : Set (Space (m+1))))
    exact hr.symm.trans hzero
  · intro hu
    exact innerSurfaceTrace_partial_zero_self Dhat O hΓO ⟨u,hu⟩

theorem enlargedH10_exterior_restriction_mem_partial
    (Dhat : SmoothBoundedDomain (m+1)) (O : Opens (Space (m+1)))
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (O : Set (Space (m+1)))]
    (hΓO : frontier (Dhat.carrier : Set (Space (m+1)))⊆frontier (O : Set (Space (m+1))))
    (hODhat : (O : Set (Space (m+1)))⊆Dhat.carrier)
    (U : Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (Dhat.carrier : Set (Space (m+1)))) :
    restrictCLM O.isOpen.measurableSet hODhat U.val ∈
      partialDirichletH1 O (frontier (Dhat.carrier : Set (Space (m+1)))) := by
  let P := zeroExtendWkp0 Dhat.carrier.isOpen.measurableSet U
  have hD : restrictCLM Dhat.carrier.isOpen.measurableSet
      (subset_univ (Dhat.carrier : Set (Space (m+1)))) P=U.val :=
    restrict_zeroExtend_H10 Dhat.carrier U
  have hs := sharedSurfaceTrace_global Dhat O hΓO P
  rw [hD] at hs
  have hz : physicalTraceTwo Dhat U.val=0 :=
    (physicalTraceTwo_eq_zero_iff Dhat U.val).mpr U.property
  have hpartial := (innerSurfaceTrace_zero_iff_outer_partial Dhat O hΓO _).mp (hs.trans hz)
  have hc := congrArg
    (fun T : HkSpaceOn (m+1) 1 (univ : Set (Space (m+1))) →L[ℝ]
      HkSpaceOn (m+1) 1 (O : Set (Space (m+1))) => T P)
    (restrictCLM_comp (n := m+1) (k := 1) (p := (2 : ENNReal))
      O.isOpen.measurableSet Dhat.carrier.isOpen.measurableSet hODhat
        (subset_univ (Dhat.carrier : Set (Space (m+1)))))
  rw [ContinuousLinearMap.comp_apply,hD] at hc
  rw [←hc] at hpartial
  exact hpartial

end WeightedCalderon.PhysicalExterior
