module
public import ExteriorInnerTraceKernel
public import PhysicalTraceKernel

/-! The constructed global physical coupling has TRUE H01 regularity on
the whole enlarged domain. Its actual exterior restriction has zero
outer trace; shared Hausdorff trace compatibility transports precisely
that trace to the enlarged domain. The physical trace kernel gives H01
membership, and codomain restriction constructs a bounded operator.
No global H01 representative or trace-zero certificate is an input.
Codex AI; attributed actual shared trace, surface
restriction and pinned H01 kernel theorems are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace SobolevSpace.Trace.C1
open SobolevSpace.Boundary.Geometry.SurfaceMeasure
open WeightedCalderon.WeakProblem
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Sobolev Topology
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} [Fact (0 < m+1)]
variable (Dhat : SmoothBoundedDomain (m+1)) (O : Opens (Space (m+1)))
variable [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (O : Set (Space (m+1)))]
variable (hΓO : frontier (Dhat.carrier : Set (Space (m+1)))⊆frontier (O : Set (Space (m+1))))

include hΓO in
theorem innerSurfaceTrace_partial_zero_self
    (u : partialDirichletH1 O (frontier (Dhat.carrier : Set (Space (m+1))))) :
    innerSurfaceTrace Dhat O hΓO u.val=0 := by
  have hz := (mem_partialDirichletH1_iff O
    (frontier (Dhat.carrier : Set (Space (m+1)))) u.val).mp u.property
  rw [surfaceMeasure_restrict_shared_frontier Dhat O hΓO] at hz
  have hr := Lp.restrictionCLMOfLE_apply_ae
    (surfaceMeasure_le_of_frontier_subset Dhat O hΓO)
    (trace (m := m) (Ω := (O : Set (Space (m+1)))) u.val)
  apply Lp.ext
  exact hr.trans (hz.trans (Lp.coeFn_zero ℝ 2
    (surfaceMeasure (Dhat.carrier : Set (Space (m+1))))).symm)

include hΓO in
theorem globalH1_enlarged_restriction_mem_H10
    (u : partialDirichletH1 O (frontier (Dhat.carrier : Set (Space (m+1)))))
    (P : HkSpaceOn (m+1) 1 (univ : Set (Space (m+1))))
    (hP : restrictCLM O.isOpen.measurableSet (subset_univ (O : Set (Space (m+1)))) P =
      u.val) :
    restrictCLM Dhat.carrier.isOpen.measurableSet
        (subset_univ (Dhat.carrier : Set (Space (m+1)))) P ∈
      (wkp0SubmoduleOn (n := m+1) (k := 1) (p := (2 : ENNReal))
        (Ω := (Dhat.carrier : Set (Space (m+1))))) := by
  apply (physicalTraceTwo_eq_zero_iff Dhat _).mp
  rw [← sharedSurfaceTrace_global Dhat O hΓO P,hP,
    innerSurfaceTrace_partial_zero_self Dhat O hΓO]

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable (G : (partialDirichletH1 O (frontier (Dhat.carrier : Set (Space (m+1))))) × Y →L[ℝ]
  HkSpaceOn (m+1) 1 (univ : Set (Space (m+1))))
variable (hG : ∀ u z,restrictCLM O.isOpen.measurableSet
  (subset_univ (O : Set (Space (m+1)))) (G (u,z))=u.val)

def coupledEnlargedH10Readout :
    (partialDirichletH1 O (frontier (Dhat.carrier : Set (Space (m+1))))) × Y →L[ℝ]
      Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (Dhat.carrier : Set (Space (m+1))) :=
  ((restrictCLM Dhat.carrier.isOpen.measurableSet
    (subset_univ (Dhat.carrier : Set (Space (m+1))))).comp G).codRestrict
      (wkp0SubmoduleOn (n := m+1) (k := 1) (p := (2 : ENNReal))
        (Ω := (Dhat.carrier : Set (Space (m+1)))))
      (fun state => globalH1_enlarged_restriction_mem_H10 Dhat O hΓO state.1
        (G state) (hG state.1 state.2))

theorem coupledEnlargedH10Readout_coe
    (state : partialDirichletH1 O (frontier (Dhat.carrier : Set (Space (m+1)))) × Y) :
    (coupledEnlargedH10Readout Dhat O hΓO G hG state :
      HkSpaceOn (m+1) 1 (Dhat.carrier : Set (Space (m+1)))) =
    restrictCLM Dhat.carrier.isOpen.measurableSet
      (subset_univ (Dhat.carrier : Set (Space (m+1)))) (G state) := rfl

end WeightedCalderon.PhysicalExterior
