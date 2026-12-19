module
public import ExteriorInnerLifting

/-! A genuine zero-inner-trace exterior state has full zero geometric trace.
The argument uses the ACTUAL Hausdorff measures on the two physical
frontiers, their restriction identity, and the true C1 trace kernel.
For every outer-zero-trace H1 state, subtracting the already constructed
physical inner right inverse consequently gives an actual H01(O)
correction. This is a concrete interface-gluing ingredient.
Codex AI; pinned C1 trace/kernel and prior genuine
physical fractional trace/lifting proofs are reused with attribution. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace SobolevSpace.Trace.C1
open SobolevSpace.Boundary.Geometry.SurfaceMeasure
open WeightedCalderon.WeakProblem
open MeasureTheory Filter Set TopologicalSpace
open scoped ENNReal Sobolev Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} [Fact (0 < m+1)]

theorem surfaceMeasure_restrict_shared_frontier
    (D : SmoothBoundedDomain (m+1)) (O : Opens (ℝ^(m+1)))
    (hΓO : frontier (D.carrier : Set (ℝ^(m+1))) ⊆ frontier (O : Set (ℝ^(m+1)))) :
    (surfaceMeasure (O : Set (ℝ^(m+1)))).restrict
      (frontier (D.carrier : Set (ℝ^(m+1)))) =
    surfaceMeasure (D.carrier : Set (ℝ^(m+1))) := by
  unfold surfaceMeasure
  rw [Measure.restrict_restrict isClosed_frontier.measurableSet,
    inter_eq_left.mpr hΓO]

theorem partialDirichlet_inner_zero_mem_H10
    (D : SmoothBoundedDomain (m+1)) (O : Opens (ℝ^(m+1)))
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (O : Set (ℝ^(m+1)))]
    (hΓO : frontier (D.carrier : Set (ℝ^(m+1))) ⊆ frontier (O : Set (ℝ^(m+1))))
    (S : Set (ℝ^(m+1))) (hS : MeasurableSet S)
    (hfaces : frontier (O : Set (ℝ^(m+1))) ⊆
      frontier (D.carrier : Set (ℝ^(m+1))) ∪ S)
    (u : partialDirichletH1 O S) (hu : exteriorInnerTrace D O S u=0) :
    (u : HkSpaceOn (m+1) 1 (O : Set (ℝ^(m+1)))) ∈
      (h10SubmoduleOn (n := m+1) (Ω := (O : Set (ℝ^(m+1))))).toSubmodule := by
  have hz : innerSurfaceTrace D O hΓO
      (u : HkSpaceOn (m+1) 1 (O : Set (ℝ^(m+1))))=0 := by
    rw [← physicalValue_innerFractionalTrace D O hΓO]
    change physicalBoundaryValueTwo D (exteriorInnerTrace D O S u)=0
    rw [hu,map_zero]
  let τ : Lp ℝ 2 (surfaceMeasure (O : Set (ℝ^(m+1)))) :=
    trace (m := m) (Ω := (O : Set (ℝ^(m+1))))
      (u : HkSpaceOn (m+1) 1 (O : Set (ℝ^(m+1))))
  have hr := Lp.restrictionCLMOfLE_apply_ae
    (surfaceMeasure_le_of_frontier_subset D O hΓO) τ
  have hrzero : Lp.restrictionCLMOfLE
      (surfaceMeasure_le_of_frontier_subset D O hΓO) τ=0 := hz
  rw [hrzero] at hr
  have hΓ : (τ : ℝ^(m+1) → ℝ)
      =ᵐ[(surfaceMeasure (O : Set (ℝ^(m+1)))).restrict
        (frontier (D.carrier : Set (ℝ^(m+1))))] fun _ => 0 := by
    rw [surfaceMeasure_restrict_shared_frontier D O hΓO]
    exact hr.symm.trans (Lp.coeFn_zero ℝ 2 _)
  have hΓ' := (ae_restrict_iff' isClosed_frontier.measurableSet).mp hΓ
  have hS' := (ae_restrict_iff' hS).mp
    ((mem_partialDirichletH1_iff O S _).mp u.property)
  have hf : ∀ᵐ x ∂surfaceMeasure (O : Set (ℝ^(m+1))),
      x∈frontier (O : Set (ℝ^(m+1))) := by
    unfold surfaceMeasure
    exact ae_restrict_mem isClosed_frontier.measurableSet
  apply (trace_eq_zero_iff_mem_H10 _).mp
  apply Lp.ext
  apply Filter.EventuallyEq.trans _ (Lp.coeFn_zero ℝ 2 _).symm
  filter_upwards [hΓ',hS',hf] with x hxΓ hxS hxf
  rcases hfaces hxf with hx | hx
  · exact hxΓ hx
  · exact hxS hx

def exteriorInnerLiftDefect
    (D : SmoothBoundedDomain (m+1)) (O : Opens (ℝ^(m+1)))
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (O : Set (ℝ^(m+1)))]
    (S : Set (ℝ^(m+1))) (hS : MeasurableSet S)
    (χ : ℝ^(m+1) → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχzero : EqOn χ (fun _ => 0) S) :
    partialDirichletH1 O S →L[ℝ] partialDirichletH1 O S :=
  ContinuousLinearMap.id ℝ _ -
    (exteriorInnerLift D O S hS χ hχ hχc hχzero).comp (exteriorInnerTrace D O S)

theorem exteriorInnerLiftDefect_inner_trace_zero
    (D : SmoothBoundedDomain (m+1)) (O : Opens (ℝ^(m+1)))
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (O : Set (ℝ^(m+1)))]
    (hΓO : frontier (D.carrier : Set (ℝ^(m+1))) ⊆ frontier (O : Set (ℝ^(m+1))))
    (S : Set (ℝ^(m+1))) (hS : MeasurableSet S)
    (χ : ℝ^(m+1) → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχzero : EqOn χ (fun _ => 0) S)
    (hχone : EqOn χ (fun _ => 1) (frontier (D.carrier : Set (ℝ^(m+1)))))
    (u : partialDirichletH1 O S) :
    exteriorInnerTrace D O S (exteriorInnerLiftDefect D O S hS χ hχ hχc hχzero u)=0 := by
  change exteriorInnerTrace D O S
    (u-exteriorInnerLift D O S hS χ hχ hχc hχzero (exteriorInnerTrace D O S u))=0
  rw [map_sub,exteriorInnerTrace_innerLift D O hΓO S hS χ hχ hχc hχzero hχone,
    sub_self]

theorem exteriorInnerLiftDefect_mem_H10
    (D : SmoothBoundedDomain (m+1)) (O : Opens (ℝ^(m+1)))
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (O : Set (ℝ^(m+1)))]
    (hΓO : frontier (D.carrier : Set (ℝ^(m+1))) ⊆ frontier (O : Set (ℝ^(m+1))))
    (S : Set (ℝ^(m+1))) (hS : MeasurableSet S)
    (hfaces : frontier (O : Set (ℝ^(m+1))) ⊆
      frontier (D.carrier : Set (ℝ^(m+1))) ∪ S)
    (χ : ℝ^(m+1) → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχzero : EqOn χ (fun _ => 0) S)
    (hχone : EqOn χ (fun _ => 1) (frontier (D.carrier : Set (ℝ^(m+1)))))
    (u : partialDirichletH1 O S) :
    (exteriorInnerLiftDefect D O S hS χ hχ hχc hχzero u :
      HkSpaceOn (m+1) 1 (O : Set (ℝ^(m+1)))) ∈
      (h10SubmoduleOn (n := m+1) (Ω := (O : Set (ℝ^(m+1))))).toSubmodule := by
  exact partialDirichlet_inner_zero_mem_H10 D O hΓO S hS hfaces _
    (exteriorInnerLiftDefect_inner_trace_zero D O hΓO S hS χ hχ hχc hχzero hχone u)

end WeightedCalderon.PhysicalExterior
