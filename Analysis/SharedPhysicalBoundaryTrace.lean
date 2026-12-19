module
public import PartialDirichletTraceMultiplier
public import FractionalTraceOperator
public import PDE.Spaces.Sobolev.Extension.C1.Assembly.Operator

/-! Genuine compatibility of geometric traces from the two physical sides.
A global H1 field has the same surface trace on the common frontier.
This follows from the actual whole-space smooth density, not a supplied
trace-matching property. It identifies the bounded fractional inner trace
constructed by genuine exterior extension with the exterior's own trace.
Codex AI; pinned PDEAtlas C1 extension, density,
trace and the project's physical fractional trace are attributed and reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace SobolevSpace.Trace.C1
open SobolevSpace.Boundary.Geometry.SurfaceMeasure
open WeightedCalderon.WeakProblem
open MeasureTheory Filter Set TopologicalSpace
open scoped ENNReal Sobolev Topology
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} [Fact (0 < m+1)]

theorem surfaceMeasure_le_of_frontier_subset
    (D : SmoothBoundedDomain (m+1)) (O : Opens (ℝ^(m+1)))
    (hΓO : frontier (D.carrier : Set (ℝ^(m+1))) ⊆ frontier (O : Set (ℝ^(m+1)))) :
    surfaceMeasure (D.carrier : Set (ℝ^(m+1))) ≤ surfaceMeasure (O : Set (ℝ^(m+1))) := by
  unfold surfaceMeasure
  exact Measure.restrict_mono hΓO le_rfl

def innerSurfaceTrace
    (D : SmoothBoundedDomain (m+1)) (O : Opens (ℝ^(m+1)))
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (O : Set (ℝ^(m+1)))]
    (hΓO : frontier (D.carrier : Set (ℝ^(m+1))) ⊆ frontier (O : Set (ℝ^(m+1)))) :
    HkSpaceOn (m+1) 1 (O : Set (ℝ^(m+1))) →L[ℝ]
      Lp ℝ 2 (surfaceMeasure (D.carrier : Set (ℝ^(m+1)))) :=
  (Lp.restrictionCLMOfLE (surfaceMeasure_le_of_frontier_subset D O hΓO)).comp
    (trace (m := m) (Ω := (O : Set (ℝ^(m+1)))))

theorem sharedSurfaceTrace_global
    (D : SmoothBoundedDomain (m+1)) (O : Opens (ℝ^(m+1)))
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (O : Set (ℝ^(m+1)))]
    (hΓO : frontier (D.carrier : Set (ℝ^(m+1))) ⊆ frontier (O : Set (ℝ^(m+1))))
    (u : HkSpaceOn (m+1) 1 (univ : Set (ℝ^(m+1)))) :
    innerSurfaceTrace D O hΓO
      (restrictCLM O.isOpen.measurableSet (subset_univ (O : Set (ℝ^(m+1)))) u) =
    physicalTraceTwo D
      (restrictCLM D.carrier.isOpen.measurableSet
        (subset_univ (D.carrier : Set (ℝ^(m+1)))) u) := by
  letI := D.geometricAtlas
  let L : HkSpaceOn (m+1) 1 (univ : Set (ℝ^(m+1))) →L[ℝ]
      Lp ℝ 2 (surfaceMeasure (D.carrier : Set (ℝ^(m+1)))) :=
    (innerSurfaceTrace D O hΓO).comp
      (restrictCLM O.isOpen.measurableSet (subset_univ (O : Set (ℝ^(m+1)))))
  let R : HkSpaceOn (m+1) 1 (univ : Set (ℝ^(m+1))) →L[ℝ]
      Lp ℝ 2 (surfaceMeasure (D.carrier : Set (ℝ^(m+1)))) :=
    (physicalTraceTwo D).comp
      (restrictCLM D.carrier.isOpen.measurableSet (subset_univ (D.carrier : Set (ℝ^(m+1)))))
  let Z : Set (HkSpaceOn (m+1) 1 (univ : Set (ℝ^(m+1)))) := {w | L w = R w}
  have hZ : IsClosed Z := isClosed_eq L.continuous R.continuous
  have hTest (φ : TestFunctionOn (m+1) (univ : Set (ℝ^(m+1)))) :
      testFunctionToWkp (k := 1) (p := (2 : ENNReal)) φ ∈ Z := by
    change innerSurfaceTrace D O hΓO
      (globalTestFunctionToDomainW1pLinear (m := m) (Ω := (O : Set (ℝ^(m+1)))) (2 : ENNReal) φ) =
      physicalTraceTwo D (globalTestFunctionToDomainW1pLinear
        (m := m) (Ω := (D.carrier : Set (ℝ^(m+1)))) (2 : ENNReal) φ)
    unfold innerSurfaceTrace
    simp only [ContinuousLinearMap.comp_apply]
    rw [trace_classical,physicalTraceTwo_classical]
    apply Lp.ext
    have hr := Lp.restrictionCLMOfLE_apply_ae
      (surfaceMeasure_le_of_frontier_subset D O hΓO)
      (globalTestFunctionBoundaryLpLinear (m := m) (Ω := (O : Set (ℝ^(m+1)))) (2 : ENNReal) φ)
    have ho := ae_mono (surfaceMeasure_le_of_frontier_subset D O hΓO)
      (globalTestFunctionBoundaryLpLinear_apply_ae
        (m := m) (Ω := (O : Set (ℝ^(m+1)))) (2 : ENNReal) φ)
    have hd := globalTestFunctionBoundaryLpLinear_apply_ae
      (m := m) (Ω := (D.carrier : Set (ℝ^(m+1)))) (2 : ENNReal) φ
    filter_upwards [hr,ho,hd] with x hrx hox hdx
    rw [hrx,hox,hdx]
  exact Wkp0SpaceOn.closed_property_of_testFunctions hZ hTest
    ⟨u,wkpSpace_mem_Wkp0_univ (by norm_num) u⟩

theorem restrict_C1Extension_eq
    (O : Opens (ℝ^(m+1)))
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (O : Set (ℝ^(m+1)))]
    (u : HkSpaceOn (m+1) 1 (O : Set (ℝ^(m+1)))) :
    restrictCLM O.isOpen.measurableSet (subset_univ (O : Set (ℝ^(m+1))))
      (SobolevSpace.Extension.C1.extensionCLM (Ω := (O : Set (ℝ^(m+1)))) u) = u := by
  apply wkpBaseCoordinateCLM_injective O.isOpen
  apply Lp.ext
  have hr := restrictCLM_apply_ae O.isOpen.measurableSet
    (subset_univ (O : Set (ℝ^(m+1))))
    (SobolevSpace.Extension.C1.extensionCLM (Ω := (O : Set (ℝ^(m+1)))) u) (baseIndex (m+1) 1)
  have he := SobolevSpace.Extension.C1.extensionCLM_agree_ae (Ω := (O : Set (ℝ^(m+1)))) u
  simpa only [wkpBaseCoordinateCLM_apply,baseRepresentative] using hr.trans he

def innerFractionalTrace
    (D : SmoothBoundedDomain (m+1)) (O : Opens (ℝ^(m+1)))
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (O : Set (ℝ^(m+1)))] :
    HkSpaceOn (m+1) 1 (O : Set (ℝ^(m+1))) →L[ℝ] BoundaryData D 2 :=
  (physicalFractionalTraceTwo D).comp
    ((restrictCLM D.carrier.isOpen.measurableSet
      (subset_univ (D.carrier : Set (ℝ^(m+1))))).comp
      (SobolevSpace.Extension.C1.extensionCLM (Ω := (O : Set (ℝ^(m+1))))))

theorem physicalValue_innerFractionalTrace
    (D : SmoothBoundedDomain (m+1)) (O : Opens (ℝ^(m+1)))
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (O : Set (ℝ^(m+1)))]
    (hΓO : frontier (D.carrier : Set (ℝ^(m+1))) ⊆ frontier (O : Set (ℝ^(m+1))))
    (u : HkSpaceOn (m+1) 1 (O : Set (ℝ^(m+1)))) :
    physicalBoundaryValueTwo D (innerFractionalTrace D O u) = innerSurfaceTrace D O hΓO u := by
  unfold innerFractionalTrace
  simp only [ContinuousLinearMap.comp_apply,physicalBoundaryValueTwo_fractionalTraceTwo]
  rw [← sharedSurfaceTrace_global D O hΓO,restrict_C1Extension_eq]

theorem innerSurfaceTrace_cutoff_one
    (D : SmoothBoundedDomain (m+1)) (O : Opens (ℝ^(m+1)))
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (O : Set (ℝ^(m+1)))]
    (hΓO : frontier (D.carrier : Set (ℝ^(m+1))) ⊆ frontier (O : Set (ℝ^(m+1))))
    (χ : ℝ^(m+1) → ℝ) (hχ : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) χ)
    (hχc : HasCompactSupport χ)
    (hχone : EqOn χ (fun _ => 1) (frontier (D.carrier : Set (ℝ^(m+1)))))
    (u : HkSpaceOn (m+1) 1 (O : Set (ℝ^(m+1)))) :
    innerSurfaceTrace D O hΓO (compactScalarSobolevMultiplier O (2 : ENNReal) χ hχ hχc u) =
      innerSurfaceTrace D O hΓO u := by
  unfold innerSurfaceTrace
  simp only [ContinuousLinearMap.comp_apply]
  rw [trace_scalarMultiplier]
  apply Lp.ext
  have hm := Lp.restrictionCLMOfLE_apply_ae
    (surfaceMeasure_le_of_frontier_subset D O hΓO)
    (compactMeasureMultiplier (surfaceMeasure (O : Set (ℝ^(m+1)))) χ hχ.continuous hχc
      (trace (m := m) (Ω := (O : Set (ℝ^(m+1)))) u))
  have hp := ae_mono (surfaceMeasure_le_of_frontier_subset D O hΓO)
    (compactMeasureMultiplier_apply_ae (surfaceMeasure (O : Set (ℝ^(m+1)))) χ hχ.continuous hχc
      (trace (m := m) (Ω := (O : Set (ℝ^(m+1)))) u))
  have hr := Lp.restrictionCLMOfLE_apply_ae
    (surfaceMeasure_le_of_frontier_subset D O hΓO)
    (trace (m := m) (Ω := (O : Set (ℝ^(m+1)))) u)
  have hfront : ∀ᵐ x ∂surfaceMeasure (D.carrier : Set (ℝ^(m+1))),
      x ∈ frontier (D.carrier : Set (ℝ^(m+1))) := by
    unfold surfaceMeasure
    exact ae_restrict_mem isClosed_frontier.measurableSet
  filter_upwards [hm,hp,hr,hfront] with x hmx hpx hrx hx
  rw [hmx,hpx,hrx,hχone hx,one_mul]

theorem innerFractionalTrace_cutoff_one
    (D : SmoothBoundedDomain (m+1)) (O : Opens (ℝ^(m+1)))
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (O : Set (ℝ^(m+1)))]
    (hΓO : frontier (D.carrier : Set (ℝ^(m+1))) ⊆ frontier (O : Set (ℝ^(m+1))))
    (χ : ℝ^(m+1) → ℝ) (hχ : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) χ)
    (hχc : HasCompactSupport χ)
    (hχone : EqOn χ (fun _ => 1) (frontier (D.carrier : Set (ℝ^(m+1)))))
    (u : HkSpaceOn (m+1) 1 (O : Set (ℝ^(m+1)))) :
    innerFractionalTrace D O (compactScalarSobolevMultiplier O (2 : ENNReal) χ hχ hχc u) =
      innerFractionalTrace D O u := by
  apply physicalBoundaryValueTwo_injective D
  rw [physicalValue_innerFractionalTrace D O hΓO,physicalValue_innerFractionalTrace D O hΓO,
    innerSurfaceTrace_cutoff_one D O hΓO χ hχ hχc hχone]

end WeightedCalderon.PhysicalExterior
