module

public import BoundaryTraceOrder
public import BoundaryTestSeparation

/-! A true continuous representative of a literal native H10 graph
vanishes POINTWISE on the physical boundary. Actual trace-kernel
equality, continuous trace compatibility and the Hausdorff surface
measure class discharge the boundary-value conclusion.
Reuse: Codex AI's separately reviewed actual
trace/separation bridges; pinned PDEAtlas Team Apache-2.0
ContinuousRepresentative and PointwiseBoundary at
5667695a5658fd715b2b0066e961f33fe056b258. No boundary-value certificate.
New native H10 wrapper: Codex AI. -/

@[expose] public section
noncomputable section
namespace WeightedCalderon.WeakProblem

open Filter MeasureTheory Set TopologicalSpace
open SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev Topology

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem continuous_H10_representative_zero_on_boundary
    {m : ℕ} (D : SmoothBoundedDomain (m+1))
    (U : H¹₀((D.carrier : Set (Space (m+1)))))
    (v : Space (m+1) → ℝ)
    (hv : ContinuousOn v (closure (D.carrier : Set (Space (m+1)))))
    (hUv : baseRepresentative U.val =ᵐ[SobolevSpace.domainMeasure (m+1)
      (D.carrier : Set (Space (m+1)))] v) :
    EqOn v (fun _ => 0) (frontier (D.carrier : Set (Space (m+1)))) := by
  letI := D.geometricAtlas
  have ht := boundaryNativeTrace_ae_of_continuousOn D U.val v hv hUv
  have hz : boundaryNativeTrace D U.val = 0 := by
    change SobolevSpace.Trace.C1.trace U.val = 0
    exact (SobolevSpace.Trace.C1.trace_eq_zero_iff_mem_H10 U.val).2 U.property
  have hae : v =ᵐ[SobolevSpace.Boundary.Geometry.SurfaceMeasure.surfaceMeasure
      (D.carrier : Set (Space (m+1)))] (fun _ => 0) :=
    ht.symm.trans (Lp.eq_zero_iff_ae_eq_zero.mp hz)
  exact ConductivityMetric.continuous_boundary_eqOn_of_ae_eq
    (hv.mono frontier_subset_closure) continuousOn_const hae

end WeightedCalderon.WeakProblem
end
