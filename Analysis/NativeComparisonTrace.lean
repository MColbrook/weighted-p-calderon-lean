module

public import NativeNonlinearComparison
public import BoundaryTraceOrder

/-!
# Actual affine Dirichlet traces construct the nonlinear comparison test

The genuine geometric trace lattice theorem constructs the closure-defined
H10 positive part from ordered traces.  For a true affine Dirichlet state,
only the actual continuous prescribed datum and smooth comparison value
are used on the boundary; no continuous unknown representative or gradient
trace is supplied.  The true trace kernel identifies the affine traces.
Author: Codex AI.  Reuse: PDEAtlas Team Apache-2.0
proved geometric trace lattice/kernel and the actual defining-function
atlas and continuous representative trace adapters in this project.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.Trace.C1 SobolevSpace.Approximation.UpToBoundary SobolevSpace.Boundary
open SobolevSpace.Boundary.Geometry.SurfaceMeasure WeightedCalderon.WeakProblem
open scoped ENNReal NNReal InnerProductSpace Sobolev Distributions

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {m : ℕ}

theorem nativeComparisonPositiveState_mem_H10_of_ordered_trace
    (D : SmoothBoundedDomain (m+1))
    (U V : WkpSpaceOn (m+1) 1 2 (D.carrier : Set (Space (m+1))))
    (htrace : ∀ᵐ x ∂surfaceMeasure (D.carrier : Set (Space (m+1))),
      boundaryNativeTrace D U x ≤ boundaryNativeTrace D V x) :
    letI : Fact (0 < m+1) := ⟨by omega⟩
    letI := D.geometricAtlas
    nativeComparisonPositiveState U V ∈
      wkp0SubmoduleOn (n := m+1) (k := 1) (p := 2) (Ω := (D.carrier : Set (Space (m+1)))) := by
  letI : Fact (0 < m+1) := ⟨by omega⟩
  letI := D.geometricAtlas
  obtain ⟨P⟩ := exists_inwardPartition D.carrier.isOpen D.bounded
    (hasC1Boundary_of_local_graph D.hasC1GraphBoundary)
  exact (posPart_sub_mem_H10_iff_trace_le P U V).mpr htrace

theorem nativeComparisonPositiveState_mem_H10_of_smooth_affine_trace
    (D : SmoothBoundedDomain (m+1))
    (U G V : WkpSpaceOn (m+1) 1 2 (D.carrier : Set (Space (m+1))))
    (f v : Space (m+1) → ℝ)
    (hf : ContinuousOn f (closure (D.carrier : Set (Space (m+1)))))
    (hv : ContinuousOn v (closure (D.carrier : Set (Space (m+1)))))
    (hG : (wkpBaseCoordinateCLM G : Space (m+1) → ℝ)
      =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))] f)
    (hV : (wkpBaseCoordinateCLM V : Space (m+1) → ℝ)
      =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))] v)
    (htrace : U-G ∈ wkp0SubmoduleOn (n := m+1) (k := 1) (p := 2)
      (Ω := (D.carrier : Set (Space (m+1)))))
    (horder : ∀ x ∈ frontier (D.carrier : Set (Space (m+1))),f x ≤ v x) :
    letI : Fact (0 < m+1) := ⟨by omega⟩
    letI := D.geometricAtlas
    nativeComparisonPositiveState U V ∈
      wkp0SubmoduleOn (n := m+1) (k := 1) (p := 2) (Ω := (D.carrier : Set (Space (m+1)))) := by
  letI : Fact (0 < m+1) := ⟨by omega⟩
  letI := D.geometricAtlas
  have htraceEq : boundaryNativeTrace D U=boundaryNativeTrace D G := by
    have hz : boundaryNativeTrace D (U-G)=0 :=
      (trace_eq_zero_iff_mem_H10 (U-G)).mpr htrace
    rw [map_sub] at hz
    exact sub_eq_zero.mp hz
  have hGt := boundaryNativeTrace_ae_of_continuousOn D G f hf hG
  have hVt := boundaryNativeTrace_ae_of_continuousOn D V v hv hV
  have hfront : ∀ᵐ x ∂surfaceMeasure (D.carrier : Set (Space (m+1))),
      x ∈ frontier (D.carrier : Set (Space (m+1))) := by
    simpa only [surfaceMeasure,Nat.add_sub_cancel] using
      ae_restrict_mem (μ := Measure.euclideanHausdorffMeasure m) isClosed_frontier.measurableSet
  apply nativeComparisonPositiveState_mem_H10_of_ordered_trace D U V
  rw [htraceEq]
  filter_upwards [hGt,hVt,hfront] with x hg hv hx
  rw [hg,hv]
  exact horder x hx

end WeightedCalderon.CriticalRegularity
