module

public import OriginalContinuousBoundaryTrace
public import NativeNegativeStrip
public import PDE.Spaces.Sobolev.Boundary.Trace.C1.ZeroTrace

/-! Genuine boundary De Giorgi tests from the actual geometric trace.
A compact smooth cutoff of (u-k)+ belongs to the closure-defined H10
space whenever the actual continuous boundary representative is at most
k on the cutoff support. The cutoff may cross the original boundary;
its H10 membership is DERIVED from the true trace kernel and continuous
representative theorem, not assumed as a PDE testing certificate.
No differentiability of the solution or coefficients is used here.
Author: Codex AI. Reuse: pinned PDEAtlas positive
part composition, continuous trace/kernel and original defining-function
atlas; Mathlib real max and native Lp representative identities. -/

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace WeightedCalderon.WeakProblem

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.Trace.C1 SobolevSpace.Approximation.UpToBoundary
open SobolevSpace.Boundary SobolevSpace.Boundary.Geometry.SurfaceMeasure
open scoped InnerProductSpace ContDiff Topology ENNReal Sobolev Distributions

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

 def boundaryUpperState {m : ℕ} (D : SmoothBoundedDomain (m+1))
    (U : WkpSpaceOn (m+1) 1 2 (D.carrier : Set (Space (m+1)))) (k : ℝ) :
    WkpSpaceOn (m+1) 1 2 (D.carrier : Set (Space (m+1))) :=
  letI := D.geometricAtlas
  lipschitzCompositionOn D.carrier.isOpen Lp.lipschitzWith_pos_part (U-wkpConstant k)

 theorem boundaryUpperState_base_ae {m : ℕ} (D : SmoothBoundedDomain (m+1))
    (U : WkpSpaceOn (m+1) 1 2 (D.carrier : Set (Space (m+1)))) (k : ℝ) :
    (wkpBaseCoordinateCLM (boundaryUpperState D U k) : Space (m+1) → ℝ)
      =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))]
        fun x ↦ max (wkpBaseCoordinateCLM U x-k) 0 := by
  letI : Fact (0 < m+1) := ⟨by omega⟩
  letI := D.geometricAtlas
  exact (lipschitzCompositionOn_base_ae D.carrier.isOpen Lp.lipschitzWith_pos_part
    (U-wkpConstant k)).trans
      ((CriticalRegularity.native_shifted_base_ae U k).fun_comp (fun t ↦ max t 0))

 theorem boundary_cutoff_upperState_mem_H10_of_boundary_bound
    {m : ℕ} (D : SmoothBoundedDomain (m+1))
    (U : WkpSpaceOn (m+1) 1 2 (D.carrier : Set (Space (m+1))))
    (f : Space (m+1) → ℝ) (hf : ContinuousOn f (closure (D.carrier : Set (Space (m+1)))))
    (hUf : (wkpBaseCoordinateCLM U : Space (m+1) → ℝ)
      =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))] f)
    (k : ℝ) (η : SmoothTest (⊤ : TopologicalSpace.Opens (Space (m+1))))
    (hboundary : ∀ x ∈ tsupport (η : Space (m+1) → ℝ) ∩
      frontier (D.carrier : Set (Space (m+1))), f x ≤ k) :
    cutoffCLM (p := 2) (Ω := (D.carrier : Set (Space (m+1)))) η (boundaryUpperState D U k) ∈
      (h10SubmoduleOn (n := m+1) (Ω := (D.carrier : Set (Space (m+1))))).toSubmodule := by
  letI : Fact (0 < m+1) := ⟨by omega⟩
  letI := D.geometricAtlas
  let Z := cutoffCLM (p := 2) (Ω := (D.carrier : Set (Space (m+1)))) η (boundaryUpperState D U k)
  let g : Space (m+1) → ℝ := fun x ↦ η x*max (f x-k) 0
  have hg : ContinuousOn g (closure (D.carrier : Set (Space (m+1)))) :=
    η.contDiff.continuous.continuousOn.mul (continuous_max.comp_continuousOn
      ((hf.sub continuousOn_const).prodMk continuousOn_const))
  have hZg : baseRepresentative Z =ᵐ[SobolevSpace.domainMeasure (m+1)
      (D.carrier : Set (Space (m+1)))] g := by
    filter_upwards [cutoffCLM_base_apply_ae η (boundaryUpperState D U k),
      boundaryUpperState_base_ae D U k,hUf] with x hx hupper hu
    exact hx.trans (congrArg (η x * ·) (hupper.trans (congrArg (fun t : ℝ ↦ max (t-k) 0) hu)))
  have hgz : EqOn g (fun _ ↦ 0) (frontier (D.carrier : Set (Space (m+1)))) := by
    intro x hx
    by_cases hη : η x=0
    · simp only [g,hη,zero_mul]
    · have hfk := hboundary x ⟨subset_tsupport (η : Space (m+1) → ℝ) hη,hx⟩
      simp only [g,max_eq_right (sub_nonpos.mpr hfk),mul_zero]
  obtain ⟨P⟩ := exists_inwardPartition D.carrier.isOpen D.bounded
    (hasC1Boundary_of_local_graph D.hasC1GraphBoundary)
  have htrace := trace_eq_ae_of_continuousOn P Z hg hZg
  have hfront : ∀ᵐ x ∂surfaceMeasure D.carrier,
      x ∈ frontier (D.carrier : Set (Space (m+1))) := by
    simpa only [surfaceMeasure,Nat.add_sub_cancel] using
      ae_restrict_mem (μ := Measure.euclideanHausdorffMeasure m) isClosed_frontier.measurableSet
  have hz : (SobolevSpace.Trace.C1.trace Z : Space (m+1) → ℝ)
      =ᵐ[surfaceMeasure D.carrier] (fun _ ↦ 0) := by
    filter_upwards [htrace,hfront] with x hx hxb
    exact hx.trans (hgz hxb)
  exact (trace_eq_zero_iff_mem_H10 Z).mp (Lp.eq_zero_iff_ae_eq_zero.mpr hz)

end WeightedCalderon.WeakProblem
