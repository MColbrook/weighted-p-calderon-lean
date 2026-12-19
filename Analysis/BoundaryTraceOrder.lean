module

public import BoundaryTraceTruncation
public import SurfaceCutoffMultiplier
public import PDE.Spaces.Sobolev.Boundary.Trace.C1.Lattice

/-! True boundary truncation admissibility from Sobolev trace order.
No closure-continuous scalar representative is assumed. The actual Hilbert
trace commutes with cutoff multiplication by strong smooth density and
continuity, and with positive parts by the pinned proved lattice theorem.
Consequently an AE upper trace bound on the cutoff support constructs the
genuine zero-trace positive-part test. The C0 version is only a specialization.
Author: Codex AI. Reuse: PDEAtlas Team Apache-2.0,
commit 5667695a5658fd715b2b0066e961f33fe056b258, Trace/C1/Lattice.lean
and ContinuousRepresentative.lean, actual global smooth density, true trace
kernel and the accepted physical surface L2 cutoff multiplier.
This does not construct differentiated gradient traces or boundary regularity. -/

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace WeightedCalderon.WeakProblem

open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.Trace.C1 SobolevSpace.Approximation.UpToBoundary
open SobolevSpace.Boundary SobolevSpace.Boundary.Geometry.SurfaceMeasure
open scoped ENNReal InnerProductSpace Sobolev Distributions

set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

 def boundaryNativeTrace {m : ℕ} (D : SmoothBoundedDomain (m+1)) :
    WkpSpaceOn (m+1) 1 2 (D.carrier : Set (Space (m+1))) →L[ℝ]
      Lp ℝ 2 (surfaceMeasure (D.carrier : Set (Space (m+1)))) := by
  letI := D.geometricAtlas
  exact SobolevSpace.Trace.C1.trace

 theorem boundaryNativeTrace_cutoff {m : ℕ} (D : SmoothBoundedDomain (m+1))
    (η : SmoothTest (⊤ : Opens (Space (m+1))))
    (U : WkpSpaceOn (m+1) 1 2 (D.carrier : Set (Space (m+1)))) :
    boundaryNativeTrace D (cutoffCLM η U)=
      compactSurfaceMultiplier D η η.contDiff.continuous η.hasCompactSupport (boundaryNativeTrace D U) := by
  letI : Fact (0 < m+1) := ⟨by omega⟩
  letI := D.geometricAtlas
  obtain ⟨P⟩ := exists_inwardPartition D.carrier.isOpen D.bounded
    (hasC1Boundary_of_local_graph D.hasC1GraphBoundary)
  have heq := (denseRange_globalTestFunctionToDomainW1pLinear
    (Ω := (D.carrier : Set (Space (m+1)))) 2 (by norm_num)).equalizer
    ((boundaryNativeTrace D).continuous.comp (cutoffCLM η).continuous)
    ((compactSurfaceMultiplier D η η.contDiff.continuous η.hasCompactSupport).continuous.comp
      (boundaryNativeTrace D).continuous) ?_
  · exact congrFun heq U
  funext φ
  apply Lp.ext
  let W := globalTestFunctionToDomainW1pLinear (Ω := (D.carrier : Set (Space (m+1)))) 2 φ
  have hbase : baseRepresentative W =ᵐ[SobolevSpace.domainMeasure (m+1)
      (D.carrier : Set (Space (m+1)))] φ.1.toFun := by
    dsimp only [W]
    rw [globalTestFunctionToDomainW1pLinear_eq_mk]
    simpa only [baseRepresentative,baseIndex_toList,PDE.iteratedPartialDeriv] using
      mkWkpSpaceOnOfContDiff_apply_ae (Ω := (D.carrier : Set (Space (m+1)))) φ.1.toFun
        φ.1.contDiff φ.1.hasCompactSupport (baseIndex (m+1) 1)
  have hcut : baseRepresentative (cutoffCLM η W) =ᵐ[SobolevSpace.domainMeasure (m+1)
      (D.carrier : Set (Space (m+1)))] fun x ↦ η x*φ.1 x := by
    filter_upwards [cutoffCLM_base_apply_ae η W,hbase] with x hx hw
    exact hx.trans (congrArg (η x * ·) hw)
  have hleft : (boundaryNativeTrace D (cutoffCLM η W) : Space (m+1) → ℝ)
      =ᵐ[surfaceMeasure (D.carrier : Set (Space (m+1)))] fun x ↦ η x*φ.1 x := by
    change (SobolevSpace.Trace.C1.trace (cutoffCLM η W) : Space (m+1) → ℝ) =ᵐ[_] _
    exact trace_eq_ae_of_continuousOn P (cutoffCLM η W)
      (η.contDiff.continuous.mul φ.1.contDiff.continuous).continuousOn hcut
  have hright : (boundaryNativeTrace D W : Space (m+1) → ℝ)
      =ᵐ[surfaceMeasure (D.carrier : Set (Space (m+1)))] φ.1.toFun := by
    change (SobolevSpace.Trace.C1.trace W : Space (m+1) → ℝ) =ᵐ[_] _
    exact trace_eq_ae_of_continuousOn P W φ.1.contDiff.continuous.continuousOn hbase
  have hmul := compactSurfaceMultiplier_apply_ae D η η.contDiff.continuous η.hasCompactSupport
    (boundaryNativeTrace D W)
  filter_upwards [hleft,hright,hmul] with x hl hr hm
  exact hl.trans (hm.trans (congrArg (η x * ·) hr)).symm

 theorem boundaryNativeTrace_upperState_ae {m : ℕ} (D : SmoothBoundedDomain (m+1))
    (U : WkpSpaceOn (m+1) 1 2 (D.carrier : Set (Space (m+1)))) (k : ℝ) :
    (boundaryNativeTrace D (boundaryUpperState D U k) : Space (m+1) → ℝ)
      =ᵐ[surfaceMeasure (D.carrier : Set (Space (m+1)))]
        fun x ↦ max (boundaryNativeTrace D U x-k) 0 := by
  letI : Fact (0 < m+1) := ⟨by omega⟩
  letI := D.geometricAtlas
  obtain ⟨P⟩ := exists_inwardPartition D.carrier.isOpen D.bounded
    (hasC1Boundary_of_local_graph D.hasC1GraphBoundary)
  have hconst : (boundaryNativeTrace D (wkpConstant (n := m+1) (p := 2)
      (Ω := (D.carrier : Set (Space (m+1)))) k) : Space (m+1) → ℝ)
      =ᵐ[surfaceMeasure (D.carrier : Set (Space (m+1)))] fun _ ↦ k := by
    change (SobolevSpace.Trace.C1.trace (wkpConstant k) : Space (m+1) → ℝ) =ᵐ[_] _
    exact trace_eq_ae_of_continuousOn P (wkpConstant k) continuousOn_const
      (wkpConstant_base_ae (n := m+1) (p := 2) (Ω := (D.carrier : Set (Space (m+1)))) k)
  have ht : boundaryNativeTrace D (boundaryUpperState D U k)=
      Lp.posPart (boundaryNativeTrace D (U-wkpConstant k)) := by
    exact trace_posPart P (U-wkpConstant k)
  rw [ht,map_sub]
  filter_upwards [Lp.coeFn_posPart ((boundaryNativeTrace D U)-
      boundaryNativeTrace D (wkpConstant k)),
    Lp.coeFn_sub (boundaryNativeTrace D U) (boundaryNativeTrace D (wkpConstant k)),hconst]
    with x hpos hsub hc
  exact hpos.trans (congrArg (fun t : ℝ ↦ max t 0) (hsub.trans
    (congrArg (boundaryNativeTrace D U x - ·) hc)))

 theorem boundary_cutoff_upperState_mem_H10_of_trace_bound {m : ℕ}
    (D : SmoothBoundedDomain (m+1))
    (U : WkpSpaceOn (m+1) 1 2 (D.carrier : Set (Space (m+1)))) (k : ℝ)
    (η : SmoothTest (⊤ : Opens (Space (m+1))))
    (htrace : ∀ᵐ x ∂surfaceMeasure (D.carrier : Set (Space (m+1))),
      x∈tsupport (η : Space (m+1) → ℝ) → boundaryNativeTrace D U x≤k) :
    cutoffCLM η (boundaryUpperState D U k) ∈
      (h10SubmoduleOn (n := m+1) (Ω := (D.carrier : Set (Space (m+1))))).toSubmodule := by
  letI := D.geometricAtlas
  have hcut := boundaryNativeTrace_cutoff D η (boundaryUpperState D U k)
  have hmul := compactSurfaceMultiplier_apply_ae D η η.contDiff.continuous η.hasCompactSupport
    (boundaryNativeTrace D (boundaryUpperState D U k))
  have hupper := boundaryNativeTrace_upperState_ae D U k
  have hz : (boundaryNativeTrace D (cutoffCLM η (boundaryUpperState D U k)) : Space (m+1) → ℝ)
      =ᵐ[surfaceMeasure (D.carrier : Set (Space (m+1)))] fun _ ↦ 0 := by
    rw [hcut]
    filter_upwards [hmul,hupper,htrace] with x hm hu ht
    rw [hm,hu]
    by_cases hη : η x=0
    · rw [hη,zero_mul]
    · rw [max_eq_right (sub_nonpos.mpr (ht (subset_tsupport (η : Space (m+1) → ℝ) hη))),mul_zero]
  have hzero : boundaryNativeTrace D (cutoffCLM η (boundaryUpperState D U k))=0 :=
    Lp.eq_zero_iff_ae_eq_zero.mpr hz
  exact (trace_eq_zero_iff_mem_H10 (cutoffCLM η (boundaryUpperState D U k))).mp hzero

 theorem boundaryNativeTrace_ae_of_continuousOn {m : ℕ} (D : SmoothBoundedDomain (m+1))
    (U : WkpSpaceOn (m+1) 1 2 (D.carrier : Set (Space (m+1))))
    (f : Space (m+1) → ℝ) (hf : ContinuousOn f (closure (D.carrier : Set (Space (m+1)))))
    (hUf : baseRepresentative U =ᵐ[SobolevSpace.domainMeasure (m+1)
      (D.carrier : Set (Space (m+1)))] f) :
    (boundaryNativeTrace D U : Space (m+1) → ℝ)
      =ᵐ[surfaceMeasure (D.carrier : Set (Space (m+1)))] f := by
  letI := D.geometricAtlas
  obtain ⟨P⟩ := exists_inwardPartition D.carrier.isOpen D.bounded
    (hasC1Boundary_of_local_graph D.hasC1GraphBoundary)
  exact trace_eq_ae_of_continuousOn P U hf hUf

 theorem boundary_cutoff_upperState_mem_H10_of_continuous_boundary_bound {m : ℕ}
    (D : SmoothBoundedDomain (m+1))
    (U : WkpSpaceOn (m+1) 1 2 (D.carrier : Set (Space (m+1))))
    (f : Space (m+1) → ℝ) (hf : ContinuousOn f (closure (D.carrier : Set (Space (m+1)))))
    (hUf : baseRepresentative U =ᵐ[SobolevSpace.domainMeasure (m+1)
      (D.carrier : Set (Space (m+1)))] f)
    (k : ℝ) (η : SmoothTest (⊤ : Opens (Space (m+1))))
    (hb : ∀ x∈tsupport (η : Space (m+1) → ℝ) ∩ frontier (D.carrier : Set (Space (m+1))),f x≤k) :
    cutoffCLM η (boundaryUpperState D U k) ∈
      (h10SubmoduleOn (n := m+1) (Ω := (D.carrier : Set (Space (m+1))))).toSubmodule := by
  apply boundary_cutoff_upperState_mem_H10_of_trace_bound D U k η
  have ht := boundaryNativeTrace_ae_of_continuousOn D U f hf hUf
  have hfront : ∀ᵐ x ∂surfaceMeasure (D.carrier : Set (Space (m+1))),
      x∈frontier (D.carrier : Set (Space (m+1))) := by
    simpa only [surfaceMeasure,Nat.add_sub_cancel] using
      ae_restrict_mem (μ := Measure.euclideanHausdorffMeasure m) isClosed_frontier.measurableSet
  filter_upwards [ht,hfront] with x hx hxb hη
  exact hx.trans_le (hb x ⟨hη,hxb⟩)

end WeightedCalderon.WeakProblem
