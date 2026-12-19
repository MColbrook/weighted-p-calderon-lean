module
public import FullPaperExteriorSurfaceTraceSourceBridge
public import FullPaperBoundaryH12ReverseNormBridge
public import FullPaperNativeBoundaryH12Representative
public import FullPaperBoundaryH12FormSmoothDensity
public import SharedPhysicalBoundaryTrace
/-! Actual full inner H12 trace on the rough exterior H1 space.
The pure outer kernel is complete by its genuine native isometry.
No scalar, gradient, trace agreement or readout certificate is assumed. -/
@[expose] public noncomputable section
namespace PalomarPaper
open Set MeasureTheory TopologicalSpace SobolevSpace.GraphSpace SobolevSpace.Trace.C1
open WeightedCalderon.WeakProblem WeightedCalderon.PhysicalExterior
open SobolevSpace.Boundary.Geometry.SurfaceMeasure
open scoped ENNReal ContDiff Sobolev
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} [Fact (0 < m+1)] [NeZero (m+1)]
local instance : Fact (1≤ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩

theorem completeSpace_partialOuterH1 (Ω : Opens (Space (m+1)))
    (A : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (Ω : Set (Space (m+1))))
    (S : Set (Space (m+1))) :
    CompleteSpace (PartialOuterH1 Ω S (nativeSurfaceH1Trace Ω A)) := by
  letI := A
  let e : PartialOuterH1 Ω S (nativeSurfaceH1Trace Ω A) ≃ᵢ partialDirichletH1 Ω S :=
    { nativePartialOuterEquiv Ω A S with
      isometry_toFun := nativePartialOuterEquiv_isometry Ω A S }
  exact e.completeSpace

def nativeInnerH12Trace (D : SmoothBoundedDomain (m+1))
    (Ω : Opens (Space (m+1)))
    (A : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (Ω : Set (Space (m+1)))) :
    Hk (m+1) 1 (Ω : Set (Space (m+1)))→
      (frontier (D.carrier : Set (Space (m+1)))→ℝ) := by
  letI := A
  exact fun U => nativeBoundaryH12Representative D
    (innerFractionalTrace (toSourceDomain D) Ω (toNativeHk U))

theorem boundaryH12NativeDatum_nativeInnerH12Trace
    (D : SmoothBoundedDomain (m+1)) (Ω : Opens (Space (m+1)))
    (A : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (Ω : Set (Space (m+1))))
    (U : Hk (m+1) 1 (Ω : Set (Space (m+1)))) :
    letI : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (Ω : Set (Space (m+1))) := A;
    boundaryH12NativeDatum D (nativeInnerH12Trace D Ω A U)=
      innerFractionalTrace (toSourceDomain D) Ω (toNativeHk U) := by
  letI := A
  exact (nativeBoundaryH12Representative_mem_and_datum D
    (innerFractionalTrace (toSourceDomain D) Ω (toNativeHk U))).2

theorem nativeInnerH12Trace_spec (D : SmoothBoundedDomain (m+1))
    (Ω : Opens (Space (m+1)))
    (A : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (Ω : Set (Space (m+1))))
    (hΓ : frontier (D.carrier : Set (Space (m+1)))⊆frontier (Ω : Set (Space (m+1)))) :
    IsInnerH12Trace D Ω (nativeSurfaceH1Trace Ω A) (nativeInnerH12Trace D Ω A) := by
  letI := A
  let v := innerFractionalTrace (toSourceDomain D) Ω
  refine ⟨?_,?_⟩
  · intro U
    refine ⟨(nativeBoundaryH12Representative_mem_and_datum D (v (toNativeHk U))).1,?_⟩
    have hVal := physicalValue_innerFractionalTrace (toSourceDomain D) Ω hΓ (toNativeHk U)
    have hValFn := congrArg (fun f : Lp ℝ 2
      (surfaceMeasure ((toSourceDomain D).carrier : Set (Space (m+1)))) =>
        (f : Space (m+1)→ℝ)) hVal
    dsimp only [physicalBoundaryValueTwo,ContinuousLinearMap.comp_apply] at hValFn
    rw [coeFn_realLpExponentCast] at hValFn
    have hR := Lp.restrictionCLMOfLE_apply_ae
      (surfaceMeasure_le_of_frontier_subset (toSourceDomain D) Ω hΓ)
      (trace (m := m) (Ω := (Ω : Set (Space (m+1)))) (toNativeHk U))
    have hRV : (innerSurfaceTrace (toSourceDomain D) Ω hΓ (toNativeHk U) :
        Space (m+1)→ℝ)=ᵐ[boundarySurfaceMeasure D]
        (nativeSurfaceH1Trace Ω A U : Space (m+1)→ℝ) := by
      simpa only [innerSurfaceTrace,ContinuousLinearMap.comp_apply,nativeSurfaceH1Trace]
        using! hR
    change boundaryZeroExtension D (nativeBoundaryH12Representative D (v (toNativeHk U)))
      =ᵐ[boundarySurfaceMeasure D] _
    refine (nativeBoundaryH12Representative_value D (v (toNativeHk U))).symm.trans ?_
    dsimp only [v]
    rw [hValFn]
    exact hRV
  · intro B
    obtain ⟨C,hC,hBound⟩ := exists_boundaryH12Atlas_norm_bound_by_native D B
    refine ⟨C*‖v‖,mul_nonneg hC v.opNorm_nonneg,?_⟩
    intro U
    have hb := hBound (v (toNativeHk U))
      (nativeBoundaryH12Representative D (v (toNativeHk U)))
      (nativeBoundaryH12Representative_value D (v (toNativeHk U)))
    calc
      _ ≤ C*‖v (toNativeHk U)‖ := hb
      _ ≤ C*(‖v‖*‖toNativeHk U‖) := mul_le_mul_of_nonneg_left (v.le_opNorm _) hC
      _ = (C*‖v‖)*hkNorm U := by rw [mul_assoc]; rfl

end PalomarPaper
