module
public import production_contract_full.NoncriticalBoundaryReductionStatements
public import FullPaperH01SourceBridge
public import FullPaperBoundaryH12FormBridge
public import SmoothBoundaryLiftEquation
public import FullPaperSmoothBoundaryH12Bridge
/-! Genuine bounded surface trace on the complete pure H1 graph.
The classical value for every compact smooth function is derived by
weak-graph base uniqueness, never imposed on an arbitrary representative.
Codex AI; attributed physical trace and graph reused. -/
@[expose] public noncomputable section
namespace PalomarPaper
open WeightedCalderon Set MeasureTheory SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open SobolevSpace.Trace.C1
open scoped ENNReal Sobolev ContDiff
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local instance : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩

def actualH1SurfaceTrace {m : ℕ} (D : SmoothBoundedDomain (m+1))
    (U : Hk (m+1) 1 (D.carrier : Set (Space (m+1)))) :
    Lp ℝ 2 (surfaceMeasureOn D.carrier) :=
  physicalTraceTwo (toSourceDomain D) (toNativeHk U)

theorem actualH1SurfaceTrace_is_trace {m : ℕ}
    (D : SmoothBoundedDomain (m+1)) :
    IsSurfaceH1Trace D.carrier (actualH1SurfaceTrace D) := by
  let Ds := toSourceDomain D
  letI nativeAtlas : SobolevSpace.Boundary.C1ExtensionAtlas (m+1)
      (Ds.carrier : Set (Space (m+1))) := Ds.geometricAtlas
  letI pureAtlas : SobolevSpace.Boundary.C1ExtensionAtlas (m+1)
      (D.carrier : Set (Space (m+1))) := Ds.geometricAtlas
  refine ⟨?_,?_,?_,?_⟩
  · intro U V W hW
    have hNative : toNativeHk W=toNativeHk U+toNativeHk V := by
      apply Subtype.ext
      exact hW
    change physicalTraceTwo Ds (toNativeHk W)=_
    rw [hNative,map_add]
    rfl
  · intro c U W hW
    have hNative : toNativeHk W=c • toNativeHk U := by
      apply Subtype.ext
      exact hW
    change physicalTraceTwo Ds (toNativeHk W)=_
    rw [hNative,map_smul]
    rfl
  · refine ⟨‖physicalTraceTwo Ds‖,norm_nonneg (physicalTraceTwo Ds),?_⟩
    intro U
    exact (physicalTraceTwo Ds).le_opNorm (toNativeHk U)
  · intro phi U hBase
    have hEq : toNativeHk U=compactBoundaryLift Ds phi := by
      apply WkpSpaceOn.ext_of_base_ae D.carrier.isOpen
      exact hBase.trans (compactBoundaryLift_base_ae Ds phi).symm
    change (physicalTraceTwo Ds (toNativeHk U) : Space (m+1)→ℝ)
      =ᵐ[surfaceMeasureOn D.carrier] phi.toFun
    rw [hEq,compactBoundaryLift_eq_globalTest Ds ⟨phi,subset_univ _⟩,
      physicalTraceTwo_classical]
    exact globalTestFunctionBoundaryLpLinear_apply_ae (2 : ENNReal)
      ⟨phi,subset_univ _⟩

theorem actualH1SurfaceTrace_boundary_datum {m : ℕ}
    (D : SmoothBoundedDomain (m+1))
    (f : frontier (D.carrier : Set (Space (m+1)))→ℝ)
    (hf : MemBoundaryH12 D f)
    (U : Hk (m+1) 1 (D.carrier : Set (Space (m+1)))) :
    (actualH1SurfaceTrace D U : Space (m+1)→ℝ)
      =ᵐ[boundarySurfaceMeasure D] boundaryZeroExtension D f ↔
    physicalTraceTwo (toSourceDomain D) (toNativeHk U)=
      physicalBoundaryValueTwo (toSourceDomain D) (boundaryH12NativeDatum D f) := by
  have hValue : (physicalBoundaryValueTwo (toSourceDomain D)
      (boundaryH12NativeDatum D f) : Space (m+1)→ℝ)
      =ᵐ[boundarySurfaceMeasure D] boundaryZeroExtension D f := by
    dsimp only [physicalBoundaryValueTwo,ContinuousLinearMap.comp_apply]
    rw [native_realLpExponentCast_coe_eq]
    exact boundaryH12NativeDatum_value D f hf
  constructor
  · intro h
    exact Lp.ext (h.trans hValue.symm)
  · intro h
    change (physicalTraceTwo (toSourceDomain D) (toNativeHk U) : Space (m+1)→ℝ)
      =ᵐ[boundarySurfaceMeasure D] boundaryZeroExtension D f
    rw [h]
    exact hValue

end PalomarPaper
end
