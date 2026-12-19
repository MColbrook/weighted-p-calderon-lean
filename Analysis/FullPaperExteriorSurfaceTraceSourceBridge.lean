module
public import production_contract_full.SobolevTraceTopologyVocabulary
public import FullPaperSobolevSourceBridge
public import PartialDirichletSobolevSpace
/-! The full pure rough H1 surface trace and its literal partial kernel
are the actual native trace and ENTIRE outer-zero-trace space.
No inner trace, state or source is restricted. Codex AI; pinned trace,
classical smooth embedding and weak-jet interoperability are attributed. -/
@[expose] public noncomputable section
namespace PalomarPaper
open Set MeasureTheory TopologicalSpace SobolevSpace.GraphSpace SobolevSpace.Trace.C1
open WeightedCalderon.PhysicalExterior
open SobolevSpace.Boundary.Geometry.SurfaceMeasure
open scoped ENNReal ContDiff Sobolev
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}

theorem surfaceMeasureOn_eq_native (Ω : Opens (Space (m+1))) :
    surfaceMeasureOn Ω=surfaceMeasure (Ω : Set (Space (m+1))) := rfl

def nativeSurfaceH1Trace (Ω : Opens (Space (m+1)))
    (A : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (Ω : Set (Space (m+1)))) :
    Hk (m+1) 1 (Ω : Set (Space (m+1)))→Lp ℝ 2 (surfaceMeasureOn Ω) := by
  letI := A
  exact fun U => trace (m := m) (Ω := (Ω : Set (Space (m+1)))) (toNativeHk U)

theorem nativeSurfaceH1Trace_spec (Ω : Opens (Space (m+1)))
    (A : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (Ω : Set (Space (m+1)))) :
    IsSurfaceH1Trace Ω (nativeSurfaceH1Trace Ω A) := by
  letI := A
  let t := trace (m := m) (Ω := (Ω : Set (Space (m+1))))
  refine ⟨?_,?_,?_,?_⟩
  · intro U V W hW
    have h : toNativeHk W=toNativeHk U+toNativeHk V := by
      apply Subtype.ext
      exact hW
    change t (toNativeHk W)=t (toNativeHk U)+t (toNativeHk V)
    rw [h,map_add]
  · intro c U W hW
    have h : toNativeHk W=c • toNativeHk U := by
      apply Subtype.ext
      exact hW
    change t (toNativeHk W)=c • t (toNativeHk U)
    rw [h,map_smul]
  · refine ⟨‖t‖,t.opNorm_nonneg,?_⟩
    intro U
    exact t.le_opNorm (toNativeHk U)
  · intro φ U hU
    let Φ : SobolevSpace.Trace.HalfSpace.GlobalTestFunction m := ⟨φ,subset_univ _⟩
    let v := globalTestFunctionToDomainW1pLinear
      (m := m) (Ω := (Ω : Set (Space (m+1)))) (2 : ENNReal) Φ
    have hv : (wkpBaseCoordinateCLM v : Space (m+1)→ℝ)
        =ᵐ[domainMeasure Ω] φ.toFun := by
      dsimp only [v]
      rw [globalTestFunctionToDomainW1pLinear_eq_mk]
      simpa only [wkpBaseCoordinateCLM_apply,baseIndex_toList,PDE.iteratedPartialDeriv,Φ]
        using! mkWkpSpaceOnOfContDiff_apply_ae
          (k := 1) (p := (2 : ENNReal)) (Ω := (Ω : Set (Space (m+1))))
          φ.toFun φ.contDiff φ.hasCompactSupport (baseIndex (m+1) 1)
    have hUv : toNativeHk U=v := by
      apply wkpBaseCoordinateCLM_injective Ω.isOpen
      apply Lp.ext
      exact hU.trans hv.symm
    dsimp only [nativeSurfaceH1Trace]
    rw [hUv,trace_classical]
    exact globalTestFunctionBoundaryLpLinear_apply_ae
      (m := m) (Ω := (Ω : Set (Space (m+1)))) (2 : ENNReal) Φ

theorem outerTraceZero_iff_native (Ω : Opens (Space (m+1)))
    (A : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (Ω : Set (Space (m+1))))
    (S : Set (Space (m+1))) (U : Hk (m+1) 1 (Ω : Set (Space (m+1)))) :
    OuterTraceZero Ω S (nativeSurfaceH1Trace Ω A) U ↔
      letI : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (Ω : Set (Space (m+1))) := A;
      toNativeHk U∈partialDirichletH1 Ω S := by
  letI := A
  exact (mem_partialDirichletH1_iff Ω S (toNativeHk U)).symm

def nativePartialOuterEquiv (Ω : Opens (Space (m+1)))
    (A : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (Ω : Set (Space (m+1))))
    (S : Set (Space (m+1))) :
    PartialOuterH1 Ω S (nativeSurfaceH1Trace Ω A) ≃
      letI : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (Ω : Set (Space (m+1))) := A;
      partialDirichletH1 Ω S := by
  letI := A
  exact {
    toFun := fun U => ⟨toNativeHk U.val,(outerTraceZero_iff_native Ω A S U.val).mp U.property⟩
    invFun := fun U => ⟨ofNativeHk U.val,(outerTraceZero_iff_native Ω A S (ofNativeHk U.val)).mpr
      (by simpa only [toNative_ofNative_Hk] using U.property)⟩
    left_inv := fun U => by
      apply Subtype.ext
      exact ofNative_toNative_Hk U.val
    right_inv := fun U => by
      apply Subtype.ext
      exact toNative_ofNative_Hk U.val }

theorem nativePartialOuterEquiv_isometry (Ω : Opens (Space (m+1)))
    (A : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (Ω : Set (Space (m+1))))
    (S : Set (Space (m+1))) :
    Isometry (nativePartialOuterEquiv Ω A S) := by
  intro U V
  rfl

end PalomarPaper
