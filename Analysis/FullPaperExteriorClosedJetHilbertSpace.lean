module
public import FullPaperExteriorInnerH12TraceSourceBridge
/-! The ENTIRE rough exterior class is a genuine closed Hilbert subspace
of the literal L2 weak-jet ambient space. Exact membership, norm, scalar
readout and native linear isometry are proved; no subspace is supplied.
Codex AI; full native trace kernel and graph completeness are attributed. -/
@[expose] public noncomputable section
namespace PalomarPaper
open Set MeasureTheory TopologicalSpace SobolevSpace.GraphSpace
open WeightedCalderon.PhysicalExterior
open scoped ENNReal Sobolev
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}

def nativePartialJetInclusion (Ω : Opens (Space (m+1)))
    (A : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (Ω : Set (Space (m+1))))
    (S : Set (Space (m+1))) :
    letI : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (Ω : Set (Space (m+1))) := A;
    partialDirichletH1 Ω S→L[ℝ]HkAmbient (m+1) 1 (Ω : Set (Space (m+1))) := by
  letI := A
  exact (wkpSubmoduleOn (m+1) 1 (2 : ENNReal) (Ω : Set (Space (m+1)))).subtypeL.comp
    (partialDirichletH1 Ω S).subtypeL

theorem nativePartialJetInclusion_isometry (Ω : Opens (Space (m+1)))
    (A : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (Ω : Set (Space (m+1))))
    (S : Set (Space (m+1))) : Isometry (nativePartialJetInclusion Ω A S) := by
  intro U V
  rfl

def exteriorJetSpace (Ω : Opens (Space (m+1)))
    (A : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (Ω : Set (Space (m+1))))
    (S : Set (Space (m+1))) :
    ClosedSubmodule ℝ (HkAmbient (m+1) 1 (Ω : Set (Space (m+1)))) := by
  letI := A
  refine ⟨LinearMap.range (nativePartialJetInclusion Ω A S).toLinearMap,?_⟩
  exact (nativePartialJetInclusion_isometry Ω A S).isClosedEmbedding.isClosed_range

theorem mem_exteriorJetSpace_iff (Ω : Opens (Space (m+1)))
    (A : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (Ω : Set (Space (m+1))))
    (S : Set (Space (m+1))) (U : HkAmbient (m+1) 1 (Ω : Set (Space (m+1)))) :
    U∈(exteriorJetSpace Ω A S).toSubmodule ↔
      ∃ h : IsHkJet U,OuterTraceZero Ω S (nativeSurfaceH1Trace Ω A) ⟨U,h⟩ := by
  letI := A
  constructor
  · rintro ⟨v,rfl⟩
    refine ⟨(ofNativeHk v.val).property,?_⟩
    exact (outerTraceZero_iff_native Ω A S (ofNativeHk v.val)).mpr
      (by simpa only [toNative_ofNative_Hk] using v.property)
  · rintro ⟨h,hU⟩
    exact ⟨⟨toNativeHk ⟨U,h⟩,(outerTraceZero_iff_native Ω A S ⟨U,h⟩).mp hU⟩,rfl⟩

def nativeExteriorJetEquiv (Ω : Opens (Space (m+1)))
    (A : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (Ω : Set (Space (m+1))))
    (S : Set (Space (m+1))) :
    letI : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (Ω : Set (Space (m+1))) := A;
    partialDirichletH1 Ω S ≃ₗᵢ[ℝ] (exteriorJetSpace Ω A S).toSubmodule := by
  letI := A
  let i : partialDirichletH1 Ω S→ₗᵢ[ℝ](exteriorJetSpace Ω A S).toSubmodule :=
    { toLinearMap :=
        { toFun := fun v => ⟨nativePartialJetInclusion Ω A S v,⟨v,rfl⟩⟩
          map_add' := fun v w => by apply Subtype.ext; rfl
          map_smul' := fun c v => by apply Subtype.ext; rfl }
      norm_map' := fun v => rfl }
  refine LinearIsometryEquiv.ofSurjective i ?_
  intro v
  obtain ⟨u,hu⟩ := v.property
  exact ⟨u,Subtype.ext hu⟩

theorem nativeExteriorJetEquiv_apply_val (Ω : Opens (Space (m+1)))
    (A : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (Ω : Set (Space (m+1))))
    (S : Set (Space (m+1))) :
    letI : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (Ω : Set (Space (m+1))) := A;
    ∀ v : partialDirichletH1 Ω S,
      ((nativeExteriorJetEquiv Ω A S) v).val=nativePartialJetInclusion Ω A S v := by
  intro v
  rfl

def exteriorJetReadout (Ω : Opens (Space (m+1)))
    (A : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (Ω : Set (Space (m+1))))
    (S : Set (Space (m+1))) (U : (exteriorJetSpace Ω A S).toSubmodule) :
    Hk (m+1) 1 (Ω : Set (Space (m+1))) :=
  ⟨U.val,((mem_exteriorJetSpace_iff Ω A S U.val).mp U.property).choose⟩

theorem exteriorJetReadout_val (Ω : Opens (Space (m+1)))
    (A : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (Ω : Set (Space (m+1))))
    (S : Set (Space (m+1))) (U : (exteriorJetSpace Ω A S).toSubmodule) :
    (exteriorJetReadout Ω A S U).val=U.val := rfl

theorem exteriorJetReadout_norm (Ω : Opens (Space (m+1)))
    (A : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (Ω : Set (Space (m+1))))
    (S : Set (Space (m+1))) (U : (exteriorJetSpace Ω A S).toSubmodule) :
    hkNorm (exteriorJetReadout Ω A S U)=‖U‖ := rfl

theorem exteriorJetReadout_outerZero (Ω : Opens (Space (m+1)))
    (A : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (Ω : Set (Space (m+1))))
    (S : Set (Space (m+1))) (U : (exteriorJetSpace Ω A S).toSubmodule) :
    OuterTraceZero Ω S (nativeSurfaceH1Trace Ω A) (exteriorJetReadout Ω A S U) :=
  ((mem_exteriorJetSpace_iff Ω A S U.val).mp U.property).choose_spec

theorem toNativeHk_exteriorJetReadout (Ω : Opens (Space (m+1)))
    (A : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (Ω : Set (Space (m+1))))
    (S : Set (Space (m+1))) (U : (exteriorJetSpace Ω A S).toSubmodule) :
    letI : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (Ω : Set (Space (m+1))) := A;
    toNativeHk (exteriorJetReadout Ω A S U)=((nativeExteriorJetEquiv Ω A S).symm U).val := by
  letI := A
  apply Subtype.ext
  have hi : nativePartialJetInclusion Ω A S ((nativeExteriorJetEquiv Ω A S).symm U)=U.val := by
    rw [←nativeExteriorJetEquiv_apply_val]
    exact congrArg Subtype.val ((nativeExteriorJetEquiv Ω A S).apply_symm_apply U)
  exact hi.symm

end PalomarPaper
