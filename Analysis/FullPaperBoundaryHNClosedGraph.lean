module
public import production_contract_full.BoundaryIntegerSobolevVocabulary
public import FullPaperSobolevSourceBridge
public import FullPaperBoundaryAtlasSourceBridge
public import ActualBoundaryIntegerSobolev
/-! The pure boundary H^N carrier is EXACTLY the full compatible weak-jet
graph. Its ordinary closed-span definition does not enlarge that set.
Every raw weak-jet tuple is included, and every carrier element satisfies
ALL literal weak derivative and actual chart-coordinate identities.
Codex AI; actual PDEAtlas weak-jet closedness,
chart L2 transport, and the existing pure/source identifications reused. -/
@[expose] public noncomputable section
namespace PalomarPaper
open Set MeasureTheory SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.Trace.C1
open WeightedCalderon.BoundarySobolev
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def sourceBoundaryHNRawBase {m : ℕ} (D : SmoothBoundedDomain (m+1))
    (A : SmoothBoundaryAtlas D) (N : ℕ) :
    BoundaryHNRaw D A N →L[ℝ] Lp ℝ 2 (boundarySurfaceMeasure D) :=
  WithLp.fstL 2 ℝ _ _

def sourceBoundaryHNRawJet {m : ℕ} (D : SmoothBoundedDomain (m+1))
    (A : SmoothBoundaryAtlas D) (N : ℕ) (i : Fin A.N) :
    BoundaryHNRaw D A N →L[ℝ] WkpAmbientOn m N 2 univ :=
  (PiLp.proj (𝕜:=ℝ) (p:=2) (β:=fun _ : Fin A.N =>
    WkpAmbientOn m N 2 univ) i).comp (WithLp.sndL 2 ℝ _ _)

def sourceBoundaryHNWholeBase (m N : ℕ) :
    WkpAmbientOn m N 2 univ →L[ℝ] Lp ℝ 2 (volume : Measure (Space m)) :=
  (wholeSpaceL2Equiv (n:=m)).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (PiLp.proj (𝕜:=ℝ) (p:=2) (β:=fun _ : DerivIndex m N => DerivLp m 2 univ)
      (baseIndex m N))

def sourceBoundaryHNRawSubmodule {m : ℕ} (D : SmoothBoundedDomain (m+1))
    (A : SmoothBoundaryAtlas D) (N : ℕ) : Submodule ℝ (BoundaryHNRaw D A N) :=
  (⨅ i : Fin A.N,(wkpSubmoduleOn m N 2 univ).comap (sourceBoundaryHNRawJet D A N i).toLinearMap) ⊓
    finiteObservationGraph
      (Fractional.localizedBoundaryCoordinates (Ω:=(D.carrier : Set (Space (m+1))))
        (hΩ:=smoothBoundaryAtlasToNative D A) 2)
      (sourceBoundaryHNRawBase D A N)
      (sourceBoundaryHNRawJet D A N) (sourceBoundaryHNWholeBase m N)

theorem sourceBoundaryHNRawSubmodule_mem_iff {m : ℕ}
    (D : SmoothBoundedDomain (m+1)) (A : SmoothBoundaryAtlas D) (N : ℕ)
    (u : BoundaryHNRaw D A N) :
    u∈sourceBoundaryHNRawSubmodule D A N ↔
      ∀ i : Fin A.N,IsWkpOn (sourceBoundaryHNRawJet D A N i u) ∧
        Fractional.localizedBoundaryCoordinates
          (Ω:=(D.carrier : Set (Space (m+1))))
          (hΩ:=smoothBoundaryAtlasToNative D A) 2 i (sourceBoundaryHNRawBase D A N u)=
          sourceBoundaryHNWholeBase m N (sourceBoundaryHNRawJet D A N i u) := by
  simp only [sourceBoundaryHNRawSubmodule,Submodule.mem_inf,Submodule.mem_iInf,
    Submodule.mem_comap,finiteObservationGraph_mem_iff]
  exact ⟨fun h i => ⟨h.1 i,h.2 i⟩,fun h => ⟨fun i => (h i).1,fun i => (h i).2⟩⟩

theorem sourceBoundaryHNRawSubmodule_isClosed {m : ℕ}
    (D : SmoothBoundedDomain (m+1)) (A : SmoothBoundaryAtlas D) (N : ℕ) :
    IsClosed (sourceBoundaryHNRawSubmodule D A N : Set (BoundaryHNRaw D A N)) := by
  have hW : IsClosed
      ((⨅ i : Fin A.N,(wkpSubmoduleOn m N 2 univ).comap
        (sourceBoundaryHNRawJet D A N i).toLinearMap : Submodule ℝ (BoundaryHNRaw D A N)) :
          Set (BoundaryHNRaw D A N)) := by
    simp only [Submodule.coe_iInf]
    exact isClosed_iInter (fun i =>
      (isClosed_WkpSubmoduleOn m N 2 univ).preimage
        (sourceBoundaryHNRawJet D A N i).continuous)
  exact hW.inter (finiteObservationGraph_isClosed _ _ _ _)

theorem isBoundaryHNJet_iff_source_graph {m : ℕ}
    (D : SmoothBoundedDomain (m+1)) (A : SmoothBoundaryAtlas D) (N : ℕ)
    (u : BoundaryHNRaw D A N) :
    IsBoundaryHNJet D A N u ↔ u∈sourceBoundaryHNRawSubmodule D A N := by
  letI := smoothBoundaryAtlasToNative D A
  have hLoc (i : Fin A.N) :
      (Fractional.localizedBoundaryCoordinates 2 i (sourceBoundaryHNRawBase D A N u) :
        Space m→ℝ)=ᵐ[volume]
      boundaryLocalizedCoordinate D A
        (fun P : frontier (D.carrier : Set (Space (m+1))) =>
          (WithLp.ofLp u).1 P.val) i := by
    have h := actual_localized_boundary_ambient_ae m
      (D.carrier : Set (Space (m+1)))
      (sourceBoundaryHNRawBase D A N u : Space (m+1)→ℝ)
      (sourceBoundaryHNRawBase D A N u) Filter.EventuallyEq.rfl i
    rw [←boundaryLocalizedCoordinate_eq_native D A] at h
    exact h
  have hBase (i : Fin A.N) :
      (sourceBoundaryHNWholeBase m N (sourceBoundaryHNRawJet D A N i u) : Space m→ℝ)
        =ᵐ[volume] ((WithLp.ofLp u).2 i (jetBaseIndex m N) : Space m→ℝ) :=
    wholeSpaceL2Equiv_ae _
  constructor
  · intro h
    apply (sourceBoundaryHNRawSubmodule_mem_iff D A N u).mpr
    intro i
    refine ⟨(isHkJet_iff_native _).mp (h i).1,?_⟩
    apply Lp.ext
    exact (hLoc i).trans ((h i).2.symm.trans (hBase i).symm)
  · intro h
    have hs := (sourceBoundaryHNRawSubmodule_mem_iff D A N u).mp h
    intro i
    refine ⟨(isHkJet_iff_native _).mpr (hs i).1,?_⟩
    have hb := hBase i
    rw [←(hs i).2] at hb
    exact hb.symm.trans (hLoc i)

theorem boundaryHNSubmodule_eq_source_graph {m : ℕ}
    (D : SmoothBoundedDomain (m+1)) (A : SmoothBoundaryAtlas D) (N : ℕ) :
    boundaryHNSubmodule D A N=sourceBoundaryHNRawSubmodule D A N := by
  have hSet : {u | IsBoundaryHNJet D A N u}=
      (sourceBoundaryHNRawSubmodule D A N : Set (BoundaryHNRaw D A N)) :=
    Set.ext (fun u => isBoundaryHNJet_iff_source_graph D A N u)
  unfold boundaryHNSubmodule
  rw [hSet,Submodule.span_eq]
  exact (sourceBoundaryHNRawSubmodule_isClosed D A N).submodule_topologicalClosure_eq

theorem boundaryHN_full_weak_jet_carrier {m : ℕ}
    (D : SmoothBoundedDomain (m+1)) (A : SmoothBoundaryAtlas D) (N : ℕ)
    (u : BoundaryHNRaw D A N) :
    u∈boundaryHNSubmodule D A N ↔ IsBoundaryHNJet D A N u := by
  rw [boundaryHNSubmodule_eq_source_graph]
  exact (isBoundaryHNJet_iff_source_graph D A N u).symm

instance boundaryHNComplete {m : ℕ}
    (D : SmoothBoundedDomain (m+1)) (A : SmoothBoundaryAtlas D) (N : ℕ) :
    CompleteSpace (BoundaryHN D A N) := by
  have hClosed : IsClosed (boundaryHNSubmodule D A N : Set (BoundaryHNRaw D A N)) := by
    rw [boundaryHNSubmodule_eq_source_graph]
    exact sourceBoundaryHNRawSubmodule_isClosed D A N
  exact hClosed.isComplete.completeSpace_coe

end PalomarPaper
end
