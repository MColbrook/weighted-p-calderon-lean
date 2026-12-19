module
public import FullPaperBoundaryAtlasSourceBridge
public import FullPaperNormalJetPrimitiveSourceBridge
public import ActualNormalDNAtlas
/-! A genuine pure globally smooth atlas contains the prescribed first-normal
chart. A zero new cutoff keeps the ENTIRE old partition and frontier cover.
No unrelated C1 charts are silently promoted to smooth charts. Codex AI;
the attributed checked finite chart append construction is retained. -/
@[expose] public noncomputable section
namespace PalomarPaper
open Set Metric SobolevSpace
open WeightedCalderon.GreenSource
open SobolevSpace.Boundary.Geometry.SurfaceMeasure
open scoped ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance : Fact (0 < m+1) := ⟨by omega⟩

theorem exists_pure_smooth_atlas_for_first_normal_chart
    (D : SmoothBoundedDomain (m+1))
    (E : OpenPartialHomeomorph (Space (m+1)) (Space (m+1)))
    (hE : ContDiff ℝ ∞ E) (hEi : ContDiff ℝ ∞ E.symm)
    (hBs : Bornology.IsBounded E.source)
    (hSide : ∀ z∈E.source,E z∈(D.carrier : Set (Space (m+1))) ↔ 0<z 0) :
    let F := E.symm.trans (physicalNormalFirstToLast m).toHomeomorph.toOpenPartialHomeomorph;
    ∃ (A : SmoothBoundaryAtlas D) (i : Fin A.N),
      A.chart i=F ∧ (A.chart i).source=E.target ∧
      (∀ y : Space m,(A.chart i).symm (boundaryFlatEmbedding y)=E (normalJoin (y,(0 : ℝ)))) ∧
      {y : Space m | boundaryFlatEmbedding y∈(A.chart i).target}=
        {y : Space m | normalJoin (y,(0 : ℝ))∈E.source} := by
  let R := physicalNormalFirstToLast m
  let F := E.symm.trans R.toHomeomorph.toOpenPartialHomeomorph
  have hF : ContDiff ℝ ∞ F := R.contDiff.comp hEi
  have hFi : ContDiff ℝ ∞ F.symm := hE.comp R.symm.contDiff
  have hFB : Bornology.IsBounded F.target := by
    apply (hBs.isCompact_closure.image R.continuous).isBounded.subset
    intro z hz
    change z∈univ ∧ R.symm z∈E.source at hz
    exact ⟨R.symm z,subset_closure hz.2,R.apply_symm_apply z⟩
  have hFSide : ∀ x∈F.source,
      x∈(D.carrier : Set (Space (m+1))) ↔ 0<F x (Fin.last m) := by
    intro x hx
    have hxT : x∈E.target := hx.1
    have h := hSide (E.symm x) (E.map_target hxT)
    have hh : x∈(D.carrier : Set (Space (m+1))) ↔ 0<E.symm x 0 := by
      simpa only [E.right_inv hxT] using h
    change x∈(D.carrier : Set (Space (m+1))) ↔ 0<(R (E.symm x)) (Fin.last m)
    rw [physicalNormalFirstToLast_height]
    exact hh
  let A0 := sourceSmoothBoundaryAtlas D
  let charts : Fin (A0.N+1)→OpenPartialHomeomorph (Space (m+1)) (Space (m+1)) := Fin.lastCases F A0.chart
  let cuts : Fin (A0.N+1)→SmoothTest (⊤ : TopologicalSpace.Opens (Space (m+1))) :=
    Fin.lastCases 0 A0.boundaryCutoff
  let A : SmoothBoundaryAtlas D := {
    N := A0.N+1
    chart := charts
    smooth := by
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa only [charts,Fin.lastCases_last] using hF
      · simpa only [charts,Fin.lastCases_castSucc] using A0.smooth j
    inverse_smooth := by
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa only [charts,Fin.lastCases_last] using hFi
      · simpa only [charts,Fin.lastCases_castSucc] using A0.inverse_smooth j
    side := by
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa only [charts,Fin.lastCases_last] using hFSide
      · simpa only [charts,Fin.lastCases_castSucc] using A0.side j
    target_bounded := by
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa only [charts,Fin.lastCases_last] using hFB
      · simpa only [charts,Fin.lastCases_castSucc] using A0.target_bounded j
    interiorCutoff := A0.interiorCutoff
    interior_support := A0.interior_support
    boundaryCutoff := cuts
    boundary_support := by
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [charts,cuts]
      · simpa only [charts,cuts,Fin.lastCases_castSucc] using A0.boundary_support j
    partition := by
      intro x hx
      rw [Fin.sum_univ_castSucc]
      have hz : (cuts (Fin.last A0.N)).toFun x=0 := by simp [cuts]
      rw [hz,add_zero]
      simpa only [cuts,Fin.lastCases_castSucc] using A0.partition x hx
    cover := by
      intro x hx
      obtain ⟨i,hi⟩ := A0.cover x hx
      exact ⟨i.castSucc,by simpa only [charts,Fin.lastCases_castSucc] using hi⟩ }
  have hChart : A.chart (Fin.last A0.N)=F := by
    change Fin.lastCases F A0.chart (Fin.last A0.N)=F
    exact Fin.lastCases_last
  refine ⟨A,Fin.last A0.N,hChart,?_,?_,?_⟩
  · rw [hChart]
    ext x
    change (x∈E.target ∧ E.symm x∈univ) ↔ x∈E.target
    simp
  · intro y
    rw [hChart,boundaryFlatEmbedding_eq_native,normalJoin_eq_source]
    change E (R.symm (flatEmbedding y))=E (CalderonPatch.BoundaryLayer.signedLayerCoordinates (y,(0 : ℝ)))
    rw [←physicalNormalFirstToLast_face m y,R.symm_apply_apply]
  · ext y
    change boundaryFlatEmbedding y∈(A.chart (Fin.last A0.N)).target ↔ normalJoin (y,0)∈E.source
    rw [hChart,boundaryFlatEmbedding_eq_native,normalJoin_eq_source]
    change (flatEmbedding y∈univ ∧ R.symm (flatEmbedding y)∈E.source) ↔
      CalderonPatch.BoundaryLayer.signedLayerCoordinates (y,(0 : ℝ))∈E.source
    rw [←physicalNormalFirstToLast_face m y,R.symm_apply_apply]
    simp only [mem_univ,true_and]

end PalomarPaper
