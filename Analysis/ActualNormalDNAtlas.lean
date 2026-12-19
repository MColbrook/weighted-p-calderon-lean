module
public import SmoothTotalNormalMetricChart
public import AppendSmoothSideChartAtlas
public import PhysicalChartSurfaceIntegral

/-! A genuine operational boundary atlas contains the ACTUAL normal chart
used by the comparison DN symbol. The first/last finite coordinate map is
proved, and the boundary parametrization and its true parameter domain agree
EXACTLY with E(signedLayerCoordinates(y,0)). This gives the pinned physical
area theorem without a supplied surface-density/atlas certificate.
Codex AI; accepted generic chart append and actual
finite coordinate proofs by the separate boundary/geometry agents reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set CalderonN CalderonPatch CalderonPatch.BoundaryLayer SobolevSpace
open WeightedCalderon.WeakProblem
open SobolevSpace.Trace.C1 SobolevSpace.Boundary.Geometry.SurfaceMeasure
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}
local instance : Fact (0<n+1) := ⟨by omega⟩

theorem exists_actual_boundary_atlas_for_first_normal_DN_chart
    (D : SmoothBoundedDomain (n+1))
    (E : OpenPartialHomeomorph (X (n+1)) (X (n+1)))
    (hE : ContDiff ℝ ∞ E) (hEi : ContDiff ℝ ∞ E.symm)
    (hBs : Bornology.IsBounded E.source)
    (hSide : ∀ z∈E.source,E z∈(D.carrier : Set (X (n+1))) ↔ 0<z 0) :
    let F := E.symm.trans (physicalNormalFirstToLast n).toHomeomorph.toOpenPartialHomeomorph
    ∃ (B : Boundary.C1ExtensionAtlas (n+1) (D.carrier : Set (Space (n+1))))
      (j : Fin B.N),
      B.chart j=F ∧
      letI : Boundary.C1ExtensionAtlas (n+1) (D.carrier : Set (Space (n+1))) := B
      ContDiff ℝ ∞ (B.chart j) ∧ ContDiff ℝ ∞ (B.chart j).symm ∧
      (∀ y : Space n,chartBoundaryParametrization (m := n) (Ω := D.carrier) j y=
        E (signedLayerCoordinates (y,(0:ℝ)))) ∧
      chartBoundaryParameterDomain (m := n) (Ω := D.carrier) j=
        {y | signedLayerCoordinates (y,(0:ℝ))∈E.source} := by
  dsimp only
  let R := physicalNormalFirstToLast n
  let F := E.symm.trans R.toHomeomorph.toOpenPartialHomeomorph
  have hF : ContDiff ℝ ∞ F := R.contDiff.comp hEi
  have hFi : ContDiff ℝ ∞ F.symm := hE.comp R.symm.contDiff
  have hFB : Bornology.IsBounded F.target := by
    apply (hBs.isCompact_closure.image R.continuous).isBounded.subset
    intro z hz
    change z∈Set.univ ∧ R.symm z∈E.source at hz
    exact ⟨R.symm z,subset_closure hz.2,R.apply_symm_apply z⟩
  have hFSide : ∀ x∈F.source,x∈(D.carrier : Set (X (n+1))) ↔ F x∈HalfSpace.upper (n+1) := by
    intro x hx
    have hxT : x∈E.target := hx.1
    have h := hSide (E.symm x) (E.map_target hxT)
    have hh : x∈(D.carrier : Set (X (n+1))) ↔ 0<E.symm x 0 := by
      simpa only [E.right_inv hxT] using h
    change x∈(D.carrier : Set (X (n+1))) ↔ 0<(R (E.symm x)) (PDE.Common.lastIndex (n := n+1))
    have hlast : PDE.Common.lastIndex (n := n+1)=Fin.last n := by
      apply Fin.ext
      simp [PDE.Common.lastIndex,Fin.last]
    rw [hlast,physicalNormalFirstToLast_height]
    exact hh
  obtain ⟨B,j,ι,_hN,hChart,_hCut,_hInterior,_hOld⟩ :=
    WeightedCalderon.CriticalRegularity.exists_actual_atlas_with_appended_smooth_side_chart
      D.geometricAtlas F hF hFi hFSide hFB
  refine ⟨B,j,hChart,?_⟩
  letI : Boundary.C1ExtensionAtlas (n+1) (D.carrier : Set (Space (n+1))) := B
  refine ⟨?_,?_,?_,?_⟩
  · rw [hChart]
    exact hF
  · rw [hChart]
    exact hFi
  · intro y
    change (B.chart j).symm (flatEmbedding y)=E (signedLayerCoordinates (y,(0:ℝ)))
    rw [hChart]
    change E (R.symm (flatEmbedding y))=E (signedLayerCoordinates (y,(0:ℝ)))
    rw [←physicalNormalFirstToLast_face n y,R.symm_apply_apply]
  · ext y
    change flatEmbedding y∈(B.chart j).target ↔ signedLayerCoordinates (y,(0:ℝ))∈E.source
    rw [hChart]
    change (flatEmbedding y∈Set.univ ∧ R.symm (flatEmbedding y)∈E.source) ↔
      signedLayerCoordinates (y,(0:ℝ))∈E.source
    rw [←physicalNormalFirstToLast_face n y,R.symm_apply_apply]
    simp only [mem_univ,true_and]

end WeightedCalderon.GreenSource
