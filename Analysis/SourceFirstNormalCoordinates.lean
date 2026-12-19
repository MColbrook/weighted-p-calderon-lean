module
public import PhysicalLayerMetric

/-! One actual source atlas constructs FIRST-normal physical charts for
all smooth SPD metrics. The source last-normal construction is composed
with the explicitly proved finite coordinate map. All smoothness, metric
blocks, physical side/point and the exact signed-layer boundary face are
DERIVED. No normal-chart, isometry or desired coefficient certificate is
an input. New Codex AI assembly, retaining the
attributed actual atlas/geodesic and finite metric-pullback foundations. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set SobolevSpace SobolevSpace.Trace.C1
open WeightedCalderon.WeakProblem
open SobolevSpace.Boundary.Geometry.SurfaceMeasure
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance sourceFirstNormalDim : NeZero (m+1) := ⟨by omega⟩

theorem exists_source_first_normal_coordinates (D : SmoothBoundedDomain (m+1)) :
    ∃ (B : Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set (Space (m+1))))
      (he : ∀ i,ContDiff ℝ ∞ (fun x => (B.chart i) x))
      (hs : ∀ i,ContDiff ℝ ∞ (fun x => (B.chart i).symm x)),
      (∀ P∈frontier (D.carrier : Set (Space (m+1))),∃ i : Fin B.N,P∈(B.chart i).source) ∧
      ∀ (i : Fin B.N) (P : Space (m+1)),P∈(B.chart i).source →
        P∈frontier (D.carrier : Set (Space (m+1))) →
        ∀ (g : CalderonN.MetricField (m+1)),CalderonN.SmoothMetric univ g →
        ∃ Ψ : OpenPartialHomeomorph (Space (m+1)) (Space (m+1)),
          (physicalNormalFirstToLast m).symm ((B.chart i) P)∈Ψ.source ∧
          Ψ ((physicalNormalFirstToLast m).symm ((B.chart i) P))=P ∧ P∈Ψ.target ∧
          Ψ.target ⊆ (B.chart i).source ∧
          ContDiffOn ℝ ∞ Ψ Ψ.source ∧ ContDiffOn ℝ ∞ Ψ.symm Ψ.target ∧
          CalderonN.SmoothMetric Ψ.source (CalderonN.pullbackMetric g Ψ) ∧
          CalderonPatch.HasNormalMetricBlock (0 : Fin (m+1)) (CalderonN.pullbackMetric g Ψ) Ψ.source ∧
          (∀ x∈Ψ.source,Ψ x∈(D.carrier : Set (Space (m+1))) ↔ 0<x 0) ∧
          ∀ y : Space m,CalderonPatch.BoundaryLayer.signedLayerCoordinates (y,0)∈Ψ.source →
            Ψ (CalderonPatch.BoundaryLayer.signedLayerCoordinates (y,0))=
              (B.chart i).symm (flatEmbedding y) := by
  obtain ⟨B,he,hs,hcover,hcoords⟩ := exists_source_physical_normal_coordinates D
  refine ⟨B,he,hs,hcover,?_⟩
  intro i P hPs hPb g hg
  obtain ⟨Φ,hq,hΦP,hPT,hT,hΦ,hΦi,hG,hN,hside,hface⟩ := hcoords i P hPs hPb g hg
  let R := physicalNormalFirstToLast m
  let Ψ := R.toHomeomorph.toOpenPartialHomeomorph.trans Φ
  have hS : Ψ.source=R ⁻¹' Φ.source := by
    ext x
    change (x∈univ ∧ R x∈Φ.source) ↔ R x∈Φ.source
    simp
  have hTar : Ψ.target=Φ.target := by
    ext x
    change (x∈Φ.target ∧ Φ.symm x∈univ) ↔ x∈Φ.target
    simp
  have hqΨ : R.symm ((B.chart i) P)∈Ψ.source := by
    rw [hS]
    change R (R.symm ((B.chart i) P))∈Φ.source
    simpa only [R.apply_symm_apply] using hq
  have hΨP : Ψ (R.symm ((B.chart i) P))=P := by
    change Φ (R (R.symm ((B.chart i) P)))=P
    rw [R.apply_symm_apply]
    exact hΦP
  have hΨT : Ψ.target ⊆ (B.chart i).source := by rw [hTar];exact hT
  have hΨ : ContDiffOn ℝ ∞ Ψ Ψ.source := by
    change ContDiffOn ℝ ∞ (fun x => Φ (R x)) Ψ.source
    apply hΦ.comp R.contDiff.contDiffOn
    intro x hx
    simpa only [hS,Set.mem_preimage] using hx
  have hΨi : ContDiffOn ℝ ∞ Ψ.symm Ψ.target := by
    change ContDiffOn ℝ ∞ (fun x => R.symm (Φ.symm x)) Ψ.target
    rw [hTar]
    exact R.symm.contDiff.comp_contDiffOn hΦi
  have hEq : EqOn (CalderonN.pullbackMetric g Ψ)
      (CalderonN.pullbackMetric (CalderonN.pullbackMetric g Φ) R) Ψ.source := by
    intro x hx
    have hxΦ : R x∈Φ.source := by simpa only [hS,Set.mem_preimage] using hx
    change CalderonN.pullbackMetric g (Φ ∘ R) x=_
    exact metric_pullback_comp_point g Φ R x
      ((hΦ.contDiffAt (Φ.open_source.mem_nhds hxΦ)).differentiableAt (by simp))
      R.hasFDerivAt.differentiableAt
  have hNested : CalderonN.SmoothMetric Ψ.source
      (CalderonN.pullbackMetric (CalderonN.pullbackMetric g Φ) R) := by
    simpa only [hS,Set.mem_preimage] using smoothMetric_physicalNormalFirstToLast hG
  have hActual : CalderonN.SmoothMetric Ψ.source (CalderonN.pullbackMetric g Ψ) := by
    refine ⟨fun j k => (hNested.1 j k).congr (fun x hx => ?_),fun x hx => ?_⟩
    · exact congrFun (congrFun (hEq hx) j) k
    · rw [hEq hx]
      exact hNested.2 x hx
  have hNorm : CalderonPatch.HasNormalMetricBlock (0 : Fin (m+1))
      (CalderonN.pullbackMetric g Ψ) Ψ.source := by
    intro x hx j
    rw [hEq hx]
    exact normalMetricBlock_first_of_physical_last hN x (by simpa only [hS,Set.mem_preimage] using hx) j
  refine ⟨Ψ,hqΨ,hΨP,?_,hΨT,hΨ,hΨi,hActual,hNorm,?_,?_⟩
  · simpa only [hTar] using hPT
  · intro x hx
    change Φ (R x)∈(D.carrier : Set (Space (m+1))) ↔ 0<x 0
    simpa only [R,physicalNormalFirstToLast_height] using
      hside (R x) (by simpa only [hS,Set.mem_preimage] using hx)
  · intro y hy
    let z := CalderonPatch.BoundaryLayer.signedLayerCoordinates (y,(0 : ℝ))
    have hz : R z∈Φ.source := by simpa only [hS,Set.mem_preimage,z] using hy
    have hz0 : R z (Fin.last m)=0 := by
      rw [physicalNormalFirstToLast_height]
      exact CalderonPatch.BoundaryLayer.signedLayerCoordinates_height (y,0)
    change Φ (R z)=(B.chart i).symm (flatEmbedding y)
    exact (hface ⟨hz,hz0⟩).trans
      (congrArg (fun x => (B.chart i).symm x) (physicalNormalFirstToLast_face m y))

end WeightedCalderon.GreenSource
