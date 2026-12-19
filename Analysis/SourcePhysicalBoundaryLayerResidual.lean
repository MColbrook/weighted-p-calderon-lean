module
public import PhysicalBoundaryLayerResidual

/-! Source-only realization of the finite boundary-layer metric residual.
ONE genuine source atlas is chosen before every smooth SPD metric. For each
actual boundary point/chart, the physical first-normal diffeomorphism,
nonempty face neighborhood, compact collar cutoff and every finite-wave
residual constant are CONSTRUCTED. No normal chart, coefficient Taylor
budget, profile solver, boundary jet or desired PDE estimate is an input.
Scope is the true coordinate metric Laplacian; physical conductivity
forcing/energy asymptotics and raw DN/metric-jet initialization are separate.
New Codex AI assembly retaining the attributed
source normal coordinates and pinned OpenAICalderon profile/residual proof. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set SobolevSpace SobolevSpace.Trace.C1
open WeightedCalderon.WeakProblem
open SobolevSpace.Boundary.Geometry.SurfaceMeasure
open CalderonPatch.BoundaryLayer
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance sourcePhysicalLayerDim : NeZero (m+1) := ⟨by omega⟩

theorem exists_source_physical_boundary_layer_residual (D : SmoothBoundedDomain (m+1)) :
    ∃ (B : Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set (Space (m+1))))
      (he : ∀ i,ContDiff ℝ ∞ (fun x => (B.chart i) x))
      (hs : ∀ i,ContDiff ℝ ∞ (fun x => (B.chart i).symm x)),
      (∀ P∈frontier (D.carrier : Set (Space (m+1))),∃ i : Fin B.N,P∈(B.chart i).source) ∧
      ∀ (i : Fin B.N) (P : Space (m+1)),P∈(B.chart i).source →
        P∈frontier (D.carrier : Set (Space (m+1))) →
        ∀ (g : CalderonN.MetricField (m+1)),CalderonN.SmoothMetric univ g →
        ∃ (Ψ : OpenPartialHomeomorph (Space (m+1)) (Space (m+1)))
          (hG : CalderonN.SmoothMetric Ψ.source (CalderonN.pullbackMetric g Ψ)),
          (physicalNormalFirstToLast m).symm ((B.chart i) P)∈Ψ.source ∧
          Ψ ((physicalNormalFirstToLast m).symm ((B.chart i) P))=P ∧ P∈Ψ.target ∧
          Ψ.target ⊆ (B.chart i).source ∧
          ContDiffOn ℝ ∞ Ψ Ψ.source ∧ ContDiffOn ℝ ∞ Ψ.symm Ψ.target ∧
          CalderonPatch.HasNormalMetricBlock (0 : Fin (m+1)) (CalderonN.pullbackMetric g Ψ) Ψ.source ∧
          (∀ x∈Ψ.source,Ψ x∈(D.carrier : Set (Space (m+1))) ↔ 0<x 0) ∧
          (∀ y : Space m,signedLayerCoordinates (y,0)∈Ψ.source →
            Ψ (signedLayerCoordinates (y,0))=(B.chart i).symm (flatEmbedding y)) ∧
          let U : Set (Space m) := (fun y => signedLayerCoordinates (y,(0 : ℝ))) ⁻¹' Ψ.source
          flatProjection ((B.chart i) P)∈U ∧
          ∀ (K : Set (Space m)),IsCompact K → K ⊆ U →
            ∃ η : ContDiffBump (0 : ℝ),
              K ×ˢ Icc (-η.rOut) η.rOut ⊆ signedLayerCoordinates ⁻¹' Ψ.source ∧
              ∀ (ξ : Fin m → ℝ) (hξ : ξ≠0) (a : Space m → ℂ),
                ContDiffOn ℝ ∞ a U → (∀ y∉K,a y=0) → ∀ M : ℕ,
                let hFace : MapsTo (fun y : Space m => signedLayerCoordinates (y,(0 : ℝ))) U Ψ.source :=
                  fun _ hy => hy
                let Cfs := boundaryLayerCoefficientsOfMetric Ψ.open_source
                  (CalderonN.pullbackMetric g Ψ) hG hFace ξ hξ
                ∃ C : ℝ,0≤C ∧ ∀ y∈K,∀ t∈Icc 0 η.rOut,∀ h : ℝ,0<h → h≤1 →
                  let z := signedLayerCoordinates (y,t)
                  let V := Cfs.finiteWave a η M h
                  ‖(h : ℂ)^2 * (⟨-CalderonN.laplace (CalderonN.pullbackMetric g Ψ)
                    (Complex.reCLM ∘ V ∘ signedLayerCoordinates.symm) z,
                    -CalderonN.laplace (CalderonN.pullbackMetric g Ψ)
                    (Complex.imCLM ∘ V ∘ signedLayerCoordinates.symm) z⟩ : ℂ)‖ ≤ C*h^(M+1) := by
  letI : Fact (0 < m+1) := ⟨by omega⟩
  obtain ⟨B,he,hs,hcover,hcoords⟩ := exists_source_first_normal_coordinates D
  refine ⟨B,he,hs,hcover,?_⟩
  intro i P hPs hPb g hg
  obtain ⟨Ψ,hq,hP,hPT,hT,hΨ,hΨi,hG,hN,hside,hface⟩ := hcoords i P hPs hPb g hg
  refine ⟨Ψ,hG,hq,hP,hPT,hT,hΨ,hΨi,hN,hside,hface,?_⟩
  have hB0 : (B.chart i) P (Fin.last m)=0 := by
    simpa [PDE.Common.lastIndex,Fin.last] using (chartLastCoordinate_eq_zero_iff i hPs).2 hPb
  have hcenter : signedLayerCoordinates (flatProjection ((B.chart i) P),(0 : ℝ))=
      (physicalNormalFirstToLast m).symm ((B.chart i) P) := by
    apply (physicalNormalFirstToLast m).injective
    rw [physicalNormalFirstToLast_face,(physicalNormalFirstToLast m).apply_symm_apply,
      flatEmbedding_flatProjection_of_last_eq_zero hB0]
  dsimp only
  refine ⟨?_,?_⟩
  · change signedLayerCoordinates (flatProjection ((B.chart i) P),(0 : ℝ))∈Ψ.source
    rw [hcenter]
    exact hq
  · exact exists_physical_normal_layer_residual_family Ψ.open_source
      (CalderonN.pullbackMetric g Ψ) hG hN

end WeightedCalderon.GreenSource
