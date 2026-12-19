module
public import PhysicalFiniteLayerResidual

/-! Source-only compact ambient physical layer trials with a true GLOBAL
metric residual. A genuine smooth finite atlas, physical first-normal
chart/inverse, nonempty face neighborhood and compact tube/cutoff are
constructed before the finite-wave family. No normal chart, H1 readout,
ambient extension, profile/Taylor/jet or residual estimate certificate is
an input. This is metric Laplacian residual and exact trace realization;
conductivity forcing/L2/energy/metric-jet and raw DN conclusions remain
separate. New Codex AI; all prior attributions apply. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set TopologicalSpace SobolevSpace SobolevSpace.Trace.C1
open WeightedCalderon.WeakProblem
open SobolevSpace.Boundary.Geometry.SurfaceMeasure
open CalderonPatch.BoundaryLayer
open scoped ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance sourcePhysicalTrialDim : NeZero (m+1) := ⟨by omega⟩

theorem exists_source_physical_layer_trials (D : SmoothBoundedDomain (m+1)) :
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
          (∀ x∈Ψ.source,Ψ x∈(D.carrier : Set (Space (m+1))) ↔ 0 < x 0) ∧
          (∀ y : Space m,signedLayerCoordinates (y,0)∈Ψ.source →
            Ψ (signedLayerCoordinates (y,0))=(B.chart i).symm (flatEmbedding y)) ∧
          let U : Set (Space m) := (fun y => signedLayerCoordinates (y,(0 : ℝ))) ⁻¹' Ψ.source
          flatProjection ((B.chart i) P)∈U ∧
          ∀ (K : Set (Space m)),IsCompact K → K⊆U →
            ∃ η : ContDiffBump (0 : ℝ),
              K ×ˢ Icc (-η.rOut) η.rOut ⊆ signedLayerCoordinates ⁻¹' Ψ.source ∧
              ∀ (ξ : Fin m → ℝ) (hξ : ξ≠0) (a : Space m → ℂ),
                ContDiffOn ℝ ∞ a U → (∀ y∉K,a y=0) → ∀ M : ℕ,
                let hFace : MapsTo (fun y : Space m => signedLayerCoordinates (y,(0 : ℝ))) U Ψ.source :=
                  fun _ hy => hy
                let Cfs := boundaryLayerCoefficientsOfMetric Ψ.open_source
                  (CalderonN.pullbackMetric g Ψ) hG hFace ξ hξ
                ∃ C : ℝ,0≤C ∧ ∀ h : ℝ,0 < h → h≤1 →
                  ∃ φ : 𝓓((⊤ : Opens (Space (m+1))),ℂ),
                    φ.toFun=physicalChartZeroExtension Ψ (Cfs.finiteWave a η M h ∘ signedLayerCoordinates.symm) ∧
                    tsupport φ.toFun ⊆ Ψ '' (signedLayerCoordinates '' (K ×ˢ Icc (-η.rOut) η.rOut)) ∧
                    (∀ z∈Ψ.source,φ.toFun (Ψ z)=Cfs.finiteWave a η M h (signedLayerCoordinates.symm z)) ∧
                    (∀ y : Space m,signedLayerCoordinates (y,0)∈Ψ.source →
                      φ.toFun (Ψ (signedLayerCoordinates (y,0)))=tangentialWave ξ h y*a y) ∧
                    ∀ x∈(D.carrier : Set (Space (m+1))),‖(h : ℂ)^2 *
                      (⟨-CalderonN.laplace g (physicalComplexTrialComponent φ Complex.reCLM).toFun x,
                        -CalderonN.laplace g (physicalComplexTrialComponent φ Complex.imCLM).toFun x⟩ : ℂ)‖ ≤ C*h^(M+1) := by
  letI : Fact (0 < m+1) := ⟨by omega⟩
  obtain ⟨B,he,hs,hcover,hcoords⟩ := exists_source_first_normal_coordinates D
  refine ⟨B,he,hs,hcover,?_⟩
  intro i P hPs hPb g hg
  obtain ⟨Ψ,hq,hP,hPT,hT,hΨ,hΨi,hG,hN,hside,hface⟩ := hcoords i P hPs hPb g hg
  refine ⟨Ψ,hG,hq,hP,hPT,hT,hΨ,hΨi,hside,hface,?_⟩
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
  · let U : Set (Space m) := (fun y => signedLayerCoordinates (y,(0 : ℝ))) ⁻¹' Ψ.source
    have hU : IsOpen U := Ψ.open_source.preimage
      (signedLayerCoordinates.continuous.comp (continuous_id.prodMk continuous_const))
    have hFace : MapsTo (fun y : Space m => signedLayerCoordinates (y,(0 : ℝ))) U Ψ.source :=
      fun _ hy => hy
    intro K hK hKU
    obtain ⟨η,hTube,_⟩ := exists_physical_signed_layer_collar_bump Ψ.open_source hK
      (fun y hy => hFace (hKU hy))
    refine ⟨η,hTube,?_⟩
    intro ξ hξ a ha ha0 M
    exact exists_physical_finite_layer_residual Ψ hΨ hΨi g hg hG hN hside
      hU hFace ξ hξ hK hKU a ha ha0 η hTube M

end WeightedCalderon.GreenSource
