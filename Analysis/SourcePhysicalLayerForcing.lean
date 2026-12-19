module
public import PhysicalMatrixLayerResidualTransfer

/-! Source-only true canonical conductivity forcing of compact ambient layer
trials. The actual metric g(A), normal chart, finite profiles, density cap,
positive h-power cancellation and finite-measure L2 bounds are CONSTRUCTED.
No metric residual, chart, Taylor, forcing class or norm-budget certificate
is an input. Dimension n>2 and M>0 are explicit. These are forcing bounds,
not yet DN trial-energy asymptotics or boundary metric-jet determination.
New Codex AI; all preceding attributions retained. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set TopologicalSpace SobolevSpace SobolevSpace.Trace.C1
open WeightedCalderon.WeakProblem WeightedCalderon.ConductivityMetric
open SobolevSpace.Boundary.Geometry.SurfaceMeasure
open CalderonPatch.BoundaryLayer
open scoped ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance sourcePhysicalForcingDim : NeZero (m+1) := ⟨by omega⟩

theorem exists_source_physical_layer_forcing (D : SmoothBoundedDomain (m+1)) (hn : 2 < m+1) :
    ∃ (B : Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set (Space (m+1))))
      (he : ∀ i,ContDiff ℝ ∞ (fun x => (B.chart i) x))
      (hs : ∀ i,ContDiff ℝ ∞ (fun x => (B.chart i).symm x)),
      (∀ P∈frontier (D.carrier : Set (Space (m+1))),∃ i : Fin B.N,P∈(B.chart i).source) ∧
      ∀ (i : Fin B.N) (P : Space (m+1)),P∈(B.chart i).source →
        P∈frontier (D.carrier : Set (Space (m+1))) →
        ∀ (A : CalderonN.MetricField (m+1)) (hA : CalderonN.SmoothMetric univ A),
        ∃ (Ψ : OpenPartialHomeomorph (Space (m+1)) (Space (m+1)))
          (hG : CalderonN.SmoothMetric Ψ.source (CalderonN.pullbackMetric (conductivityMetricField A) Ψ)),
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
                ContDiffOn ℝ ∞ a U → (∀ y∉K,a y=0) → ∀ M : ℕ,0 < M →
                let hFace : MapsTo (fun y : Space m => signedLayerCoordinates (y,(0 : ℝ))) U Ψ.source :=
                  fun _ hy => hy
                let Cfs := boundaryLayerCoefficientsOfMetric Ψ.open_source
                  (CalderonN.pullbackMetric (conductivityMetricField A) Ψ) hG hFace ξ hξ
                ∃ C : ℝ,0≤C ∧ ∀ h : ℝ,0 < h → h≤1 →
                  ∃ φ : 𝓓((⊤ : Opens (Space (m+1))),ℂ),
                    φ.toFun=physicalChartZeroExtension Ψ (Cfs.finiteWave a η M h ∘ signedLayerCoordinates.symm) ∧
                    tsupport φ.toFun ⊆ Ψ '' (signedLayerCoordinates '' (K ×ˢ Icc (-η.rOut) η.rOut)) ∧
                    (∀ z∈Ψ.source,φ.toFun (Ψ z)=Cfs.finiteWave a η M h (signedLayerCoordinates.symm z)) ∧
                    (∀ y : Space m,signedLayerCoordinates (y,0)∈Ψ.source →
                      φ.toFun (Ψ (signedLayerCoordinates (y,0)))=tangentialWave ξ h y*a y) ∧
                    ‖matrixBoundaryForcingLp (D.carrier : Set (Space (m+1))) A hA
                      (physicalComplexTrialComponent φ Complex.reCLM)‖ ≤ C*h^(M-1) ∧
                    ‖matrixBoundaryForcingLp (D.carrier : Set (Space (m+1))) A hA
                      (physicalComplexTrialComponent φ Complex.imCLM)‖ ≤ C*h^(M-1) := by

  obtain ⟨B,he,hs,hcover,hcoords⟩ := exists_source_physical_layer_trials D
  refine ⟨B,he,hs,hcover,?_⟩
  intro i P hPs hPb A hA
  have hg := smoothMetric_conductivity A hA.1 hA.2
  obtain ⟨Ψ,hG,hq,hP,hPT,hT,hΨ,hΨi,hside,hface,hCenter,hFamily⟩ :=
    hcoords i P hPs hPb (conductivityMetricField A) hg
  obtain ⟨E,hE,hLift⟩ := exists_matrix_metric_forcing_L2_residual_transfer D hn A hA
  refine ⟨Ψ,hG,hq,hP,hPT,hT,hΨ,hΨi,hside,hface,?_⟩
  dsimp only
  refine ⟨hCenter,?_⟩
  intro K hK hKU
  obtain ⟨η,hTube,hTrials⟩ := hFamily K hK hKU
  refine ⟨η,hTube,?_⟩
  intro ξ hξ a ha ha0 M hM
  obtain ⟨C,hC,hFinite⟩ := hTrials ξ hξ a ha ha0 M
  refine ⟨E*C,mul_nonneg hE hC,?_⟩
  intro h hh hh1
  obtain ⟨φ,hφ,hSupp,hRead,hBoundary,hResidual⟩ := hFinite h hh hh1
  exact ⟨φ,hφ,hSupp,hRead,hBoundary,hLift φ C hC M hM h hh hResidual⟩

end WeightedCalderon.GreenSource
