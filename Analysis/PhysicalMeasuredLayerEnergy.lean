module
public import PhysicalLayerFractionalTrace
public import MatrixBoundaryFormCoercivityIndependence

/-! Literal measured physical boundary energy of the genuine finite layer.
Both real component traces are identified in the actual physical H1/2
space with the same source-atlas chart waves. This is an identity for
the constructed physical matrix DN form, for every valid coercivity
witness; no PatchEnergyEqual, native-manifold DN identification or
trace-equality certificate is inserted. Geometric/finite-trial inputs
are explicit here and are discharged by the source factory separately.
New Codex AI, retaining actual physical trace,
compact lift, matrix source and finite-layer attribution. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace SobolevSpace.Trace.C1
open WeightedCalderon.WeakProblem WeightedCalderon.ConductivityMetric
open SobolevSpace.Boundary.Geometry.SurfaceMeasure
open CalderonPatch.BoundaryLayer
open scoped ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}

theorem physicalComplexMatrixDN_finite_layer_eq_chart_wave_energy
    (D : SmoothBoundedDomain (m+1))
    (B : Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set (Space (m+1))))
    (i : Fin B.N) (he : ContDiff ℝ ∞ (fun x => (B.chart i) x))
    (A : CalderonN.MetricField (m+1)) (hA : CalderonN.SmoothMetric univ A) {α : ℝ}
    (hEll : AEUniformlyElliptic (w1MatrixBase (globalSmoothTensorGraph D A hA 1)) α)
    (Ψ : OpenPartialHomeomorph (Space (m+1)) (Space (m+1)))
    (hT : Ψ.target ⊆ (B.chart i).source)
    (hside : ∀ z∈Ψ.source,Ψ z∈(D.carrier : Set (Space (m+1))) ↔ 0 < z 0)
    (hface : ∀ y : Space m,signedLayerCoordinates (y,(0 : ℝ))∈Ψ.source →
      Ψ (signedLayerCoordinates (y,(0 : ℝ)))=(B.chart i).symm (flatEmbedding y))
    {U : Set (Space m)} {ξ : Fin m → ℝ} (Cfs : BoundaryLayerCoefficients ξ U)
    (K : Set (Space m)) (hKs : ∀ y∈K,signedLayerCoordinates (y,(0 : ℝ))∈Ψ.source)
    (hKp : K ⊆ @chartBoundaryParameterDomain m (D.carrier : Set (Space (m+1))) B i)
    (a : Space m → ℂ) (ha : ContDiff ℝ ∞ a) (ha0 : ∀ y∉K,a y=0)
    (ρ : 𝓓((⊤ : Opens (Space (m+1))),ℝ)) (hρ : tsupport ρ.toFun ⊆ (B.chart i).source)
    (hamp : @physicalChartWaveAmplitude m (D.carrier : Set (Space (m+1))) B i ρ.toFun a=a)
    (η : ContDiffBump (0 : ℝ)) (M : ℕ) (h : ℝ)
    (φ : 𝓓((⊤ : Opens (Space (m+1))),ℂ))
    (hφ : φ.toFun=physicalChartZeroExtension Ψ (Cfs.finiteWave a η M h ∘ signedLayerCoordinates.symm)) :
    let Q := matrixPhysicalBoundaryForm D (w1MatrixBase (globalSmoothTensorGraph D A hA 1)) hEll
    let r := physicalChartWaveDatum D B i he ρ a ha (WithLp.toLp 2 ξ) h Complex.reCLM
    let s := physicalChartWaveDatum D B i he ρ a ha (WithLp.toLp 2 ξ) h Complex.imCLM
    physicalComplexMatrixDN D A hA hEll φ = Q r r + Q s s := by
  have hr := physical_finite_layer_fractionalTrace_eq_chart_waveDatum D B i he Ψ hT hside hface
    Cfs K hKs hKp a ha ha0 ρ hρ hamp η M h φ hφ Complex.reCLM
  have hi := physical_finite_layer_fractionalTrace_eq_chart_waveDatum D B i he Ψ hT hside hface
    Cfs K hKs hKp a ha ha0 ρ hρ hamp η M h φ hφ Complex.imCLM
  dsimp only [physicalComplexMatrixDN]
  rw [hr,hi]

end WeightedCalderon.GreenSource
