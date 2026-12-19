module
public import SourcePhysicalMeasuredSymbol

/-! The actual physical measured expansion on ANY given genuine normal
box and top-compatible cutoff. This permits two real normal charts to
use one box chosen from their source intersection. Geometry/trace data
are explicit here; forcing, bounded values, actual inverse and energy
expansion are proved rather than supplied. The source-only single-chart
factory is separately proved, and the paired source constructor can
discharge these geometric inputs. New Codex AI;
actual normal-profile/trace/matrix-source attribution retained. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace SobolevSpace.Trace.C1
open WeightedCalderon.WeakProblem WeightedCalderon.ConductivityMetric
open SobolevSpace.Boundary.Geometry.SurfaceMeasure CalderonPatch.BoundaryLayer
open scoped ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}

theorem exists_physical_fixed_chart_measured_face_expansion
    (D : SmoothBoundedDomain (m+1)) (hn : 2 < m+1)
    (B : Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set (Space (m+1))))
    (i : Fin B.N) (he : ContDiff ℝ ∞ (fun x => (B.chart i) x))
    (A : CalderonN.MetricField (m+1)) (hA : CalderonN.SmoothMetric univ A)
    (Ψ : OpenPartialHomeomorph (Space (m+1)) (Space (m+1)))
    (hT : Ψ.target⊆(B.chart i).source)
    (hΨ : ContDiffOn ℝ ∞ Ψ Ψ.source) (hΨi : ContDiffOn ℝ ∞ Ψ.symm Ψ.target)
    (hG : CalderonN.SmoothMetric Ψ.source (CalderonN.pullbackMetric (conductivityMetricField A) Ψ))
    (hN : CalderonPatch.HasNormalMetricBlock 0
      (CalderonN.pullbackMetric (conductivityMetricField A) Ψ) Ψ.source)
    (hside : ∀ z∈Ψ.source,Ψ z∈(D.carrier : Set (Space (m+1))) ↔ 0 < z 0)
    (hface : ∀ y : Space m,signedLayerCoordinates (y,0)∈Ψ.source →
      Ψ (signedLayerCoordinates (y,0))=(B.chart i).symm (flatEmbedding y))
    {U : Set (Space m)} (hU : IsOpen U)
    (hFace : MapsTo (fun y : Space m => signedLayerCoordinates (y,(0 : ℝ))) U Ψ.source)
    {l r : Fin (m+1) → ℝ} (hlr : l≤r) (hl0 : l 0=0)
    (hBox : MapsTo (WithLp.toLp 2) (Icc l r) Ψ.source)
    (hQU : MapsTo (WithLp.toLp 2) (Icc (l ∘ Fin.succAbove 0) (r ∘ Fin.succAbove 0)) U)
    {K : Set (Space m)} (hK : IsCompact K) (hKU : K⊆U)
    (hKp : K⊆@chartBoundaryParameterDomain m (D.carrier : Set (Space (m+1))) B i)
    (hKbox : ∀ y∈K,∀ j : Fin m,l j.succ<y j ∧ y j<r j.succ)
    (a : Space m → ℂ) (ha : ContDiff ℝ ∞ a) (ha0 : ∀ y∉K,a y=0)
    (ρ : 𝓓((⊤ : Opens (Space (m+1))),ℝ)) (hρ : tsupport ρ.toFun⊆(B.chart i).source)
    (hamp : @physicalChartWaveAmplitude m (D.carrier : Set (Space (m+1))) B i ρ.toFun a=a)
    (η : ContDiffBump (0 : ℝ)) (hTop : η.rOut<r 0)
    (hTube : K ×ˢ Icc (-η.rOut) η.rOut⊆signedLayerCoordinates ⁻¹' Ψ.source)
    (ξ : Fin m → ℝ) (hξ : ξ≠0) (M : ℕ) (hM : 0<M) :
    let Cfs := boundaryLayerCoefficientsOfMetric Ψ.open_source
      (CalderonN.pullbackMetric (conductivityMetricField A) Ψ) hG hFace ξ hξ
    ∃ C : ℝ,0≤C ∧ ∀ h : ℝ,0<h → h≤1 →
      ∀ {β : ℝ} (hEll : AEUniformlyElliptic (w1MatrixBase (globalSmoothTensorGraph D A hA 1)) β),
        let Q := matrixPhysicalBoundaryForm D (w1MatrixBase (globalSmoothTensorGraph D A hA 1)) hEll
        let ur := physicalChartWaveDatum D B i he ρ a ha (WithLp.toLp 2 ξ) h Complex.reCLM
        let ui := physicalChartWaveDatum D B i he ρ a ha (WithLp.toLp 2 ξ) h Complex.imCLM
        |h*(Q ur ur+Q ui ui)-
          ∑ j ∈ Finset.range (M+1),h^j*
            ∫ y in Icc (l ∘ Fin.succAbove 0) (r ∘ Fin.succAbove 0),
              faceEnergyCoefficient (CalderonN.pullbackMetric (conductivityMetricField A) Ψ)
                Cfs a j (WithLp.toLp 2 y)|≤C*h^M := by
  letI : Fact (0 < m+1) := ⟨by omega⟩
  let Cfs := boundaryLayerCoefficientsOfMetric Ψ.open_source
    (CalderonN.pullbackMetric (conductivityMetricField A) Ψ) hG hFace ξ hξ
  have hg := smoothMetric_conductivity A hA.1 hA.2
  have hFaceNormal : MapsTo CalderonPatch.normalFacePoint U Ψ.source := by
    simpa only [signedLayerCoordinates_face] using hFace
  obtain ⟨E,hE,hForcing⟩ := exists_matrix_metric_forcing_L2_residual_transfer D hn A hA
  obtain ⟨S,hS,hEstimate⟩ := exists_physicalComplexMatrixDN_scaled_Green_error D A hA
  obtain ⟨CR,hCR,hTrials⟩ := exists_physical_finite_layer_residual Ψ hΨ hΨi
    (conductivityMetricField A) hg hG hN hside hU hFace ξ hξ hK hKU a ha.contDiffOn ha0 η hTube M
  obtain ⟨C0,CB,hC0,hCB,hValues⟩ := exists_physical_finite_layer_value_bounds D Ψ hside
    hU Cfs hK hKU a ha.contDiffOn ha0 η M
  let CF := E*CR
  have hCF : 0≤CF := mul_nonneg hE hCR
  refine ⟨S*CF^2+2*CF*CB,by positivity,?_⟩
  intro h hh hh1 β hEll
  obtain ⟨φ,hφ,hSupp,hRead,_,hResidual⟩ := hTrials h hh hh1
  have hForce := hForcing φ CR hCR M hM h hh hResidual
  have hValue := hValues h hh hh1 φ hφ
  have hErr := hEstimate φ CF CB hCF hCB M hM h hh hh1 hForce.1 hForce.2 hValue.2.1 hValue.2.2 hEll
  have hSuppBox := physical_compact_layer_support_normal_box Ψ η hTop hKbox hTube φ hSupp
  have hPoly := physical_finite_layer_Green_face_polynomial D hn A hA Ψ hΨ hΨi hG hN hside
    hlr hl0 hBox hU hFaceNormal hQU Cfs hK.isClosed hKU a ha.contDiffOn ha0 η M hh.ne' φ hRead hSuppBox
  have hEq := physicalComplexMatrixDN_finite_layer_eq_chart_wave_energy D B i he A hA hEll
    Ψ hT hside hface Cfs K (fun y hy => hFace (hKU hy)) hKp a ha ha0 ρ hρ hamp η M h φ hφ
  rw [hEq,hPoly] at hErr
  exact hErr

end WeightedCalderon.GreenSource
