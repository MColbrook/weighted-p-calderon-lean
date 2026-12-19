module
public import PhysicalMeasuredLayerEnergy
public import PhysicalLayerParameterCore

/-! One actual source atlas simultaneously supplies normal coordinates,
finite physical layers, their measured physical H1/2 chart-wave traces,
and the actual physical DN/lift-energy approximation. The TRUE normal
metric block is retained for later conormal calculations. The amplitude
core lies in BOTH actual coordinate sources. All geometry, profiles,
compact cutoffs, metric residual, L2 source estimates and inverse error
are constructed. Every valid coercivity witness gives the same estimate.
This is not the boundary flux/coefficient expansion, matched metric jets,
raw weighted DN initialization, or a native manifold-DN identification.
New Codex AI; prior attributions retained. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace SobolevSpace.Trace.C1
open WeightedCalderon.WeakProblem WeightedCalderon.ConductivityMetric
open SobolevSpace.Boundary.Geometry.SurfaceMeasure
open CalderonPatch.BoundaryLayer
open scoped ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance sourcePhysicalMeasuredDim : NeZero (m+1) := ⟨by omega⟩

theorem exists_source_physical_measured_layer_DN_energy
    (D : SmoothBoundedDomain (m+1)) (hn : 2 < m+1) :
    ∃ (B : Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set (Space (m+1))))
      (he : ∀ i,ContDiff ℝ ∞ (fun x => (B.chart i) x))
      (hs : ∀ i,ContDiff ℝ ∞ (fun x => (B.chart i).symm x)),
      (∀ P∈frontier (D.carrier : Set (Space (m+1))),∃ i : Fin B.N,P∈(B.chart i).source) ∧
      ∀ (i : Fin B.N) (P : Space (m+1)),P∈(B.chart i).source →
        P∈frontier (D.carrier : Set (Space (m+1))) →
        ∀ (A : CalderonN.MetricField (m+1)) (hA : CalderonN.SmoothMetric univ A),
        ∃ (Ψ : OpenPartialHomeomorph (Space (m+1)) (Space (m+1)))
          (hG : CalderonN.SmoothMetric Ψ.source (CalderonN.pullbackMetric (conductivityMetricField A) Ψ)),
          CalderonPatch.HasNormalMetricBlock (0 : Fin (m+1))
            (CalderonN.pullbackMetric (conductivityMetricField A) Ψ) Ψ.source ∧
          (physicalNormalFirstToLast m).symm ((B.chart i) P)∈Ψ.source ∧
          Ψ ((physicalNormalFirstToLast m).symm ((B.chart i) P))=P ∧ P∈Ψ.target ∧
          Ψ.target ⊆ (B.chart i).source ∧
          ContDiffOn ℝ ∞ Ψ Ψ.source ∧ ContDiffOn ℝ ∞ Ψ.symm Ψ.target ∧
          (∀ x∈Ψ.source,Ψ x∈(D.carrier : Set (Space (m+1))) ↔ 0 < x 0) ∧
          (∀ y : Space m,signedLayerCoordinates (y,0)∈Ψ.source →
            Ψ (signedLayerCoordinates (y,0))=(B.chart i).symm (flatEmbedding y)) ∧
          let U := @physicalLayerParameterCore m (D.carrier : Set (Space (m+1))) B i Ψ
          IsOpen U ∧ flatProjection ((B.chart i) P)∈U ∧
          ∀ (K : Set (Space m)),IsCompact K → K⊆U →
            ∃ η : ContDiffBump (0 : ℝ),
              K ×ˢ Icc (-η.rOut) η.rOut ⊆ signedLayerCoordinates ⁻¹' Ψ.source ∧
              ∀ (a : Space m → ℂ) (ha : ContDiff ℝ ∞ a),(∀ y∉K,a y=0) →
                ∃ ρ : 𝓓((⊤ : Opens (Space (m+1))),ℝ),
                  tsupport ρ.toFun ⊆ (B.chart i).source ∧
                  @physicalChartWaveAmplitude m (D.carrier : Set (Space (m+1))) B i ρ.toFun a=a ∧
                  ∀ (ξ : Fin m → ℝ) (hξ : ξ≠0) (M : ℕ),0 < M →
                  let hFace : MapsTo (fun y : Space m => signedLayerCoordinates (y,(0 : ℝ))) U Ψ.source :=
                    fun _ hy => hy.1
                  let Cfs := boundaryLayerCoefficientsOfMetric Ψ.open_source
                    (CalderonN.pullbackMetric (conductivityMetricField A) Ψ) hG hFace ξ hξ
                  ∃ C : ℝ,0≤C ∧ ∀ h : ℝ,0 < h → h≤1 →
                    ∃ φ : 𝓓((⊤ : Opens (Space (m+1))),ℂ),
                      φ.toFun=physicalChartZeroExtension Ψ (Cfs.finiteWave a η M h ∘ signedLayerCoordinates.symm) ∧
                      tsupport φ.toFun ⊆ Ψ '' (signedLayerCoordinates '' (K ×ˢ Icc (-η.rOut) η.rOut)) ∧
                      (∀ z∈Ψ.source,φ.toFun (Ψ z)=Cfs.finiteWave a η M h (signedLayerCoordinates.symm z)) ∧
                      (∀ L : ℂ →L[ℝ] ℝ,
                        physicalFractionalTraceTwo D (compactBoundaryLift D (physicalComplexTrialComponent φ L))=
                          physicalChartWaveDatum D B i (he i) ρ a ha (WithLp.toLp 2 ξ) h L) ∧
                      ∀ (β : ℝ) (hEll : AEUniformlyElliptic (w1MatrixBase (globalSmoothTensorGraph D A hA 1)) β),
                        let Q := matrixPhysicalBoundaryForm D (w1MatrixBase (globalSmoothTensorGraph D A hA 1)) hEll
                        let r := physicalChartWaveDatum D B i (he i) ρ a ha (WithLp.toLp 2 ξ) h Complex.reCLM
                        let s := physicalChartWaveDatum D B i (he i) ρ a ha (WithLp.toLp 2 ξ) h Complex.imCLM
                        |(Q r r+Q s s)-physicalComplexMatrixLiftEnergy D A hA φ| ≤ C*h^(2*(M-1)) := by
  letI : Fact (0 < m+1) := ⟨by omega⟩
  obtain ⟨B,he,hs,hcover,hcoords⟩ := exists_source_first_normal_coordinates D
  refine ⟨B,he,hs,hcover,?_⟩
  intro i P hPs hPb A hA
  letI : Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set (Space (m+1))) := B
  have hg := smoothMetric_conductivity A hA.1 hA.2
  obtain ⟨Ψ,hq,hP,hPT,hT,hΨ,hΨi,hG,hN,hside,hface⟩ :=
    hcoords i P hPs hPb (conductivityMetricField A) hg
  let U := @physicalLayerParameterCore m (D.carrier : Set (Space (m+1))) B i Ψ
  have hU : IsOpen U := isOpen_physicalLayerParameterCore i Ψ
  have hFace : MapsTo (fun y : Space m => signedLayerCoordinates (y,(0 : ℝ))) U Ψ.source :=
    fun _ hy => hy.1
  have hB0 : (B.chart i) P (Fin.last m)=0 := by
    simpa [PDE.Common.lastIndex,Fin.last] using (chartLastCoordinate_eq_zero_iff i hPs).2 hPb
  have hcenter : signedLayerCoordinates (flatProjection ((B.chart i) P),(0 : ℝ))=
      (physicalNormalFirstToLast m).symm ((B.chart i) P) := by
    apply (physicalNormalFirstToLast m).injective
    rw [physicalNormalFirstToLast_face,(physicalNormalFirstToLast m).apply_symm_apply,
      flatEmbedding_flatProjection_of_last_eq_zero hB0]
  have hc : flatProjection ((B.chart i) P)∈U :=
    physicalLayerParameterCore_contains_center i Ψ P hPs hPb (hcenter.symm ▸ hq)
  obtain ⟨E,hE,hForcing⟩ := exists_matrix_metric_forcing_L2_residual_transfer D hn A hA
  obtain ⟨α,hEll,S,hS,hEstimate⟩ := exists_physicalComplexMatrixDN_scaled_trial_error D A hA
  refine ⟨Ψ,hG,hN,hq,hP,hPT,hT,hΨ,hΨi,hside,hface,hU,hc,?_⟩
  intro K hK hKU
  obtain ⟨η,hTube,_⟩ := exists_physical_signed_layer_collar_bump Ψ.open_source hK
    (fun y hy => hFace (hKU hy))
  refine ⟨η,hTube,?_⟩
  intro a ha ha0
  have hsaK : tsupport a ⊆ K :=
    closure_minimal (Function.support_subset_iff'.mpr ha0) hK.isClosed
  have hca : HasCompactSupport a := hK.of_isClosed_subset (isClosed_tsupport a) hsaK
  obtain ⟨ρ,hρ,hamp⟩ := exists_physicalLayer_core_amplitude_cutoff i Ψ a hca (hsaK.trans hKU)
  refine ⟨ρ,hρ,hamp,?_⟩
  intro ξ hξ M hM
  let Cfs := boundaryLayerCoefficientsOfMetric Ψ.open_source
    (CalderonN.pullbackMetric (conductivityMetricField A) Ψ) hG hFace ξ hξ
  obtain ⟨C,hC,hTrials⟩ := exists_physical_finite_layer_residual Ψ hΨ hΨi
    (conductivityMetricField A) hg hG hN hside hU hFace ξ hξ hK hKU a ha.contDiffOn ha0 η hTube M
  refine ⟨S*(E*C)^2,mul_nonneg hS (sq_nonneg _),?_⟩
  intro h hh hh1
  obtain ⟨φ,hφ,hSupp,hRead,_,hResidual⟩ := hTrials h hh hh1
  refine ⟨φ,hφ,hSupp,hRead,?_,?_⟩
  · intro L
    exact physical_finite_layer_fractionalTrace_eq_chart_waveDatum D B i (he i) Ψ hT hside hface
      Cfs K (fun y hy => hFace (hKU hy)) (fun y hy => (hKU hy).2)
      a ha ha0 ρ hρ hamp η M h φ hφ L
  · intro β hEllβ
    have hForce := hForcing φ C hC M hM h hh hResidual
    have hErr := hEstimate φ (E*C) (mul_nonneg hE hC) M h hh hForce.1 hForce.2
    have hEq := physicalComplexMatrixDN_finite_layer_eq_chart_wave_energy D B i (he i) A hA hEllβ
      Ψ hT hside hface Cfs K (fun y hy => hFace (hKU hy)) (fun y hy => (hKU hy).2)
      a ha ha0 ρ hρ hamp η M h φ hφ
    rw [physicalComplexMatrixDN_independent_coercivity D A hA hEllβ hEll φ] at hEq
    rw [hEq] at hErr
    exact hErr

end WeightedCalderon.GreenSource
