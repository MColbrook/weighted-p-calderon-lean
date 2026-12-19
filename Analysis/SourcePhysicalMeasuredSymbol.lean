module
public import SourcePhysicalMeasuredLayerEnergy
public import PhysicalFiniteLayerValueBounds
public import PhysicalMeasuredGreenError
public import PhysicalFiniteLayerGreenPolynomial
public import PhysicalLayerSupportNormalBox

/-! A genuine source-built PHYSICAL measured-energy symbol expansion.
One actual smooth finite atlas precedes every smooth SPD conductivity.
The true normal chart, metric block, compact box and top-compatible
cutoff are constructed. Actual compact finite layers have the actual
measured H1/2 chart-wave data, canonical L2 forcing and bounded L2
values. Their exact physical face polynomial and constructed inverse
give a measured DN remainder of order h^M. No wave, energy, flux,
normal-box or source-error certificate is supplied. This remains the
smooth SPD physical DN branch; raw critical weighted DN initialization,
matched jets, native manifold boundary-data identification and the
global inverse problem are not asserted. New Codex AI
Codex AI; prior source/normal-profile attributions retained. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace SobolevSpace.Trace.C1
open WeightedCalderon.WeakProblem WeightedCalderon.ConductivityMetric
open SobolevSpace.Boundary.Geometry.SurfaceMeasure CalderonPatch.BoundaryLayer
open scoped ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance sourcePhysicalSymbolDim : NeZero (m+1) := ⟨by omega⟩

theorem exists_source_physical_measured_DN_face_expansion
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
          ∃ (l r : Fin (m+1) → ℝ) (η : ContDiffBump (0 : ℝ)) (V : Set (Space m)),
            l≤r ∧ l 0=0 ∧ η.rOut<r 0 ∧
            MapsTo (WithLp.toLp 2) (Icc l r) Ψ.source ∧
            MapsTo (WithLp.toLp 2) (Icc (l ∘ Fin.succAbove 0) (r ∘ Fin.succAbove 0)) U ∧
            IsOpen V ∧ flatProjection ((B.chart i) P)∈V ∧ V⊆U ∧
            (∀ y∈V,∀ j : Fin m,l j.succ<y j ∧ y j<r j.succ) ∧
            ∀ (K : Set (Space m)),IsCompact K → K⊆V →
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
                  ∀ (β : ℝ) (hEll : AEUniformlyElliptic (w1MatrixBase (globalSmoothTensorGraph D A hA 1)) β),
                    let Q := matrixPhysicalBoundaryForm D (w1MatrixBase (globalSmoothTensorGraph D A hA 1)) hEll
                    let ur := physicalChartWaveDatum D B i (he i) ρ a ha (WithLp.toLp 2 ξ) h Complex.reCLM
                    let ui := physicalChartWaveDatum D B i (he i) ρ a ha (WithLp.toLp 2 ξ) h Complex.imCLM
                    |h*(Q ur ur+Q ui ui)-
                      ∑ j ∈ Finset.range (M+1),h^j*
                        ∫ y in Icc (l ∘ Fin.succAbove 0) (r ∘ Fin.succAbove 0),
                          faceEnergyCoefficient (CalderonN.pullbackMetric (conductivityMetricField A) Ψ)
                            Cfs a j (WithLp.toLp 2 y)| ≤ C*h^M := by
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
  have hFaceNormal : MapsTo CalderonPatch.normalFacePoint U Ψ.source := by
    simpa only [signedLayerCoordinates_face] using hFace
  have hB0 : (B.chart i) P (Fin.last m)=0 := by
    simpa [PDE.Common.lastIndex,Fin.last] using (chartLastCoordinate_eq_zero_iff i hPs).2 hPb
  have hcenter : signedLayerCoordinates (flatProjection ((B.chart i) P),(0 : ℝ))=
      (physicalNormalFirstToLast m).symm ((B.chart i) P) := by
    apply (physicalNormalFirstToLast m).injective
    rw [physicalNormalFirstToLast_face,(physicalNormalFirstToLast m).apply_symm_apply,
      flatEmbedding_flatProjection_of_last_eq_zero hB0]
  have hc : flatProjection ((B.chart i) P)∈U :=
    physicalLayerParameterCore_contains_center i Ψ P hPs hPb (hcenter.symm ▸ hq)
  obtain ⟨l,r,η,V,hlr,hl0,hTop,hBox,hQU,hV,hVc,hVU,hVbox,hTubes⟩ :=
    exists_physical_layer_box_and_cutoff Ψ.open_source hU _ hc (hFace hc)
  obtain ⟨E,hE,hForcing⟩ := exists_matrix_metric_forcing_L2_residual_transfer D hn A hA
  obtain ⟨S,hS,hEstimate⟩ := exists_physicalComplexMatrixDN_scaled_Green_error D A hA
  refine ⟨Ψ,hG,hN,hq,hP,hPT,hT,hΨ,hΨi,hside,hface,hU,hc,
    l,r,η,V,hlr,hl0,hTop,hBox,hQU,hV,hVc,hVU,hVbox,?_⟩
  intro K hK hKV a ha ha0
  have hKU : K⊆U := hKV.trans hVU
  have hsaK : tsupport a⊆K :=
    closure_minimal (Function.support_subset_iff'.mpr ha0) hK.isClosed
  have hca : HasCompactSupport a := hK.of_isClosed_subset (isClosed_tsupport a) hsaK
  obtain ⟨ρ,hρ,hamp⟩ := exists_physicalLayer_core_amplitude_cutoff i Ψ a hca (hsaK.trans hKU)
  refine ⟨ρ,hρ,hamp,?_⟩
  intro ξ hξ M hM
  let Cfs := boundaryLayerCoefficientsOfMetric Ψ.open_source
    (CalderonN.pullbackMetric (conductivityMetricField A) Ψ) hG hFace ξ hξ
  have hTube := hTubes K hKV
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
  have hSuppBox := physical_compact_layer_support_normal_box Ψ η hTop
    (fun y hy => hVbox y (hKV hy)) hTube φ hSupp
  have hPoly := physical_finite_layer_Green_face_polynomial D hn A hA Ψ hΨ hΨi hG hN hside
    hlr hl0 hBox hU hFaceNormal hQU Cfs hK.isClosed hKU a ha.contDiffOn ha0 η M hh.ne' φ hRead hSuppBox
  have hEq := physicalComplexMatrixDN_finite_layer_eq_chart_wave_energy D B i (he i) A hA hEll
    Ψ hT hside hface Cfs K (fun y hy => hFace (hKU hy)) (fun y hy => (hKU hy).2)
    a ha ha0 ρ hρ hamp η M h φ hφ
  rw [hEq,hPoly] at hErr
  exact hErr

end WeightedCalderon.GreenSource
