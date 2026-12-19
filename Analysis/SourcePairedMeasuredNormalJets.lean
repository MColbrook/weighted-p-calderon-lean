module
public import SourcePairedMeasuredNormalBox
public import PhysicalNormalCoefficientAgreement
public import CoordinateMeasuredBoundaryJets
import Mathlib.Tactic
/-! The actual physical wave-rapidity data determine all normal metric jets in
TWO GIVEN genuine physical normal charts. A true common box/cutoff is
constructed before every amplitude, frequency and order; the source wave
argument is instantiated for this actual atlas and these actual charts.
No old existential chart choices, coefficient agreement or matched-jet
certificate is an input. Reuse: PhysicalNormalCoefficientAgreement and
PhysicalNormalJetAgreement (Codex AI), their attributed
physical Green/Fourier/square-test algebra and pinned libraries.
New factoring/assembly: Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace SobolevSpace.Trace.C1
open WeightedCalderon.WeakProblem WeightedCalderon.ConductivityMetric
open SobolevSpace.Boundary.Geometry.SurfaceMeasure CalderonPatch CalderonPatch.BoundaryLayer
open scoped ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}

theorem given_actual_physical_normal_jets_of_wave_rapid
    (D : SmoothBoundedDomain (m+1)) (hn : 2 < m+1)
    (B : Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set (Space (m+1))))
    (he : ∀ i,ContDiff ℝ ∞ (fun x => (B.chart i) x))
    (hs : ∀ i,ContDiff ℝ ∞ (fun x => (B.chart i).symm x))
    (i : Fin B.N) (P : Space (m+1)) (hPs : P ∈ (B.chart i).source)
    (hPb : P ∈ frontier (D.carrier : Set (Space (m+1))))
    (A₁ A₂ : CalderonN.MetricField (m+1))
    (hA₁ : CalderonN.SmoothMetric univ A₁) (hA₂ : CalderonN.SmoothMetric univ A₂)
    {β₁ β₂ : ℝ}
    (hEll₁ : AEUniformlyElliptic (w1MatrixBase (globalSmoothTensorGraph D A₁ hA₁ 1)) β₁)
    (hEll₂ : AEUniformlyElliptic (w1MatrixBase (globalSmoothTensorGraph D A₂ hA₂ 1)) β₂)
    (hRapid : PhysicalMatrixWaveRapid D A₁ A₂ hA₁ hA₂ hEll₁ hEll₂)
    (Ψ₁ Ψ₂ : OpenPartialHomeomorph (Space (m+1)) (Space (m+1)))
    (hq₁ : signedLayerCoordinates (flatProjection ((B.chart i) P),(0 : ℝ)) ∈ Ψ₁.source)
    (hq₂ : signedLayerCoordinates (flatProjection ((B.chart i) P),(0 : ℝ)) ∈ Ψ₂.source)
    (hT₁ : Ψ₁.target ⊆ (B.chart i).source)
    (hT₂ : Ψ₂.target ⊆ (B.chart i).source)
    (hΨ₁ : ContDiffOn ℝ ∞ Ψ₁ Ψ₁.source) (hΨi₁ : ContDiffOn ℝ ∞ Ψ₁.symm Ψ₁.target)
    (hΨ₂ : ContDiffOn ℝ ∞ Ψ₂ Ψ₂.source) (hΨi₂ : ContDiffOn ℝ ∞ Ψ₂.symm Ψ₂.target)
    (hG₁ : CalderonN.SmoothMetric Ψ₁.source
      (CalderonN.pullbackMetric (conductivityMetricField A₁) Ψ₁))
    (hG₂ : CalderonN.SmoothMetric Ψ₂.source
      (CalderonN.pullbackMetric (conductivityMetricField A₂) Ψ₂))
    (hN₁ : HasNormalMetricBlock 0
      (CalderonN.pullbackMetric (conductivityMetricField A₁) Ψ₁) Ψ₁.source)
    (hN₂ : HasNormalMetricBlock 0
      (CalderonN.pullbackMetric (conductivityMetricField A₂) Ψ₂) Ψ₂.source)
    (hside₁ : ∀ z ∈ Ψ₁.source,Ψ₁ z ∈ (D.carrier : Set (Space (m+1))) ↔ 0 < z 0)
    (hside₂ : ∀ z ∈ Ψ₂.source,Ψ₂ z ∈ (D.carrier : Set (Space (m+1))) ↔ 0 < z 0)
    (hface₁ : ∀ y : Space m,signedLayerCoordinates (y,0) ∈ Ψ₁.source →
      Ψ₁ (signedLayerCoordinates (y,0))=(B.chart i).symm (flatEmbedding y))
    (hface₂ : ∀ y : Space m,signedLayerCoordinates (y,0) ∈ Ψ₂.source →
      Ψ₂ (signedLayerCoordinates (y,0))=(B.chart i).symm (flatEmbedding y)) :
    ∃ V : Set (Space m),IsOpen V ∧ flatProjection ((B.chart i) P) ∈ V ∧
      MapsTo normalFacePoint V Ψ₁.source ∧ MapsTo normalFacePoint V Ψ₂.source ∧
      ∀ (k : ℕ) (a b : Fin (m+1)),
        EqOn (normalJetAt (fun z => CalderonN.pullbackMetric
          (conductivityMetricField A₁) Ψ₁ z a b) k)
          (normalJetAt (fun z => CalderonN.pullbackMetric
            (conductivityMetricField A₂) Ψ₂ z a b) k) V := by
  letI : Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set (Space (m+1))) := B
  let U₁ := @physicalLayerParameterCore m (D.carrier : Set (Space (m+1))) B i Ψ₁
  let U₂ := @physicalLayerParameterCore m (D.carrier : Set (Space (m+1))) B i Ψ₂
  let U := U₁ ∩ U₂
  obtain ⟨hU,hc,l,r,η,V,hlr,hl0,hTop,hBox,hQU,hV,hVc,hVU,hVbox,hTube⟩ :=
    exists_given_actual_physical_normal_common_box D B i P hPs hPb Ψ₁ Ψ₂ hq₁ hq₂
  have hFace₁ : MapsTo (fun y : Space m => signedLayerCoordinates (y,(0 : ℝ))) U Ψ₁.source :=
    fun _ hy => hy.1.1
  have hFace₂ : MapsTo (fun y : Space m => signedLayerCoordinates (y,(0 : ℝ))) U Ψ₂.source :=
    fun _ hy => hy.2.1
  have hF₁ : MapsTo normalFacePoint U Ψ₁.source := by
    intro y hy
    simpa only [signedLayerCoordinates_face] using hFace₁ hy
  have hF₂ : MapsTo normalFacePoint U Ψ₂.source := by
    intro y hy
    simpa only [signedLayerCoordinates_face] using hFace₂ hy
  let g₁ := CalderonN.pullbackMetric (conductivityMetricField A₁) Ψ₁
  let g₂ := CalderonN.pullbackMetric (conductivityMetricField A₂) Ψ₂
  have hVS : V ⊆ WithLp.ofLp ⁻¹' Icc (l ∘ Fin.succAbove 0) (r ∘ Fin.succAbove 0) := by
    intro y hy
    exact ⟨fun j => (hVbox y hy j).1.le,fun j => (hVbox y hy j).2.le⟩
  have hIntegral : BoundaryRapid.CoordinateFaceIntegralAgreement Ψ₁.open_source Ψ₂.open_source
      g₁ g₂ hG₁ hG₂ hF₁ hF₂ l r V := by
    intro ξ hξ
    dsimp only
    intro k a ha hac has
    let K : Set (Space m) := tsupport a
    have hK : IsCompact K := hac
    have hKV : K ⊆ V := has
    let b (y : Space m) : ℂ := a y
    have hb : ContDiff ℝ ∞ b := Complex.ofRealCLM.contDiff.comp ha
    have hb0 (y : Space m) (hy : y ∉ K) : b y=0 := by
      simp [b,K,image_eq_zero_of_notMem_tsupport hy]
    have hKU : K⊆U := hKV.trans hVU
    have hKp : K⊆@chartBoundaryParameterDomain m (D.carrier : Set (Space (m+1))) B i :=
      fun y hy => (hKU hy).1.2
    have hsaK : tsupport b⊆K :=
      closure_minimal (Function.support_subset_iff'.mpr hb0) hK.isClosed
    have hca : HasCompactSupport b := hK.of_isClosed_subset (isClosed_tsupport b) hsaK
    have hsaU₁ : tsupport b⊆U₁ := fun y hy => (hKU (hsaK hy)).1
    obtain ⟨ρ,hρ,hamp⟩ := exists_physicalLayer_core_amplitude_cutoff i Ψ₁ b hca hsaU₁
    have hξSpace : (WithLp.toLp 2 ξ : Space m)≠0 := by
      intro h
      apply hξ
      funext j
      exact congrArg (fun z : Space m => z j) h
    have hR : ∀ N : ℕ,∃ C : ℝ,∀ h : ℝ,0<h →
        let Q₁ := matrixPhysicalBoundaryForm D (w1MatrixBase (globalSmoothTensorGraph D A₁ hA₁ 1)) hEll₁
        let Q₂ := matrixPhysicalBoundaryForm D (w1MatrixBase (globalSmoothTensorGraph D A₂ hA₂ 1)) hEll₂
        let ur := physicalChartWaveDatum D B i (he i) ρ b hb (WithLp.toLp 2 ξ) h Complex.reCLM
        let ui := physicalChartWaveDatum D B i (he i) ρ b hb (WithLp.toLp 2 ξ) h Complex.imCLM
        |(Q₁ ur ur+Q₁ ui ui)-(Q₂ ur ur+Q₂ ui ui)|≤C*h^N := by
      intro N
      obtain ⟨C,hC,hB⟩ := hRapid B he hs i ρ hρ b hb hca (hsaK.trans hKp) (WithLp.toLp 2 ξ) hξSpace N
      exact ⟨C,hB⟩
    exact (physical_paired_face_energy_coefficient_integrals_eq D hn B i (he i) A₁ A₂ hA₁ hA₂
      Ψ₁ Ψ₂ hT₁ hT₂ hΨ₁ hΨi₁ hΨ₂ hΨi₂ hG₁ hG₂ hN₁ hN₂ hside₁ hside₂ hface₁ hface₂ hU
      hFace₁ hFace₂ hlr hl0 (fun y hy => (hBox hy).1) (fun y hy => (hBox hy).2) hQU
      hK hKU hKp (fun y hy => hVbox y (hKV hy)) b hb hb0 ρ hρ hamp η hTop
      (fun z hz => (hTube K hKV hz).1) (fun z hz => (hTube K hKV hz).2) ξ hξ hEll₁ hEll₂ hR) k
  have hJ := BoundaryRapid.coordinate_normalMetricJets_eqOn_of_coefficient_integrals
    (by omega : 2 ≤ m) Ψ₁.open_source Ψ₂.open_source g₁ g₂ hG₁ hG₂ hN₁ hN₂
      hU hV hF₁ hF₂ hQU hVS hIntegral
  exact ⟨V,hV,hVc,(fun y hy => hF₁ (hVU hy)),(fun y hy => hF₂ (hVU hy)),hJ⟩

end WeightedCalderon.GreenSource
