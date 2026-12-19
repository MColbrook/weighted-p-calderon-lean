module
public import PairedPhysicalNormalGeometry
public import PhysicalPairedCoefficientIntegrals

/-! Literal physical wave rapidity and the resulting source-built normal
coefficient agreement. The agreement predicate is ONLY a CONCLUSION:
it records two real geodesic normal charts, their actual common physical
face, a genuine common closed box/cutoff and equality of every coefficient
integral for every compact amplitude/frequency/order. It is constructed
from the actual physical SPD wave estimate; raw equal-DATA wrappers prove
that estimate separately. No desired metric-jet/normal-chart certificate
is an input to those source wrappers. Codex AI;
attributed actual atlas/geodesic/Green/Fourier/finite-power proofs retained. -/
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

def PhysicalMatrixWaveRapid
    (D : SmoothBoundedDomain (m+1)) (A₁ A₂ : CalderonN.MetricField (m+1))
    (hA₁ : CalderonN.SmoothMetric univ A₁) (hA₂ : CalderonN.SmoothMetric univ A₂)
    {β₁ β₂ : ℝ}
    (hEll₁ : AEUniformlyElliptic (w1MatrixBase (globalSmoothTensorGraph D A₁ hA₁ 1)) β₁)
    (hEll₂ : AEUniformlyElliptic (w1MatrixBase (globalSmoothTensorGraph D A₂ hA₂ 1)) β₂) : Prop :=
    ∀ (B : Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set (Space (m+1))))
      (he : ∀ i,ContDiff ℝ ∞ (fun x => (B.chart i) x))
      (hs : ∀ i,ContDiff ℝ ∞ (fun x => (B.chart i).symm x)),
      let Q₁ := matrixPhysicalBoundaryForm D (w1MatrixBase (globalSmoothTensorGraph D A₁ hA₁ 1)) hEll₁
      let Q₂ := matrixPhysicalBoundaryForm D (w1MatrixBase (globalSmoothTensorGraph D A₂ hA₂ 1)) hEll₂
      ∀ (i : Fin B.N) (ρ : 𝓓((⊤ : Opens (Space (m+1))),ℝ)),
        tsupport ρ.toFun⊆(B.chart i).source →
        ∀ (a : Space m → ℂ) (ha : ContDiff ℝ ∞ a),HasCompactSupport a →
        tsupport a⊆@chartBoundaryParameterDomain m (D.carrier : Set (Space (m+1))) B i →
        ∀ (ξ : Space m),ξ≠0 → ∀ N : ℕ,∃ C : ℝ,0<C ∧ ∀ h : ℝ,0<h →
          let ur := physicalChartWaveDatum D B i (he i) ρ a ha ξ h Complex.reCLM
          let ui := physicalChartWaveDatum D B i (he i) ρ a ha ξ h Complex.imCLM
          |(Q₁ ur ur+Q₁ ui ui)-(Q₂ ur ur+Q₂ ui ui)|≤C*h^N

def PhysicalMeasuredNormalCoefficientAgreement
    (D : SmoothBoundedDomain (m+1))
    (B : Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set (Space (m+1))))
    (i : Fin B.N) (P : Space (m+1)) (A₁ A₂ : CalderonN.MetricField (m+1)) : Prop :=
    ∃ (Ψ₁ Ψ₂ : OpenPartialHomeomorph (Space (m+1)) (Space (m+1)))
      (hG₁ : CalderonN.SmoothMetric Ψ₁.source
        (CalderonN.pullbackMetric (conductivityMetricField A₁) Ψ₁))
      (hG₂ : CalderonN.SmoothMetric Ψ₂.source
        (CalderonN.pullbackMetric (conductivityMetricField A₂) Ψ₂)),
      CalderonPatch.HasNormalMetricBlock 0
        (CalderonN.pullbackMetric (conductivityMetricField A₁) Ψ₁) Ψ₁.source ∧
      CalderonPatch.HasNormalMetricBlock 0
        (CalderonN.pullbackMetric (conductivityMetricField A₂) Ψ₂) Ψ₂.source ∧
      Ψ₁ (signedLayerCoordinates (flatProjection ((B.chart i) P),0))=P ∧
      Ψ₂ (signedLayerCoordinates (flatProjection ((B.chart i) P),0))=P ∧
      P∈Ψ₁.target ∧ P∈Ψ₂.target ∧
      Ψ₁.target⊆(B.chart i).source ∧ Ψ₂.target⊆(B.chart i).source ∧
      ContDiffOn ℝ ∞ Ψ₁ Ψ₁.source ∧ ContDiffOn ℝ ∞ Ψ₁.symm Ψ₁.target ∧
      ContDiffOn ℝ ∞ Ψ₂ Ψ₂.source ∧ ContDiffOn ℝ ∞ Ψ₂.symm Ψ₂.target ∧
      (∀ z∈Ψ₁.source,Ψ₁ z∈(D.carrier : Set (Space (m+1))) ↔ 0<z 0) ∧
      (∀ z∈Ψ₂.source,Ψ₂ z∈(D.carrier : Set (Space (m+1))) ↔ 0<z 0) ∧
      (∀ y : Space m,signedLayerCoordinates (y,0)∈Ψ₁.source →
        Ψ₁ (signedLayerCoordinates (y,0))=(B.chart i).symm (flatEmbedding y)) ∧
      (∀ y : Space m,signedLayerCoordinates (y,0)∈Ψ₂.source →
        Ψ₂ (signedLayerCoordinates (y,0))=(B.chart i).symm (flatEmbedding y)) ∧
      let U := @physicalLayerParameterCore m (D.carrier : Set (Space (m+1))) B i Ψ₁ ∩
        @physicalLayerParameterCore m (D.carrier : Set (Space (m+1))) B i Ψ₂
      IsOpen U ∧ flatProjection ((B.chart i) P)∈U ∧
      ∃ (l r : Fin (m+1) → ℝ) (η : ContDiffBump (0 : ℝ)) (V : Set (Space m)),
        l≤r ∧ l 0=0 ∧ η.rOut<r 0 ∧
        MapsTo (WithLp.toLp 2) (Icc l r) (Ψ₁.source∩Ψ₂.source) ∧
        MapsTo (WithLp.toLp 2) (Icc (l ∘ Fin.succAbove 0) (r ∘ Fin.succAbove 0)) U ∧
        IsOpen V ∧ flatProjection ((B.chart i) P)∈V ∧ V⊆U ∧
        (∀ y∈V,∀ j : Fin m,l j.succ<y j ∧ y j<r j.succ) ∧
        (∀ K : Set (Space m),K⊆V →
          K ×ˢ Icc (-η.rOut) η.rOut⊆signedLayerCoordinates ⁻¹' (Ψ₁.source∩Ψ₂.source)) ∧
        ∀ (K : Set (Space m)),IsCompact K → K⊆V →
          ∀ (a : Space m → ℂ) (ha : ContDiff ℝ ∞ a),(∀ y∉K,a y=0) →
          ∀ (ξ : Fin m → ℝ) (hξ : ξ≠0),
          let hFace₁ : MapsTo (fun y : Space m => signedLayerCoordinates (y,(0 : ℝ))) U Ψ₁.source :=
            fun _ hy => hy.1.1
          let hFace₂ : MapsTo (fun y : Space m => signedLayerCoordinates (y,(0 : ℝ))) U Ψ₂.source :=
            fun _ hy => hy.2.1
          let Cfs₁ := boundaryLayerCoefficientsOfMetric Ψ₁.open_source
            (CalderonN.pullbackMetric (conductivityMetricField A₁) Ψ₁) hG₁ hFace₁ ξ hξ
          let Cfs₂ := boundaryLayerCoefficientsOfMetric Ψ₂.open_source
            (CalderonN.pullbackMetric (conductivityMetricField A₂) Ψ₂) hG₂ hFace₂ ξ hξ
          ∀ k : ℕ,
            (∫ y in Icc (l ∘ Fin.succAbove 0) (r ∘ Fin.succAbove 0),
              faceEnergyCoefficient (CalderonN.pullbackMetric (conductivityMetricField A₁) Ψ₁)
                Cfs₁ a k (WithLp.toLp 2 y))=
            ∫ y in Icc (l ∘ Fin.succAbove 0) (r ∘ Fin.succAbove 0),
              faceEnergyCoefficient (CalderonN.pullbackMetric (conductivityMetricField A₂) Ψ₂)
                Cfs₂ a k (WithLp.toLp 2 y)

theorem exists_physical_normal_coefficient_agreement_of_rapid_DN
    (D : SmoothBoundedDomain (m+1)) (hn : 2 < m+1)
    (A₁ A₂ : CalderonN.MetricField (m+1))
    (hA₁ : CalderonN.SmoothMetric univ A₁) (hA₂ : CalderonN.SmoothMetric univ A₂)
    {β₁ β₂ : ℝ}
    (hEll₁ : AEUniformlyElliptic (w1MatrixBase (globalSmoothTensorGraph D A₁ hA₁ 1)) β₁)
    (hEll₂ : AEUniformlyElliptic (w1MatrixBase (globalSmoothTensorGraph D A₂ hA₂ 1)) β₂)
    (hRapid : PhysicalMatrixWaveRapid D A₁ A₂ hA₁ hA₂ hEll₁ hEll₂) :
    ∃ (B : Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set (Space (m+1))))
      (he : ∀ i,ContDiff ℝ ∞ (fun x => (B.chart i) x))
      (hs : ∀ i,ContDiff ℝ ∞ (fun x => (B.chart i).symm x)),
      (∀ P∈frontier (D.carrier : Set (Space (m+1))),∃ i : Fin B.N,P∈(B.chart i).source) ∧
      ∀ (i : Fin B.N) (P : Space (m+1)),P∈(B.chart i).source →
        P∈frontier (D.carrier : Set (Space (m+1))) →
        PhysicalMeasuredNormalCoefficientAgreement D B i P A₁ A₂ := by
  obtain ⟨B,he,hs,hcover,hcoords⟩ := exists_source_paired_physical_normal_geometry D
  refine ⟨B,he,hs,hcover,?_⟩
  intro i P hPs hPb
  letI : Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set (Space (m+1))) := B
  obtain ⟨Ψ₁,Ψ₂,hG₁,hG₂,hN₁,hN₂,hP₁,hP₂,hPT₁,hPT₂,hT₁,hT₂,hΨ₁,hΨi₁,hΨ₂,hΨi₂,
    hside₁,hside₂,hface₁,hface₂,hU,hc,l,r,η,V,hlr,hl0,hTop,hBox,hQU,hV,hVc,hVU,hVbox,hTube⟩ :=
    hcoords i P hPs hPb A₁ A₂ hA₁ hA₂
  let U₁ := @physicalLayerParameterCore m (D.carrier : Set (Space (m+1))) B i Ψ₁
  let U₂ := @physicalLayerParameterCore m (D.carrier : Set (Space (m+1))) B i Ψ₂
  let U := U₁∩U₂
  have hFace₁ : MapsTo (fun y : Space m => signedLayerCoordinates (y,(0 : ℝ))) U Ψ₁.source :=
    fun _ hy => hy.1.1
  have hFace₂ : MapsTo (fun y : Space m => signedLayerCoordinates (y,(0 : ℝ))) U Ψ₂.source :=
    fun _ hy => hy.2.1
  refine ⟨Ψ₁,Ψ₂,hG₁,hG₂,hN₁,hN₂,hP₁,hP₂,hPT₁,hPT₂,hT₁,hT₂,hΨ₁,hΨi₁,hΨ₂,hΨi₂,
    hside₁,hside₂,hface₁,hface₂,hU,hc,l,r,η,V,hlr,hl0,hTop,hBox,hQU,hV,hVc,hVU,hVbox,hTube,?_⟩
  intro K hK hKV a ha ha0 ξ hξ
  have hKU : K⊆U := hKV.trans hVU
  have hKp : K⊆@chartBoundaryParameterDomain m (D.carrier : Set (Space (m+1))) B i :=
    fun y hy => (hKU hy).1.2
  have hsaK : tsupport a⊆K :=
    closure_minimal (Function.support_subset_iff'.mpr ha0) hK.isClosed
  have hca : HasCompactSupport a := hK.of_isClosed_subset (isClosed_tsupport a) hsaK
  have hsaU₁ : tsupport a⊆U₁ := fun y hy => (hKU (hsaK hy)).1
  obtain ⟨ρ,hρ,hamp⟩ := exists_physicalLayer_core_amplitude_cutoff i Ψ₁ a hca hsaU₁
  have hξSpace : (WithLp.toLp 2 ξ : Space m)≠0 := by
    intro h
    apply hξ
    funext j
    exact congrArg (fun z : Space m => z j) h
  have hR : ∀ N : ℕ,∃ C : ℝ,∀ h : ℝ,0<h →
      let Q₁ := matrixPhysicalBoundaryForm D (w1MatrixBase (globalSmoothTensorGraph D A₁ hA₁ 1)) hEll₁
      let Q₂ := matrixPhysicalBoundaryForm D (w1MatrixBase (globalSmoothTensorGraph D A₂ hA₂ 1)) hEll₂
      let ur := physicalChartWaveDatum D B i (he i) ρ a ha (WithLp.toLp 2 ξ) h Complex.reCLM
      let ui := physicalChartWaveDatum D B i (he i) ρ a ha (WithLp.toLp 2 ξ) h Complex.imCLM
      |(Q₁ ur ur+Q₁ ui ui)-(Q₂ ur ur+Q₂ ui ui)|≤C*h^N := by
    intro N
    obtain ⟨C,hC,hB⟩ := hRapid B he hs i ρ hρ a ha hca (hsaK.trans hKp) (WithLp.toLp 2 ξ) hξSpace N
    exact ⟨C,hB⟩
  exact physical_paired_face_energy_coefficient_integrals_eq D hn B i (he i) A₁ A₂ hA₁ hA₂
    Ψ₁ Ψ₂ hT₁ hT₂ hΨ₁ hΨi₁ hΨ₂ hΨi₂ hG₁ hG₂ hN₁ hN₂ hside₁ hside₂ hface₁ hface₂ hU
    hFace₁ hFace₂ hlr hl0 (fun y hy => (hBox hy).1) (fun y hy => (hBox hy).2) hQU
    hK hKU hKp (fun y hy => hVbox y (hKV hy)) a ha ha0 ρ hρ hamp η hTop
    (fun z hz => (hTube K hKV hz).1) (fun z hz => (hTube K hKV hz).2) ξ hξ hEll₁ hEll₂ hR

end WeightedCalderon.GreenSource
