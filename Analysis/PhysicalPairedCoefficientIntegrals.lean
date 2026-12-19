module
public import PhysicalFixedChartFaceExpansion
public import FiniteMeasuredEnergyCoefficients

/-! Actual finite physical normal-box expansions plus rapid difference of
actual SPD DN wave energies determine every face coefficient integral.
All source/cutoff/amplitude inputs are literal physical data; both finite
expansions are DERIVED by the checked physical Green/inverse theorem.
This is a conditional generic comparison: its displayed rapidity premise
is instantiated by the separately proved equal-physical-DATA theorems.
It is not yet a raw-source matched-metric-jet result. Codex AI
Codex AI; original finite-power/physical-layer attribution retained. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace SobolevSpace.Trace.C1
open WeightedCalderon.WeakProblem WeightedCalderon.ConductivityMetric
open CalderonPatch.BoundaryLayer
open scoped ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}

theorem physical_paired_face_energy_coefficient_integrals_eq
    (D : SmoothBoundedDomain (m+1)) (hn : 2 < m+1)
    (B : Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set (Space (m+1))))
    (i : Fin B.N) (he : ContDiff ℝ ∞ (fun x => (B.chart i) x))
    (A₁ A₂ : CalderonN.MetricField (m+1))
    (hA₁ : CalderonN.SmoothMetric univ A₁) (hA₂ : CalderonN.SmoothMetric univ A₂)
    (Ψ₁ Ψ₂ : OpenPartialHomeomorph (Space (m+1)) (Space (m+1)))
    (hT₁ : Ψ₁.target⊆(B.chart i).source) (hT₂ : Ψ₂.target⊆(B.chart i).source)
    (hΨ₁ : ContDiffOn ℝ ∞ Ψ₁ Ψ₁.source) (hΨi₁ : ContDiffOn ℝ ∞ Ψ₁.symm Ψ₁.target)
    (hΨ₂ : ContDiffOn ℝ ∞ Ψ₂ Ψ₂.source) (hΨi₂ : ContDiffOn ℝ ∞ Ψ₂.symm Ψ₂.target)
    (hG₁ : CalderonN.SmoothMetric Ψ₁.source
      (CalderonN.pullbackMetric (conductivityMetricField A₁) Ψ₁))
    (hG₂ : CalderonN.SmoothMetric Ψ₂.source
      (CalderonN.pullbackMetric (conductivityMetricField A₂) Ψ₂))
    (hN₁ : CalderonPatch.HasNormalMetricBlock 0
      (CalderonN.pullbackMetric (conductivityMetricField A₁) Ψ₁) Ψ₁.source)
    (hN₂ : CalderonPatch.HasNormalMetricBlock 0
      (CalderonN.pullbackMetric (conductivityMetricField A₂) Ψ₂) Ψ₂.source)
    (hside₁ : ∀ z∈Ψ₁.source,Ψ₁ z∈(D.carrier : Set (Space (m+1))) ↔ 0<z 0)
    (hside₂ : ∀ z∈Ψ₂.source,Ψ₂ z∈(D.carrier : Set (Space (m+1))) ↔ 0<z 0)
    (hface₁ : ∀ y : Space m,signedLayerCoordinates (y,0)∈Ψ₁.source →
      Ψ₁ (signedLayerCoordinates (y,0))=(B.chart i).symm (SobolevSpace.Boundary.Geometry.SurfaceMeasure.flatEmbedding y))
    (hface₂ : ∀ y : Space m,signedLayerCoordinates (y,0)∈Ψ₂.source →
      Ψ₂ (signedLayerCoordinates (y,0))=(B.chart i).symm (SobolevSpace.Boundary.Geometry.SurfaceMeasure.flatEmbedding y))
    {U : Set (Space m)} (hU : IsOpen U)
    (hFace₁ : MapsTo (fun y : Space m => signedLayerCoordinates (y,(0 : ℝ))) U Ψ₁.source)
    (hFace₂ : MapsTo (fun y : Space m => signedLayerCoordinates (y,(0 : ℝ))) U Ψ₂.source)
    {l r : Fin (m+1) → ℝ} (hlr : l≤r) (hl0 : l 0=0)
    (hBox₁ : MapsTo (WithLp.toLp 2) (Icc l r) Ψ₁.source)
    (hBox₂ : MapsTo (WithLp.toLp 2) (Icc l r) Ψ₂.source)
    (hQU : MapsTo (WithLp.toLp 2) (Icc (l ∘ Fin.succAbove 0) (r ∘ Fin.succAbove 0)) U)
    {K : Set (Space m)} (hK : IsCompact K) (hKU : K⊆U)
    (hKp : K⊆@chartBoundaryParameterDomain m (D.carrier : Set (Space (m+1))) B i)
    (hKbox : ∀ y∈K,∀ j : Fin m,l j.succ<y j ∧ y j<r j.succ)
    (a : Space m → ℂ) (ha : ContDiff ℝ ∞ a) (ha0 : ∀ y∉K,a y=0)
    (ρ : 𝓓((⊤ : Opens (Space (m+1))),ℝ)) (hρ : tsupport ρ.toFun⊆(B.chart i).source)
    (hamp : @physicalChartWaveAmplitude m (D.carrier : Set (Space (m+1))) B i ρ.toFun a=a)
    (η : ContDiffBump (0 : ℝ)) (hTop : η.rOut<r 0)
    (hTube₁ : K ×ˢ Icc (-η.rOut) η.rOut⊆signedLayerCoordinates ⁻¹' Ψ₁.source)
    (hTube₂ : K ×ˢ Icc (-η.rOut) η.rOut⊆signedLayerCoordinates ⁻¹' Ψ₂.source)
    (ξ : Fin m → ℝ) (hξ : ξ≠0)
    {β₁ β₂ : ℝ}
    (hEll₁ : AEUniformlyElliptic (w1MatrixBase (globalSmoothTensorGraph D A₁ hA₁ 1)) β₁)
    (hEll₂ : AEUniformlyElliptic (w1MatrixBase (globalSmoothTensorGraph D A₂ hA₂ 1)) β₂)
    (hRapid : ∀ N : ℕ,∃ C : ℝ,∀ h : ℝ,0<h →
      let Q₁ := matrixPhysicalBoundaryForm D (w1MatrixBase (globalSmoothTensorGraph D A₁ hA₁ 1)) hEll₁
      let Q₂ := matrixPhysicalBoundaryForm D (w1MatrixBase (globalSmoothTensorGraph D A₂ hA₂ 1)) hEll₂
      let ur := physicalChartWaveDatum D B i he ρ a ha (WithLp.toLp 2 ξ) h Complex.reCLM
      let ui := physicalChartWaveDatum D B i he ρ a ha (WithLp.toLp 2 ξ) h Complex.imCLM
      |(Q₁ ur ur+Q₁ ui ui)-(Q₂ ur ur+Q₂ ui ui)|≤C*h^N) :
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
          Cfs₂ a k (WithLp.toLp 2 y) := by
  let Cfs₁ := boundaryLayerCoefficientsOfMetric Ψ₁.open_source
    (CalderonN.pullbackMetric (conductivityMetricField A₁) Ψ₁) hG₁ hFace₁ ξ hξ
  let Cfs₂ := boundaryLayerCoefficientsOfMetric Ψ₂.open_source
    (CalderonN.pullbackMetric (conductivityMetricField A₂) Ψ₂) hG₂ hFace₂ ξ hξ
  let f₁ (k : ℕ) := ∫ y in Icc (l ∘ Fin.succAbove 0) (r ∘ Fin.succAbove 0),
    faceEnergyCoefficient (CalderonN.pullbackMetric (conductivityMetricField A₁) Ψ₁) Cfs₁ a k (WithLp.toLp 2 y)
  let f₂ (k : ℕ) := ∫ y in Icc (l ∘ Fin.succAbove 0) (r ∘ Fin.succAbove 0),
    faceEnergyCoefficient (CalderonN.pullbackMetric (conductivityMetricField A₂) Ψ₂) Cfs₂ a k (WithLp.toLp 2 y)
  let Q₁ := matrixPhysicalBoundaryForm D (w1MatrixBase (globalSmoothTensorGraph D A₁ hA₁ 1)) hEll₁
  let Q₂ := matrixPhysicalBoundaryForm D (w1MatrixBase (globalSmoothTensorGraph D A₂ hA₂ 1)) hEll₂
  let ur (h : ℝ) := physicalChartWaveDatum D B i he ρ a ha (WithLp.toLp 2 ξ) h Complex.reCLM
  let ui (h : ℝ) := physicalChartWaveDatum D B i he ρ a ha (WithLp.toLp 2 ξ) h Complex.imCLM
  let E₁ (h : ℝ) := Q₁ (ur h) (ur h)+Q₁ (ui h) (ui h)
  let E₂ (h : ℝ) := Q₂ (ur h) (ur h)+Q₂ (ui h) (ui h)
  have hOne : ∀ N : ℕ,0<N → ∃ C : ℝ,∀ h : ℝ,0<h → h≤1 →
      |h*E₁ h-∑ j ∈ Finset.range (N+1),h^j*f₁ j|≤C*h^N := by
    intro N hN
    obtain ⟨C,hC,hB⟩ := exists_physical_fixed_chart_measured_face_expansion D hn B i he A₁ hA₁ Ψ₁ hT₁
      hΨ₁ hΨi₁ hG₁ hN₁ hside₁ hface₁ hU hFace₁ hlr hl0 hBox₁ hQU hK hKU hKp hKbox
      a ha ha0 ρ hρ hamp η hTop hTube₁ ξ hξ N hN
    exact ⟨C,fun h hh hh1 => hB h hh hh1 hEll₁⟩
  have hTwo : ∀ N : ℕ,0<N → ∃ C : ℝ,∀ h : ℝ,0<h → h≤1 →
      |h*E₂ h-∑ j ∈ Finset.range (N+1),h^j*f₂ j|≤C*h^N := by
    intro N hN
    obtain ⟨C,hC,hB⟩ := exists_physical_fixed_chart_measured_face_expansion D hn B i he A₂ hA₂ Ψ₂ hT₂
      hΨ₂ hΨi₂ hG₂ hN₂ hside₂ hface₂ hU hFace₂ hlr hl0 hBox₂ hQU hK hKU hKp hKbox
      a ha ha0 ρ hρ hamp η hTop hTube₂ ξ hξ N hN
    exact ⟨C,fun h hh hh1 => hB h hh hh1 hEll₂⟩
  have hR : ∀ N : ℕ,0<N → ∃ C : ℝ,∀ h : ℝ,0<h → h≤1 → |h*E₁ h-h*E₂ h|≤C*h^N := by
    intro N hN
    obtain ⟨C,hB⟩ := hRapid N
    exact ⟨C,BoundaryRapid.scale_rapid_measured_difference E₁ E₂ N C hB⟩
  exact BoundaryRapid.finite_measured_coefficients_eq (fun h => h*E₁ h) (fun h => h*E₂ h) f₁ f₂ hOne hTwo hR

end WeightedCalderon.GreenSource
