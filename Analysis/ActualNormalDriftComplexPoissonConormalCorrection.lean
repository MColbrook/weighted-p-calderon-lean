module
public import PhysicalPoissonComponent
public import PhysicalNormalDriftPoissonConormalTraceJets

/-! A genuine complex pair of canonical physical Poisson solutions has a
rapidly decaying true dephased conormal correction, in ALL full frequency
and tangential jets. Both real components, full weak states, entire-frontier
data and true PDE are constructed. No analytic symbol certificate is input.
Codex AI; attributed real solve and bilinear jets reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set CalderonN CalderonPatch CalderonPatch.BoundaryLayer
open WeightedCalderon.WeakProblem WeightedCalderon.ConductivityMetric
open WeightedCalderon.DistributionRegularity
open scoped ContDiff Topology Distributions
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}
local instance : NeZero (n+1) := ⟨by omega⟩
local instance : Fact (0<n+1) := ⟨by omega⟩

theorem exists_actual_normal_drift_complex_poisson_dephased_conormal_correction
    (D : SmoothBoundedDomain (n+1))
    (A : MetricField (n+1)) (hA : SmoothMetric univ A)
    (Ψ : OpenPartialHomeomorph (X (n+1)) (X (n+1)))
    (hΨ : ContDiff ℝ ∞ Ψ)
    (hΨi : ContDiff ℝ ∞ Ψ.symm)
    (hSide : ∀ z∈Ψ.source,Ψ z∈(D.carrier : Set (X (n+1))) ↔ 0<z 0)
    (hG : SmoothMetric Ψ.source (pullbackMetric (matrixPrincipalMetric A) Ψ))
    (hNorm : HasNormalMetricBlock 0
      (pullbackMetric (matrixPrincipalMetric A) Ψ) Ψ.source)
    {K₀ : Set (X n × X n)} (hK₀ : IsClosed K₀)
    (hK₀U : K₀⊆actualMetricLayerBase Ψ.source)
    (a : X n × X n → ℂ)
    (ha : ContDiffOn ℝ ∞ a (actualMetricLayerBase Ψ.source))
    (ha0 : ∀ q∉K₀,a q=0)
    {K : Set (X n)} (hK : IsCompact K) (hProj : ∀ q∈K₀,q.2∈K)
    (η : ContDiffBump (0 : ℝ))
    (hTube : K ×ˢ Icc (-η.rOut) η.rOut⊆signedLayerCoordinates ⁻¹' Ψ.source)
    {F : Set (X n)} (hF : IsCompact F) (hF0 : ∀ ν∈F,ν≠0)
    {Y : Set (X n)} (hY : IsCompact Y)
    (hYFace : ∀ y∈Y,signedLayerCoordinates (y,(0:ℝ))∈Ψ.source)
    (R N : ℕ) :
    let B := actualNormalDriftParametricLayerCoefficients Ψ.open_source
      (pullbackMetric (matrixPrincipalMetric A) Ψ) hG
      (matrixChartFirstCoefficient A Ψ)
      (matrixChartFirstCoefficient_contDiffOn A hA Ψ hΨ hΨi hG)
    let τ (h : ℝ) := physicalParametricLayerTrial B Ψ a η
      (ParametricLayerCoefficients.planePhase (fun ν : X n => ν))
        ((R+N)+2*((N+1)+(N+1)+(n+1)+1)+1) h
    ∃ (α : ℝ)
      (hUE : SobolevSpace.GraphSpace.AEUniformlyElliptic
        (w1MatrixBase (globalSmoothTensorGraph D A hA 1)) α)
      (C : ℝ),0≤C ∧ ∀ h : ℝ,0<h → h≤1 →
        ∃ (Wr : PhysicalPoissonComponent D A hA hUE Ψ (τ h) Complex.reCLM)
          (Wi : PhysicalPoissonComponent D A hA hUE Ψ (τ h) Complex.imCLM),
          ContDiffOn ℝ ∞ (physicalComplexCorrectionConormal D A Ψ Wr.correction Wi.correction)
            ((univ : Set (X n)) ×ˢ {y | signedLayerCoordinates (y,(0:ℝ))∈Ψ.source}) ∧
          ∀ ν∈F,∀ y∈Y,∀ j≤N,
            ‖iteratedFDeriv ℝ j (fun q => h • (physicalPlaneDephase h q*
              physicalComplexCorrectionConormal D A Ψ Wr.correction Wi.correction q)) (ν,y)‖≤C*h^R := by
  obtain ⟨α,hUE,C0,hC0,hAll⟩ := exists_actual_physical_normal_drift_poisson_conormal_trace_correction
    D A hA Ψ hΨ hΨi hSide hG hNorm hK₀ hK₀U a ha ha0 hK hProj η hTube
      hF hF0 hY hYFace (R+N) N
  let U := (univ : Set (X n)) ×ˢ {y | signedLayerCoordinates (y,(0:ℝ))∈Ψ.source}
  have hU : IsOpen U := isOpen_univ.prod (Ψ.open_source.preimage
    (signedLayerCoordinates.continuous.comp (continuous_id.prodMk continuous_const)))
  have hJU : (F ×ˢ Y)⊆U := fun q hq => ⟨mem_univ _,hYFace q.2 hq.2⟩
  obtain ⟨B0,hB0,hDephase⟩ := physical_dephased_rapid_jet_bound hU (hF.prod hY) hJU R N
  refine ⟨α,hUE,B0*(2*C0),by positivity,?_⟩
  intro h hh hh1
  obtain ⟨vr,φr,ψr,hvr,hφr,hψr,hSr,hFr,hPr,hJr,hRr,hCr,hBr⟩ :=
    hAll h hh hh1 Complex.reCLM (Or.inl rfl)
  obtain ⟨vi,φi,ψi,hvi,hφi,hψi,hSi,hFi,hPi,hJi,hRi,hCi,hBi⟩ :=
    hAll h hh hh1 Complex.imCLM (Or.inr rfl)
  let Wr : PhysicalPoissonComponent D A hA hUE Ψ _ Complex.reCLM :=
    ⟨vr,φr,ψr,hvr,hφr,hψr,hSr,hFr,hPr,hJr,hRr,hCr⟩
  let Wi : PhysicalPoissonComponent D A hA hUE Ψ _ Complex.imCLM :=
    ⟨vi,φi,ψi,hvi,hφi,hψi,hSi,hFi,hPi,hJi,hRi,hCi⟩
  have hSmooth := realImagPair_contDiffOn hCr hCi
  refine ⟨Wr,Wi,hSmooth,?_⟩
  have hE : ∀ q∈F ×ˢ Y,∀ j≤N,
      ‖iteratedFDeriv ℝ j (physicalComplexCorrectionConormal D A Ψ vr vi) q‖≤(2*C0)*h^(R+N) := by
    intro q hq j hj
    exact (realImagPair_jet_bound
      (hCr.contDiffAt (hU.mem_nhds (hJU hq)))
      (hCi.contDiffAt (hU.mem_nhds (hJU hq))) j (C0*h^(R+N))
        (hBr q.1 hq.1 q.2 hq.2 j hj) (hBi q.1 hq.1 q.2 hq.2 j hj)).trans_eq (by ring)
  intro ν hν y hy j hj
  exact (hDephase h (2*C0) hh hh1 (by positivity)
    (physicalComplexCorrectionConormal D A Ψ vr vi) hSmooth hE (ν,y) ⟨hν,hy⟩ j hj).trans_eq (by ring)

end WeightedCalderon.GreenSource
