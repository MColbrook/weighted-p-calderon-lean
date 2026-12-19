module
public import PhysicalNormalDriftPoissonResponseAlgebra
public import ActualNormalDriftComplexPoissonConormalCorrection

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

theorem exists_actual_normal_drift_physical_poisson_conormal_full_finite_expansion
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
    let M := (R+N)+2*((N+1)+(N+1)+(n+1)+1)+1
    let τ (h : ℝ) := physicalParametricLayerTrial B Ψ a η
      (ParametricLayerCoefficients.planePhase (fun ν : X n => ν)) M h
    ∃ (α : ℝ)
      (hUE : SobolevSpace.GraphSpace.AEUniformlyElliptic
        (w1MatrixBase (globalSmoothTensorGraph D A hA 1)) α)
      (C : ℝ),0≤C ∧ ∀ h : ℝ,0<h → h≤1 →
        ∃ (Wr : PhysicalPoissonComponent D A hA hUE Ψ (τ h) Complex.reCLM)
          (Wi : PhysicalPoissonComponent D A hA hUE Ψ (τ h) Complex.imCLM),
          ∀ ν∈F,∀ y∈Y,∀ j≤N,
            ‖iteratedFDeriv ℝ j (fun q =>
              h • (physicalPlaneDephase h q*
                physicalPairSolutionConormal D A Ψ Wr.solution Wi.solution q)-
              ∑ k∈Finset.range (M+1),(h:ℂ)^k*
                physicalMatrixTraceCoefficient Ψ A B a k q) (ν,y)‖≤C*h^R := by
  dsimp only
  let B := actualNormalDriftParametricLayerCoefficients Ψ.open_source
    (pullbackMetric (matrixPrincipalMetric A) Ψ) hG
    (matrixChartFirstCoefficient A Ψ)
    (matrixChartFirstCoefficient_contDiffOn A hA Ψ hΨ hΨi hG)
  let M := (R+N)+2*((N+1)+(N+1)+(n+1)+1)+1
  let τ (h : ℝ) := physicalParametricLayerTrial B Ψ a η
    (ParametricLayerCoefficients.planePhase (fun ν : X n => ν)) M h
  obtain ⟨α,hUE,C,hC,hAll⟩ := exists_actual_normal_drift_complex_poisson_dephased_conormal_correction
    D A hA Ψ hΨ hΨi hSide hG hNorm hK₀ hK₀U a ha ha0 hK hProj η hTube hF hF0 hY hYFace R N
  refine ⟨α,hUE,C,hC,?_⟩
  intro h hh hh1
  obtain ⟨Wr,Wi,hErrorSmooth,hBound⟩ := hAll h hh hh1
  refine ⟨Wr,Wi,?_⟩
  have hTrial := (physicalParametricLayerTrial_joint_smooth_and_support
    (actualMetricLayerBase_open Ψ.open_source) B hK₀ hK₀U a ha ha0
    Ψ hΨi.contDiffOn hK hProj η hTube
    (ParametricLayerCoefficients.planePhase (fun ν : X n => ν))
    (ParametricLayerCoefficients.planePhase_contDiff contDiff_id) M h).1
  have hSlice : ∀ ν,ContDiff ℝ ∞ (fun x => τ h (ν,x)) :=
    fun ν => hTrial.comp (contDiff_const.prodMk contDiff_id)
  let U := (univ : Set (X n)) ×ˢ {y | signedLayerCoordinates (y,(0:ℝ))∈Ψ.source}
  have hU : IsOpen U := isOpen_univ.prod (Ψ.open_source.preimage
    (signedLayerCoordinates.continuous.comp (continuous_id.prodMk continuous_const)))
  let f := fun q : X n × X n => h • (physicalPlaneDephase h q*
      physicalPairSolutionConormal D A Ψ Wr.solution Wi.solution q)-
    ∑ k∈Finset.range (M+1),(h:ℂ)^k*
      physicalMatrixTraceCoefficient Ψ A B a k q
  let e := fun q : X n × X n => h • (physicalPlaneDephase h q*
    physicalComplexCorrectionConormal D A Ψ Wr.correction Wi.correction q)
  have hEq : EqOn f (fun q => -e q) U := by
    intro q hq
    have hs := physicalPairSolutionConormal_matrix_eq_trial_sub D A hA Ψ hΨ hΨi hG hNorm hSide
      hUE (τ h) hSlice Wr Wi hq.2
    have ht := physical_matrix_drift_trial_conormal_finite_expansion D A hA Ψ hΨ hΨi hG hNorm hSide
      B a η M h hh.ne' hSlice hq.2
    dsimp only [f,e]
    rw [hs,mul_sub,smul_sub,ht]
    abel
  intro ν hν y hy j hj
  have hq : (ν,y)∈U := ⟨mem_univ _,hYFace y hy⟩
  have hGerm : f=ᶠ[nhds (ν,y)] (fun q => -e q) :=
    Filter.mem_of_superset (hU.mem_nhds hq) hEq
  change ‖iteratedFDeriv ℝ j f (ν,y)‖≤C*h^R
  rw [(hGerm.iteratedFDeriv ℝ j).eq_of_nhds]
  change ‖iteratedFDeriv ℝ j (-e) (ν,y)‖≤C*h^R
  rw [iteratedFDeriv_neg_apply,norm_neg]
  exact hBound ν hν y hy j hj

end WeightedCalderon.GreenSource
