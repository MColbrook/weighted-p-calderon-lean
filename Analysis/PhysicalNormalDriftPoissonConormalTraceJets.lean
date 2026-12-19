module
public import PhysicalMatrixNormalDriftConormalTrace
public import PhysicalNormalDriftPoissonNormalTraceJets
public import PhysicalNormalTraceJointJets
public import PhysicalParametricMatrixDriftForcingJets
public import DomainRestrictedMatrixPoisson
public import Proof.CalderonN.ParameterSpatialJetBounds

/-! The ACTUAL canonical comparison Poisson correction of the genuine compact
physical layers has arbitrary mixed frequency/spatial decay. The forcing is
constructed, not bounded by an assumed residual certificate. Global joint
smoothness is used for differentiation, and only actual-domain bounds are
used for the Sobolev/Morrey estimate. Both true real/imaginary components share
one constant before all scales/frequencies. Codex AI;
attributed actual Dirichlet, native layer and mixed-jet contraction proofs reused.
The final classical DN symbol still requires boundary flux/annular association. -/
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
local instance : Fact (0 < n+1) := ⟨by omega⟩

theorem exists_actual_physical_normal_drift_poisson_conormal_trace_correction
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
        (R+2*((N+1)+(N+1)+(n+1)+1)+1) h
    ∃ (α : ℝ)
      (hUE : SobolevSpace.GraphSpace.AEUniformlyElliptic
        (w1MatrixBase (globalSmoothTensorGraph D A hA 1)) α)
      (C : ℝ),0≤C ∧
      ∀ (h : ℝ),0<h → h≤1 →
      ∀ (L : ℂ →L[ℝ] ℝ),L=Complex.reCLM ∨ L=Complex.imCLM →
      ∃ (v : X n → X (n+1) → ℝ)
        (φ ψ : X n → 𝓓((⊤ : TopologicalSpace.Opens (X (n+1))),ℝ)),
        (∀ ν,ContDiff ℝ ∞ (v ν) ∧ HasCompactSupport (v ν)) ∧
        (∀ ν x,φ ν x=L (τ h (ν,x))) ∧
        (∀ ν x,ψ ν x=L (τ h (ν,x))-v ν x) ∧
        (∀ ν,compactBoundaryLift D (ψ ν)=matrixBoundaryDirichletState D A hA hUE (φ ν)) ∧
        (∀ ν,∀ x∈frontier (D.carrier : Set (X (n+1))),ψ ν x=L (τ h (ν,x))) ∧
        (∀ ν,∀ x∈(D.carrier : Set (X (n+1))),
          CalderonN.Elliptic.Lop (fun i j x => A x i j) (ψ ν).toFun x=0) ∧
        (∀ l,ContDiffOn ℝ ∞
          (fun z : X (n+1) × X n => iteratedFDeriv ℝ l (ψ z.2).toFun z.1)
          (closure (D.carrier : Set (X (n+1))) ×ˢ (univ : Set (X n)))) ∧
        ContDiffOn ℝ ∞ (fun q : X n × X (n+1) => v q.1 q.2)
          ((univ : Set (X n)) ×ˢ closure (D.carrier : Set (X (n+1)))) ∧
        ContDiffOn ℝ ∞ (physicalFamilyConormalTrace D A Ψ (fun q : X n × X (n+1) => v q.1 q.2))
          ((univ : Set (X n)) ×ˢ {y | signedLayerCoordinates (y,(0:ℝ))∈Ψ.source}) ∧
        ∀ ν∈F,∀ y∈Y,∀ j≤N,
          ‖iteratedFDeriv ℝ j
            (physicalFamilyConormalTrace D A Ψ (fun q : X n × X (n+1) => v q.1 q.2)) (ν,y)‖≤C*h^R := by
  obtain ⟨α,hUE,C0,hC0,hAll⟩ := exists_actual_physical_normal_drift_poisson_normal_trace_correction
    D A hA Ψ hΨ hΨi hSide hG hNorm
    hK₀ hK₀U a ha ha0 hK hProj η hTube hF hF0 hY hYFace R N
  let U := (univ : Set (X n)) ×ˢ {y | signedLayerCoordinates (y,(0:ℝ))∈Ψ.source}
  let Z := fun q : X n × X n => signedLayerCoordinates (q.2,(0:ℝ))
  let c := fun q : X n × X n =>
    -matrixNormalPhysicalFluxFactor Ψ A (Z q)
  have hZ : ContDiff ℝ ∞ Z :=
    signedLayerCoordinates.contDiff.comp (contDiff_snd.prodMk contDiff_const)
  have hc : ContDiffOn ℝ ∞ c U :=
    ((matrixNormalPhysicalFluxFactor_smooth_positive Ψ hΨ hΨi
      A hA hG).1.comp hZ.contDiffOn (fun q hq => hq.2)).neg
  have hU : IsOpen U := isOpen_univ.prod (Ψ.open_source.preimage
    (signedLayerCoordinates.continuous.comp (continuous_id.prodMk continuous_const)))
  have hJ : IsCompact (F ×ˢ Y) := hF.prod hY
  have hJU : (F ×ˢ Y)⊆U := fun q hq => ⟨mem_univ _,hYFace q.2 hq.2⟩
  obtain ⟨B,hB,hMul⟩ := exists_compact_closed_target_bilinear_readout_jet_budget
    hU hU.uniqueDiffOn hJ hJU (id : X n × X n → X n × X n)
    contDiff_id.contDiffOn (fun q hq => hq) c hc (ContinuousLinearMap.mul ℝ ℝ) N
  refine ⟨α,hUE,B*C0,mul_nonneg hB hC0,?_⟩
  intro h hh hh1 L hL
  obtain ⟨v,φ,ψ,hv,hφ,hψ,hState,hFaceψ,hPDE,hJets,hRel,hNormal,hBounds⟩ :=
    hAll h hh hh1 L hL
  let f := fun q : X n × X (n+1) => v q.1 q.2
  have he : EqOn (physicalFamilyConormalTrace D A Ψ f)
      (fun q => c q*physicalFamilyNormalTrace Ψ f q) U := by
    intro q hq
    exact physicalFamilyConormalTrace_eq_matrix_factor_normal D A hA Ψ hΨ hΨi
      hG hNorm hSide f (fun ν => (hv ν).1) hq.2
  have hSmooth : ContDiffOn ℝ ∞ (physicalFamilyConormalTrace D A Ψ f) U :=
    (hc.mul hNormal).congr he
  have hBudget := hMul (physicalFamilyNormalTrace Ψ f) hNormal C0 (h^R)
    hC0 (pow_nonneg hh.le _) (fun q hq i hi => by
      change ‖iteratedFDerivWithin ℝ i (physicalFamilyNormalTrace Ψ f) U q‖≤C0*h^R
      rw [iteratedFDerivWithin_of_isOpen i hU (hJU hq)]
      exact hBounds q.1 hq.1 q.2 hq.2 i hi)
  refine ⟨v,φ,ψ,hv,hφ,hψ,hState,hFaceψ,hPDE,hJets,hRel,hSmooth,?_⟩
  intro ν hν y hy j hj
  have hEq : physicalFamilyConormalTrace D A Ψ f=ᶠ[nhds (ν,y)]
      (fun q => c q*physicalFamilyNormalTrace Ψ f q) :=
    Filter.mem_of_superset (hU.mem_nhds (hJU ⟨hν,hy⟩)) he
  rw [(hEq.iteratedFDeriv ℝ j).eq_of_nhds]
  exact (hBudget (ν,y) ⟨hν,hy⟩ j hj).trans_eq (by ring)

end WeightedCalderon.GreenSource
