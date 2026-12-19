module
public import PoissonCorrectionClosedProductSmoothness
public import PhysicalNormalDriftPoissonAllOrders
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

theorem exists_actual_physical_normal_drift_poisson_joint_closure_correction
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
    (R N : ℕ) :
    let B := actualNormalDriftParametricLayerCoefficients Ψ.open_source
      (pullbackMetric (matrixPrincipalMetric A) Ψ) hG
      (matrixChartFirstCoefficient A Ψ)
      (matrixChartFirstCoefficient_contDiffOn A hA Ψ hΨ hΨi hG)
    let τ (h : ℝ) := physicalParametricLayerTrial B Ψ a η
      (ParametricLayerCoefficients.planePhase (fun ν : X n => ν))
        (R+2*(N+N+(n+1)+1)+1) h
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
        ∀ ν∈F,∀ j≤N,∀ x∈closure (D.carrier : Set (X (n+1))),
          ‖iteratedFDerivWithin ℝ j (fun q : X n × X (n+1) => v q.1 q.2)
            ((univ : Set (X n)) ×ˢ closure (D.carrier : Set (X (n+1)))) (ν,x)‖≤C*h^R := by
  let B := actualNormalDriftParametricLayerCoefficients Ψ.open_source
    (pullbackMetric (matrixPrincipalMetric A) Ψ) hG
    (matrixChartFirstCoefficient A Ψ)
    (matrixChartFirstCoefficient_contDiffOn A hA Ψ hΨ hΨi hG)
  let phase := ParametricLayerCoefficients.planePhase (fun ν : X n => ν)
  let M := R+2*(N+N+(n+1)+1)+1
  let τ (h : ℝ) := physicalParametricLayerTrial B Ψ a η phase M h
  obtain ⟨α,hUE,C,hC,hAll⟩ := exists_actual_physical_normal_drift_poisson_correction_all_orders
    D A hA Ψ hΨ hΨi hSide hG hNorm hK₀ hK₀U a ha ha0 hK hProj η hTube hF hF0 R N N
  refine ⟨α,hUE,(2:ℝ)^N*C,mul_nonneg (pow_nonneg (by norm_num) N) hC,?_⟩
  intro h hh hh1 L hL
  obtain ⟨v,φ,ψ,hv,hφ,hψ,hState,hFace,hPDE,hJets,hBounds⟩ := hAll h hh hh1 L hL
  have hPhase : ContDiff ℝ ∞ phase :=
    ParametricLayerCoefficients.planePhase_contDiff contDiff_id
  have hTrial := physicalParametricLayerTrial_joint_smooth_and_support
    (actualMetricLayerBase_open Ψ.open_source) B hK₀ hK₀U a ha ha0
    Ψ hΨi.contDiffOn hK hProj η hTube phase hPhase M h
  let τL : X n × X (n+1) → ℝ := fun q => L (τ h q)
  have hτL : ContDiff ℝ ∞ τL := L.contDiff.comp hTrial.1
  have hRel := poissonCorrection_closed_product_joint_smooth D τL hτL v ψ hψ (hJets 0)
  refine ⟨v,φ,ψ,hv,hφ,hψ,hState,hFace,hPDE,hJets,hRel,?_⟩
  intro ν hν j hj x hx
  have hM : 0≤C*h^R := mul_nonneg hC (pow_nonneg hh.le _)
  have H := norm_closed_product_joint_jet_le_mixed D.carrier.isOpen
    (smoothDomain_uniqueDiffOn_closure D) (fun q : X n × X (n+1) => v q.1 q.2)
    hRel ν j hM (fun y hy r hr l hl =>
      hBounds l (hl.trans hj) ν hν r (hr.trans hj) y hy) x hx
  calc
    _ ≤ (2:ℝ)^j*(C*h^R) := H
    _ ≤ (2:ℝ)^N*(C*h^R) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) hM
    _ = _ := by ring

end WeightedCalderon.GreenSource
