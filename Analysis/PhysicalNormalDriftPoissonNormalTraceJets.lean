module
public import PhysicalNormalDriftPoissonJointClosureJets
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

theorem exists_actual_physical_normal_drift_poisson_normal_trace_correction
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
        ContDiffOn ℝ ∞ (physicalFamilyNormalTrace Ψ (fun q : X n × X (n+1) => v q.1 q.2))
          ((univ : Set (X n)) ×ˢ {y | signedLayerCoordinates (y,(0:ℝ))∈Ψ.source}) ∧
        ∀ ν∈F,∀ y∈Y,∀ j≤N,
          ‖iteratedFDeriv ℝ j
            (physicalFamilyNormalTrace Ψ (fun q : X n × X (n+1) => v q.1 q.2)) (ν,y)‖≤C*h^R := by
  obtain ⟨α,hUE,C0,hC0,hAll⟩ := exists_actual_physical_normal_drift_poisson_joint_closure_correction
    D A hA Ψ hΨ hΨi hSide hG hNorm
    hK₀ hK₀U a ha ha0 hK hProj η hTube hF hF0 R (N+1)
  have hJ : IsCompact (F ×ˢ Y) := hF.prod hY
  have hJU : (F ×ˢ Y)⊆(univ : Set (X n)) ×ˢ
      {y | signedLayerCoordinates (y,(0:ℝ))∈Ψ.source} :=
    fun q hq => ⟨mem_univ _,hYFace q.2 hq.2⟩
  obtain ⟨A0,hA0,hRead⟩ := exists_closed_product_physical_normal_trace_jet_budget
    D Ψ hΨ hSide hJ hJU N
  have hSideInv : ∀ x∈Ψ.symm.source,
      x∈(D.carrier : Set (X (n+1))) ↔ 0<Ψ.symm x 0 := by
    intro x hx
    simpa only [Ψ.right_inv hx] using hSide (Ψ.symm x) (Ψ.map_target hx)
  have hFace (y : X n) (hy : y∈Y) : Ψ (signedLayerCoordinates (y,0))∈
      closure (D.carrier : Set (X (n+1))) :=
    frontier_subset_closure (inverse_chart_face_mem_frontier
      (D.carrier : Set (X (n+1))) Ψ.symm 0 hSideInv
      (signedLayerCoordinates (y,0)) ⟨hYFace y hy,signedLayerCoordinates_height (y,0)⟩)
  refine ⟨α,hUE,A0*C0,mul_nonneg hA0 hC0,?_⟩
  intro h hh hh1 L hL
  obtain ⟨v,φ,ψ,hv,hφ,hψ,hState,hFaceψ,hPDE,hJets,hRel,hBounds⟩ := hAll h hh hh1 L hL
  have hReadout := hRead (fun q : X n × X (n+1) => v q.1 q.2) hRel
    (fun ν => (hv ν).1) C0 (h^R) hC0 (pow_nonneg hh.le _)
    (fun q hq i hi => hBounds q.1 hq.1 i hi _ (hFace q.2 hq.2))
  refine ⟨v,φ,ψ,hv,hφ,hψ,hState,hFaceψ,hPDE,hJets,hRel,hReadout.1,?_⟩
  intro ν hν y hy j hj
  exact (hReadout.2 (ν,y) ⟨hν,hy⟩ j hj).trans_eq (by ring)

end WeightedCalderon.GreenSource
