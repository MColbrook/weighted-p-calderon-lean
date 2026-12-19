module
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

theorem exists_actual_physical_normal_drift_poisson_correction_all_orders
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
    (R J N : ℕ) :
    let B := actualNormalDriftParametricLayerCoefficients Ψ.open_source
      (pullbackMetric (matrixPrincipalMetric A) Ψ) hG
      (matrixChartFirstCoefficient A Ψ)
      (matrixChartFirstCoefficient_contDiffOn A hA Ψ hΨ hΨi hG)
    let τ (h : ℝ) := physicalParametricLayerTrial B Ψ a η
      (ParametricLayerCoefficients.planePhase (fun ν : X n => ν))
        (R+2*(N+J+(n+1)+1)+1) h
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
        ∀ k≤J,∀ ν∈F,∀ j≤N,∀ x∈closure (D.carrier : Set (X (n+1))),
          ‖iteratedFDeriv ℝ j (fun s : X n => iteratedFDeriv ℝ k (v s) x) ν‖≤C*h^R := by
  let B := actualNormalDriftParametricLayerCoefficients Ψ.open_source
    (pullbackMetric (matrixPrincipalMetric A) Ψ) hG
    (matrixChartFirstCoefficient A Ψ)
    (matrixChartFirstCoefficient_contDiffOn A hA Ψ hΨ hΨi hG)
  let phase := ParametricLayerCoefficients.planePhase (fun ν : X n => ν)
  let T := N+J+(n+1)+1
  let M := R+2*T+1
  let τ (h : ℝ) := physicalParametricLayerTrial B Ψ a η phase M h
  let Kp := Ψ '' (signedLayerCoordinates '' (K ×ˢ Icc (-η.rOut) η.rOut))
  obtain ⟨α,hUE,hPoint⟩ := exists_actual_smoothMatrix_shared_ellipticity D A hA
  obtain ⟨CS,hCS,hSolve⟩ := exists_actual_parametric_matrix_poisson_family_on_domain
    (P := X n) D A hA hUE hPoint univ isOpen_univ (subset_univ _)
  obtain ⟨CF,hCF,hForce⟩ := physicalParametricNormalDriftTrial_actual_forcing_rapid_closure_jets
    (D.carrier : Set (X (n+1))) A hA Ψ hΨ hΨi hSide hG hNorm
    hK₀ hK₀U a ha ha0 hK hProj η hTube hF hF0 R T
  let CL : ℝ := ‖Complex.reCLM‖+‖Complex.imCLM‖
  have hCL : 0 ≤ CL := add_nonneg (norm_nonneg _) (norm_nonneg _)
  refine ⟨α,hUE,(Finset.range (J+1)).sum CS*(CL*CF),
    mul_nonneg (Finset.sum_nonneg (fun r _ => hCS r)) (mul_nonneg hCL hCF),?_⟩
  intro h hh hh1 L hL
  have hLn : ‖L‖≤CL := by
    rcases hL with rfl|rfl
    · exact le_add_of_nonneg_right (norm_nonneg _)
    · exact le_add_of_nonneg_left (norm_nonneg _)
  have hPhase : ContDiff ℝ ∞ phase :=
    ParametricLayerCoefficients.planePhase_contDiff contDiff_id
  have hTrial := physicalParametricLayerTrial_joint_smooth_and_support
    (actualMetricLayerBase_open Ψ.open_source) B hK₀ hK₀U a ha ha0
    Ψ hΨi.contDiffOn hK hProj η hTube phase hPhase M h
  have hτ : ContDiff ℝ ∞ (τ h) := hTrial.1
  have hKp : IsCompact Kp := hTrial.2.1
  let τL : X n × X (n+1) → ℝ := fun q => L (τ h q)
  have hτL : ContDiff ℝ ∞ τL := L.contDiff.comp hτ
  have hSupp : ∀ ν x,x∉Kp → τL (ν,x)=0 := by
    intro ν x hx
    have ht : x∉tsupport (fun y => τ h (ν,y)) := fun hm => hx (hTrial.2.2 ν hm)
    have hz := image_eq_zero_of_notMem_tsupport ht
    change L (τ h (ν,x))=0
    rw [hz,map_zero]
  let φ := compactParametricBoundaryTest τL hτL Kp hKp hSupp
  obtain ⟨v,ψ,hv,hψ,hState,hFace,hPDE,hJets,hBounds⟩ := hSolve τL hτL Kp hKp hSupp
  refine ⟨v,φ,ψ,(fun ν => ⟨(hv ν).1,(hv ν).2.1⟩),
    (fun _ _ => rfl),hψ,hState,hFace,hPDE,hJets,?_⟩
  intro k hk ν hν j hj x hx
  let f : X n × X (n+1) → ℝ := fun q => matrixBoundaryForcing A hA (φ q.1) q.2
  let fC := complexMatrixResidual A (τ h)
  have hfC : ContDiff ℝ ∞ fC := complexMatrixResidual_joint_contDiff A hA (τ h) hτ
  have hf : ContDiff ℝ ∞ f :=
    compactParametricBoundaryForcing_joint_smooth A hA τL hτL Kp hKp hSupp
  have hfEq : f=L ∘ fC := by
    funext q
    rcases hL with rfl|rfl
    · rw [show f q=matrixBoundaryForcing A hA (φ q.1) q.2 from rfl,
        matrixBoundaryForcing_eq_negativeLop]
      rfl
    · rw [show f q=matrixBoundaryForcing A hA (φ q.1) q.2 from rfl,
        matrixBoundaryForcing_eq_negativeLop]
      rfl
  have hBudget : ∀ r≤N,∀ l≤k+(n+1)+1,∀ y∈(D.carrier : Set (X (n+1))),
      ‖iteratedFDeriv ℝ r
        (fun s : X n => iteratedFDeriv ℝ l
          (fun z => matrixBoundaryForcing A hA (φ s) z) y) ν‖≤(CL*CF)*h^R := by
    intro r hr l hl y hy
    have hCfull : ‖iteratedFDeriv ℝ (r+l) fC (ν,y)‖≤CF*h^R :=
      hForce h hh hh1 ν hν y (subset_closure hy) (r+l) (by dsimp [T];omega)
    have hReal : ‖iteratedFDeriv ℝ (r+l) f (ν,y)‖≤‖L‖*(CF*h^R) := by
      rw [hfEq]
      exact (L.norm_iteratedFDeriv_comp_left hfC.contDiffAt
        (by simp : ((r+l : ℕ) : ℕ∞ω)≤(∞ : ℕ∞ω))).trans
        (mul_le_mul_of_nonneg_left hCfull (norm_nonneg _))
    have hMixed := ShrinkingSpheres.norm_iteratedFDeriv_parameter_spatial_jet_le
      f hf ν y r l
    exact hMixed.trans (hReal.trans
      ((mul_le_mul_of_nonneg_right hLn (mul_nonneg hCF (pow_nonneg hh.le _))).trans_eq
        (by ring)))
  have H := hBounds k N ν ((CL*CF)*h^R)
    (mul_nonneg (mul_nonneg hCL hCF) (pow_nonneg hh.le _)) hBudget j hj x hx
  have hCSle : CS k≤(Finset.range (J+1)).sum CS :=
    Finset.single_le_sum (fun r _ => hCS r) (Finset.mem_range.mpr (by omega))
  exact H.trans ((mul_le_mul_of_nonneg_right hCSle
    (mul_nonneg (mul_nonneg hCL hCF) (pow_nonneg hh.le _))).trans_eq (by ring))

end WeightedCalderon.GreenSource
