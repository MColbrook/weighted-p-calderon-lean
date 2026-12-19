module
public import ActualFrequencyCutoffAmplitude
public import CanonicalMatrixConormalUniqueness
public import PhysicalLayerBoundaryDatumInvariance

/-! ALL actual physical layer orders/scales share the SAME canonical smooth
Dirichlet response at the scaled physical frequency. The explicit cutoff
amplitude discharges frequency invariance; true weak uniqueness also removes
the ellipticity-witness choice. Consequently ALL ordinary closure jets and the
TRUE physical conormal readout agree. Codex AI;
actual full-boundary trial trace, source uniqueness and flux identities reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set CalderonN CalderonPatch CalderonPatch.BoundaryLayer
open WeightedCalderon.WeakProblem WeightedCalderon.ConductivityMetric
open WeightedCalderon.DistributionRegularity
open scoped ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}
local instance : NeZero (n+1) := ⟨by omega⟩

theorem actual_physical_layer_canonical_scaled_response
    (D : SmoothBoundedDomain (n+1))
    (A : MetricField (n+1)) (hA : SmoothMetric univ A)
    {α β : ℝ}
    (hUE₁ : SobolevSpace.GraphSpace.AEUniformlyElliptic
      (w1MatrixBase (globalSmoothTensorGraph D A hA 1)) α)
    (hUE₂ : SobolevSpace.GraphSpace.AEUniformlyElliptic
      (w1MatrixBase (globalSmoothTensorGraph D A hA 1)) β)
    (Ψ : OpenPartialHomeomorph (X (n+1)) (X (n+1)))
    (hSide : ∀ z∈Ψ.source,Ψ z∈(D.carrier : Set (X (n+1))) ↔ 0<z 0)
    (hG : SmoothMetric Ψ.source (pullbackMetric (conductivityMetricField A) Ψ))
    (χ : ContDiffBump (0 : X n)) (ζ : X n → ℂ) (η : ContDiffBump (0:ℝ))
    (M M' : ℕ) (ν : X n) (hν : χ.rOut≤‖ν‖)
    (h : ℝ) (hh : 0<h) (hh1 : h≤1) (L : ℂ →L[ℝ] ℝ)
    (φ₁ φ₂ ψ₁ ψ₂ : 𝓓((⊤ : TopologicalSpace.Opens (X (n+1))),ℝ))
    (hφ₁ : ∀ x,φ₁ x=L (physicalParametricLayerTrial
      (actualMetricParametricLayerCoefficients Ψ.open_source
        (pullbackMetric (conductivityMetricField A) Ψ) hG)
      Ψ (frequencyCutoffAmplitude χ ζ) η
      (ParametricLayerCoefficients.planePhase (fun ξ : X n => ξ)) M h (ν,x)))
    (hφ₂ : ∀ x,φ₂ x=L (physicalParametricLayerTrial
      (actualMetricParametricLayerCoefficients Ψ.open_source
        (pullbackMetric (conductivityMetricField A) Ψ) hG)
      Ψ (frequencyCutoffAmplitude χ ζ) η
      (ParametricLayerCoefficients.planePhase (fun ξ : X n => ξ)) M' 1 (h⁻¹ • ν,x)))
    (hState₁ : compactBoundaryLift D ψ₁=matrixBoundaryDirichletState D A hA hUE₁ φ₁)
    (hState₂ : compactBoundaryLift D ψ₂=matrixBoundaryDirichletState D A hA hUE₂ φ₂) :
    (∀ k,EqOn (iteratedFDeriv ℝ k ψ₁.toFun) (iteratedFDeriv ℝ k ψ₂.toFun)
      (closure (D.carrier : Set (X (n+1))))) ∧
    (letI := D.geometricAtlas;
      EqOn (SobolevSpace.Trace.C1.normalFlux (Ω := D.carrier) (classicalSmoothMatrixFlux A ψ₁.toFun))
        (SobolevSpace.Trace.C1.normalFlux (Ω := D.carrier) (classicalSmoothMatrixFlux A ψ₂.toFun))
        (frontier (D.carrier : Set (X (n+1))))) := by
  let B := actualMetricParametricLayerCoefficients Ψ.open_source
    (pullbackMetric (conductivityMetricField A) Ψ) hG
  have hScale := physicalParametricLayerTrial_frontier_frequency_scaling
    (D.carrier : Set (X (n+1))) D.carrier.isOpen Ψ hSide B
    (frequencyCutoffAmplitude χ ζ) η M M' h ν
    (frequencyCutoffAmplitude_inward_scaling χ ζ ν hν h hh hh1)
  have hBoundary : EqOn φ₁.toFun φ₂.toFun (frontier (D.carrier : Set (X (n+1)))) := by
    intro x hx
    simpa only [TestFunction.toFun_eq_coe] using
      (hφ₁ x).trans ((congrArg L (hScale hx)).trans (hφ₂ x).symm)
  have hState : compactBoundaryLift D ψ₁=compactBoundaryLift D ψ₂ :=
    (hState₁.trans (matrixBoundaryDirichletState_eq_of_boundary_values_any_ellipticity_witness
      D A hA hUE₁ hUE₂ φ₁ φ₂ hBoundary)).trans hState₂.symm
  exact ⟨compactBoundaryLift_eq_implies_all_classical_closure_jets D ψ₁ ψ₂ hState,
    compactBoundaryLift_eq_implies_physicalConormal_eq_on_frontier D A ψ₁ ψ₂ hState⟩

end WeightedCalderon.GreenSource
