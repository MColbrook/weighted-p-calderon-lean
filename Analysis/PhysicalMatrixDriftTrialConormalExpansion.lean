module
public import PhysicalMatrixDriftComplexConormalAlgebra
public import PhysicalPoissonComponent
public import ParametricPhysicalNormalTrace

/-! Exact finite expansion of the TRUE physical conormal of the actual trial.
The metric/density factor and intrinsic outward normal are present literally.
This is an identity for the real/imaginary physical flux pair, not wave energy.
Codex AI; attributed actual transport trace reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set CalderonN CalderonPatch CalderonPatch.BoundaryLayer
open WeightedCalderon.WeakProblem WeightedCalderon.ConductivityMetric
open WeightedCalderon.DistributionRegularity
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}
local instance : NeZero (n+1) := ⟨by omega⟩

def physicalMatrixTraceCoefficient
    (E : OpenPartialHomeomorph (X (n+1)) (X (n+1))) (A : MetricField (n+1))
    {U : Set (X n × X n)} (B : ParametricLayerCoefficients (n := n) U)
    (a : X n × X n → ℂ) (j : ℕ) (q : X n × X n) : ℂ :=
  (-matrixNormalPhysicalFluxFactor E A (signedLayerCoordinates (q.2,0)) : ℝ)*
    B.traceCoefficient a j q

theorem physical_matrix_drift_trial_conormal_finite_expansion
    (D : SmoothBoundedDomain (n+1))
    (A : MetricField (n+1)) (hA : SmoothMetric univ A)
    (E : OpenPartialHomeomorph (X (n+1)) (X (n+1)))
    (hE : ContDiff ℝ ∞ E) (hEi : ContDiff ℝ ∞ E.symm)
    (hG : SmoothMetric E.source (pullbackMetric (matrixPrincipalMetric A) E))
    (hN : HasNormalMetricBlock 0 (pullbackMetric (matrixPrincipalMetric A) E) E.source)
    (hSide : ∀ z∈E.source,E z∈(D.carrier : Set (X (n+1))) ↔ 0<z 0)
    {U : Set (X n × X n)} (B : ParametricLayerCoefficients (n := n) U)
    (a : X n × X n → ℂ) (η : ContDiffBump (0:ℝ)) (M : ℕ)
    (h : ℝ) (hh : h≠0)
    (hτ : ∀ ν,ContDiff ℝ ∞ (fun x => physicalParametricLayerTrial B E a η
      (ParametricLayerCoefficients.planePhase (fun ξ : X n => ξ)) M h (ν,x)))
    {q : X n × X n} (hq : signedLayerCoordinates (q.2,(0:ℝ))∈E.source) :
    h • (physicalPlaneDephase h q*physicalComplexCorrectionConormal D A E
      (fun ν x => (physicalParametricLayerTrial B E a η
        (ParametricLayerCoefficients.planePhase (fun ξ : X n => ξ)) M h (ν,x)).re)
      (fun ν x => (physicalParametricLayerTrial B E a η
        (ParametricLayerCoefficients.planePhase (fun ξ : X n => ξ)) M h (ν,x)).im) q)=
      ∑ j∈Finset.range (M+1),(h:ℂ)^j*
        physicalMatrixTraceCoefficient E A B a j q := by
  let τ := physicalParametricLayerTrial B E a η
    (ParametricLayerCoefficients.planePhase (fun ξ : X n => ξ)) M h
  have hFlux := physicalComplexConormal_eq_matrix_factor_deriv D A hA E hE hEi hG hN hSide τ hτ hq
  have hTrace := physicalParametricLayerTrial_dephased_normal_trace B E a η
    (ParametricLayerCoefficients.planePhase (fun ξ : X n => ξ)) M h q.1 hq
  let c := -matrixNormalPhysicalFluxFactor E A
    (signedLayerCoordinates (q.2,0))
  let d := deriv (fun t : ℝ => τ (q.1,E (signedLayerCoordinates (q.2,t)))) 0
  change physicalPlaneDephase h q*d=∑ j∈Finset.range (M+1),
    ((h:ℂ)^j/(h:ℂ))*B.traceCoefficient a j q at hTrace
  change h • (physicalPlaneDephase h q*realImagPair _ _ q)=_
  rw [hFlux]
  change (h:ℂ)*(physicalPlaneDephase h q*((c:ℂ)*d))=_
  calc
    _ = ((c:ℂ)*(h:ℂ))*(physicalPlaneDephase h q*d) := by ring
    _ = ((c:ℂ)*(h:ℂ))*∑ j∈Finset.range (M+1),((h:ℂ)^j/(h:ℂ))*B.traceCoefficient a j q := by
      rw [hTrace]
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      dsimp only [physicalMatrixTraceCoefficient,c]
      have hz : (h:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hh
      field_simp

end WeightedCalderon.GreenSource
