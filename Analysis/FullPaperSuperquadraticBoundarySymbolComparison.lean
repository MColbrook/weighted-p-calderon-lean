module
public import FullPaperNativeBoundaryComparisonBridge
public import FullPaperSuperquadraticVariationFormIdentification
public import ActualPhysicalDNSmoothingOperator
/-! The SAME superquadratic variational boundary form has the full comparison
kernel and common complete symbols for ANY matching smooth SPD matrix.
Every actual smoothing/operator hypothesis is constructed internally. -/
@[expose] public noncomputable section
namespace PalomarPaper
open Set MeasureTheory WeightedCalderon SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open WeightedCalderon.SuperquadraticSource
open scoped ContDiff ENNReal Sobolev Distributions
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
local instance : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩

theorem superquadratic_variation_has_classical_boundary_comparison
    (D : SmoothBoundedDomain (m+1)) (hp : 2<p)
    (gamma : Space (m+1)→ℝ) (a : Space (m+1)→Space (m+1))
    (hgamma : SmoothPositiveWeight D.carrier gamma)
    (ha : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
    (f0 : Space (m+1)→ℝ)
    (B : (frontier (D.carrier : Set (Space (m+1)))→ℝ)→
      (frontier (D.carrier : Set (Space (m+1)))→ℝ)→ℝ)
    (hVariation : HasFullWeightedBoundaryVariation D p gamma f0 a B) :
    HasClassicalBoundaryComparison D p gamma a B univ (fun _=>1) := by
  let Ds := toSourceDomain D
  let T := actualSuperquadraticDataForm Ds hp gamma a hgamma ha
  have hSym : ∀ F G,T F G=T G F := by
    intro F G
    dsimp only [T]
    rw [PhysicalExterior.actualSuperquadraticDataForm_eq_projected]
    exact HilbertBoundary.boundaryForm_symmetric _ _ _
  have hEq := superquadratic_variation_form_eq_native D hp gamma a hgamma ha f0 B hVariation
  apply classical_boundary_comparison_of_native_differences
    D p gamma a B univ (fun _=>1) T hSym hEq
  intro A hA U hU hMatch theta hSupp hNon _hEta
  have hMatchNative : EqOn A
      (fun x i j => LinearizedLocal.coefficient p gamma a i j x)
      ((D.carrier : Set (Space (m+1)))∩U) := by
    simpa only [linearizedConductivity_eq_source,
      ConductivityMetric.linearizedConductivity] using! hMatch
  obtain ⟨alpha,hUE,K,hK,hKc,_hZero,hDiff,_hReading⟩ :=
    exists_actual_physical_DN_difference_full_smoothing_realization
      Ds hp gamma a hgamma ha U hU A hA hMatchNative theta hNon
        (fun x hx => (hSupp hx).1)
  refine ⟨alpha,hUE,K,hK,hKc,?_⟩
  simpa only [T,actualSuperquadraticDataForm] using! hDiff

end PalomarPaper
end
