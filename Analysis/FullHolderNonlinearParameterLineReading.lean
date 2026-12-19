module
public import FullHolderNonlinearDirichletMap
public import ActualBanachParameterLineEvaluation
public import FullHolderScalarEvaluation
/-! Actual scalar observations of the nonlinear model's parameter
derivative, with its C1 property proved internally. The full jet-space
instances are fixed here before native PDE source applications. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.HolderBanach
open Set
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000
variable (X : Type*) [MetricSpace X] [Nonempty X]
variable (n : ℕ) (r : EuclideanSpace ℝ (Fin n) → X)
variable (U : Set (EuclideanSpace ℝ (Fin n))) (hU : IsOpen U) (a : ℝ) (B : Set X)

theorem holderDirichletMap_parameter_line_reading
    (p : ℝ) (f0 : FullHolder2 X n r U hU a)
    (inv0 pow0 pow1 : HolderScalar X a) (coefficient : FullHolder1 X n r U hU a)
    (v : fullHolder2ZeroBoundary X n r U hU a B) (x : X) :
    HasDerivAt
      (fun t : ℝ => holderScalarValue X
        (holderNonlinearDirichletMap X n r U hU a B p f0 inv0 pow0 pow1 (coefficient,t • v)) x)
      (holderScalarValue X
        (actualSecondVariableDerivative
          (holderNonlinearDirichletMap X n r U hU a B p f0 inv0 pow0 pow1)
          (coefficient,0) v) x) 0 := by
  have hFD := holderNonlinearDirichletMap_contDiffAt_background
    X n r U hU a B p f0 inv0 pow0 pow1 coefficient
  have h := actual_second_variable_parameter_line_derivative_reading
    (holderNonlinearDirichletMap X n r U hU a B p f0 inv0 pow0 pow1)
    coefficient v (holderScalarEvalCLM X a x)
    (hFD.differentiableAt (by simp)).hasFDerivAt
  simpa only [holderScalarEvalCLM_apply] using h

end WeightedCalderon.HolderBanach
end
