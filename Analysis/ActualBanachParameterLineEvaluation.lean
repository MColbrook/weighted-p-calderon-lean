module
public import ActualBanachParameterLineDerivative
/-! Actual scalar observations of the genuine Banach parameter derivative.
No operator formula or spatial regularity is assumed. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.HolderBanach
set_option autoImplicit false
variable {P V Y W : Type*}
variable [NormedAddCommGroup P] [NormedSpace ℝ P]
variable [NormedAddCommGroup V] [NormedSpace ℝ V]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem actual_second_variable_parameter_line_derivative_reading
    (f : P×V→Y) (p : P) (v : V) (L : Y→L[ℝ]W)
    (hf : HasFDerivAt f (fderiv ℝ f (p,0)) (p,0)) :
    HasDerivAt (fun t : ℝ => L (f (p,t • v)))
      (L (actualSecondVariableDerivative f (p,0) v)) 0 := by
  have h := L.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (actual_second_variable_parameter_line_derivative f p v hf)
  simpa only [Function.comp_def,ContinuousLinearMap.comp_apply] using h

end WeightedCalderon.HolderBanach
end
