module
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
/-! Genuine parameter-line calculus on arbitrary real Banach-model factors.
The partial operator is the actual Frechet derivative composed with the
second-coordinate inclusion. No derivative formula is assumed. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.HolderBanach
set_option autoImplicit false
variable {P V Y : Type*}
variable [NormedAddCommGroup P] [NormedSpace ℝ P]
variable [NormedAddCommGroup V] [NormedSpace ℝ V]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def actualSecondVariableDerivative (f : P×V→Y) (z : P×V) : V→L[ℝ]Y :=
  (fderiv ℝ f z).comp (ContinuousLinearMap.inr ℝ P V)

theorem actualSecondVariableDerivative_apply (f : P×V→Y) (z : P×V) (v : V) :
    actualSecondVariableDerivative f z v=fderiv ℝ f z (0,v) := rfl

theorem actual_second_variable_parameter_line_derivative
    (f : P×V→Y) (p : P) (v : V)
    (hf : HasFDerivAt f (fderiv ℝ f (p,0)) (p,0)) :
    HasDerivAt (fun t : ℝ => f (p,t • v))
      (actualSecondVariableDerivative f (p,0) v) 0 := by
  have hLine : HasDerivAt (fun t : ℝ => (p,t • v)) (0,v) 0 := by
    simpa only [id_eq,one_smul] using!
      (hasDerivAt_const (0 : ℝ) p).prodMk ((hasDerivAt_id (0 : ℝ)).smul_const v)
  have h := hf.comp_hasDerivAt_of_eq (0 : ℝ) hLine (by simp)
  simpa only [Function.comp_def,actualSecondVariableDerivative_apply] using h

end WeightedCalderon.HolderBanach
end
