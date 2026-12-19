module
public import production_contract_full.StatementVocabulary
/-! Actual continuity of the literal Riesz gradient of a C1 scalar. -/
@[expose] public noncomputable section
namespace PalomarPaper
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem continuous_gradient_of_contDiff_one {n : ℕ} (w : Space n→ℝ)
    (hw : ContDiff ℝ 1 w) : Continuous (gradient w) := by
  simpa only [gradient,Function.comp_def] using!
    (InnerProductSpace.toDual ℝ (Space n)).symm.continuous.comp
      (hw.continuous_fderiv one_ne_zero)

end PalomarPaper
end
