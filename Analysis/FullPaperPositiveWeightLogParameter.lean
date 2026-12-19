module
public import production_contract_full.StatementVocabulary
/-! A smooth positive physical weight has its actual smooth logarithmic
parameter on the SAME set. This removes any existential coefficient
parametrization assumption in the final local approximation/inverse goals.
Codex AI; Mathlib smooth logarithm and exp_log are reused. -/
@[expose] public noncomputable section
namespace PalomarPaper
open Set
open scoped ContDiff
set_option autoImplicit false
theorem smooth_positive_weight_log_parameter {n : ℕ}
    (U : Set (Space n)) (gamma : Space n → ℝ)
    (hgamma : ContDiffOn ℝ ∞ gamma U) (hpos : ∀ x∈U,0<gamma x) :
    ContDiffOn ℝ ∞ (fun x => Real.log (gamma x)) U ∧
      EqOn (fun x => Real.exp (Real.log (gamma x))) gamma U := by
  refine ⟨hgamma.log (fun x hx => (hpos x hx).ne'),?_⟩
  intro x hx
  exact Real.exp_log (hpos x hx)
end PalomarPaper
