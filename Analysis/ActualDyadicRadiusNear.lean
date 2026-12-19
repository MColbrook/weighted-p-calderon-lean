module
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic
/-! An actual dyadic radius comparable to every smaller positive real radius.
Mathlib's Archimedean power theorem, with exact rational 1/2. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
set_option autoImplicit false
theorem exists_actual_near_dyadic_radius
    {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    ∃ j : ℕ,r ≤ R*(1/2:ℝ)^j ∧ R*(1/2:ℝ)^j < 2*r := by
  have hOne : (1:ℝ) ≤ R/r := (le_div_iff₀ hr).mpr (by simpa using hrR)
  obtain ⟨j,hj,hjNext⟩ := exists_nat_pow_near hOne (by norm_num : (1:ℝ)<2)
  have hp : 0 < (2:ℝ)^j := by positivity
  refine ⟨j,?_,?_⟩
  · rw [one_div_pow,mul_one_div]
    apply (le_div_iff₀ hp).mpr
    simpa only [mul_comm] using (le_div_iff₀ hr).mp hj
  · rw [one_div_pow,mul_one_div]
    apply (div_lt_iff₀ hp).mpr
    simpa only [pow_succ,mul_comm,mul_left_comm,mul_assoc] using
      (div_lt_iff₀ hr).mp hjNext
end WeightedCalderon.CriticalRegularity
