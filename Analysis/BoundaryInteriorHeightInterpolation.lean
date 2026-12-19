module
public import GeometricVectorPowerRange
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

/-! Actual boundary oscillation and normalized interior oscillation combine with
a positive exponent. This is the real-power optimization used AFTER both genuine
PDE estimates have been proved; neither estimate is asserted by this helper.
Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open scoped NNReal
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

theorem exists_boundary_interior_height_interpolation_power
    (a b : ℝ≥0) (ha : 0 < a) (hb : 0 < b) (ha1 : a < 1) :
    ∃ γ : ℝ≥0,0 < γ ∧ γ < 1 ∧
      ∀ Cb Ci d t z : ℝ,0 ≤ Cb → 0 ≤ Ci → 0 < d → d ≤ 1 → 0 < t →
      z ≤ Cb*t^(b : ℝ) → z ≤ Ci*(d/t)^(a : ℝ) →
      z ≤ (Cb+Ci)*d^(γ : ℝ) := by
  have hap : 0 < (a : ℝ) := by exact_mod_cast ha
  have hbp : 0 < (b : ℝ) := by exact_mod_cast hb
  let η : ℝ := (a : ℝ)/((a : ℝ)+(b : ℝ))
  let γ : ℝ≥0 := ⟨(a : ℝ)*(b : ℝ)/((a : ℝ)+(b : ℝ)),by positivity⟩
  have hγ : 0 < γ := by change 0 < (a : ℝ)*(b : ℝ)/((a : ℝ)+(b : ℝ)); positivity
  have hγa : (γ : ℝ) < a := by
    change (a : ℝ)*(b : ℝ)/((a : ℝ)+(b : ℝ)) < a
    apply (div_lt_iff₀ (by positivity : 0 < (a : ℝ)+(b : ℝ))).mpr
    nlinarith only [sq_pos_of_pos hap]
  have hγ1 : γ < 1 := by exact_mod_cast hγa.trans (by exact_mod_cast ha1)
  have hId : η*(b : ℝ) = γ := by
    change ((a : ℝ)/((a : ℝ)+(b : ℝ)))*(b : ℝ) = (a : ℝ)*(b : ℝ)/((a : ℝ)+(b : ℝ))
    ring
  have hId2 : (1-η)*(a : ℝ) = γ := by
    change (1-(a : ℝ)/((a : ℝ)+(b : ℝ)))*(a : ℝ) = (a : ℝ)*(b : ℝ)/((a : ℝ)+(b : ℝ))
    field_simp [ne_of_gt (add_pos hap hbp)] <;> ring
  refine ⟨γ,hγ,hγ1,?_⟩
  intro Cb Ci d t z hCb hCi hd hd1 ht hBoundary hInterior
  have hpow : 0 ≤ d^(γ : ℝ) := Real.rpow_nonneg hd.le _
  by_cases htd : t ≤ d^η
  · have hp : t^(b : ℝ) ≤ d^(γ : ℝ) := by
      calc
        _ ≤ (d^η)^(b : ℝ) := Real.rpow_le_rpow ht.le htd b.coe_nonneg
        _ = _ := by rw [←Real.rpow_mul hd.le,hId]
    exact hBoundary.trans ((mul_le_mul_of_nonneg_left hp hCb).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hCi) hpow))
  · have hden : d^η ≤ t := (lt_of_not_ge htd).le
    have hdp : 0 < d^η := Real.rpow_pos_of_pos hd _
    have hRatio : d/t ≤ d^(1-η) := by
      calc
        _ ≤ d/(d^η) := div_le_div_of_nonneg_left hd.le hdp hden
        _ = d^(1-η) := by rw [Real.rpow_sub hd,Real.rpow_one]
    have hp : (d/t)^(a : ℝ) ≤ d^(γ : ℝ) := by
      calc
        _ ≤ (d^(1-η))^(a : ℝ) :=
          Real.rpow_le_rpow (div_nonneg hd.le ht.le) hRatio a.coe_nonneg
        _ = _ := by rw [←Real.rpow_mul hd.le,hId2]
    exact hInterior.trans ((mul_le_mul_of_nonneg_left hp hCi).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hCb) hpow))

end WeightedCalderon.CriticalRegularity
