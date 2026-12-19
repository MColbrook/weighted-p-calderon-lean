module

public import SingularQuadraticLower
public import WeightedGradientSpace

/-! Actual unweighted L2 control from finite singular quadratic energy and an
explicit bound for the fixed background. The background bound is a displayed
hypothesis here; the manuscript's nonlinear C1 regularity theorem supplying it
has not yet been proved by this module. No perturbed-gradient bound is used. -/

@[expose] public section

noncomputable section

namespace WeightedCalderon

open Filter MeasureTheory
open scoped InnerProductSpace ENNReal

variable {X E : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def singularL2Constant (p c M : ℝ) : ℝ := c * M ^ (p - 2) * (p - 1)

theorem singularL2Constant_pos (p c M : ℝ) (hp : 1 < p) (hc : 0 < c) (hM : 0 < M) :
    0 < singularL2Constant p c M := by
  unfold singularL2Constant
  exact mul_pos (mul_pos hc (Real.rpow_pos_of_pos hM _)) (sub_pos.mpr hp)

theorem quadratic_ge_singularL2Constant (p c M γ : ℝ)
    (hp : 1 < p) (hp2 : p < 2) (hc : 0 < c) (hM : 0 < M) (hγ : c ≤ γ)
    (a b : E) (ha : ‖a‖ ≤ M) (hcritical : a = 0 → b = 0) :
    singularL2Constant p c M * ‖b‖ ^ 2 ≤ ⟪b, fluxDerivative p γ a b⟫_ℝ := by
  by_cases hazero : a = 0
  · rw [hcritical hazero, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero, inner_zero_left]
  · have hγpos := lt_of_lt_of_le hc hγ
    have hpow : M ^ (p - 2) ≤ ‖a‖ ^ (p - 2) :=
      Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hazero) ha (sub_neg.mpr hp2).le
    have hlow := (fluxDerivative_bounds p γ hγpos.le a b hazero).1
    have hmin : min 1 (p - 1) = p - 1 := min_eq_right (by linarith)
    rw [hmin] at hlow
    have hw : c * M ^ (p - 2) ≤ γ * ‖a‖ ^ (p - 2) :=
      mul_le_mul hγ hpow (Real.rpow_nonneg hM.le _) hγpos.le
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hw (sub_pos.mpr hp).le) (sq_nonneg _)).trans hlow

theorem memLp_two_of_singular_quadratic (p c M : ℝ)
    (hp : 1 < p) (hp2 : p < 2) (hc : 0 < c) (hM : 0 < M)
    (γ : X → ℝ) (a b : X → E)
    (hbm : AEStronglyMeasurable b μ) (hγlo : ∀ᵐ x ∂μ, c ≤ γ x)
    (ha : ∀ᵐ x ∂μ, ‖a x‖ ≤ M) (hcritical : ∀ᵐ x ∂μ, a x = 0 → b x = 0)
    (hQ : Integrable (fun x => ⟪b x, fluxDerivative p (γ x) (a x) (b x)⟫_ℝ) μ) :
    MemLp b 2 μ := by
  have hK := singularL2Constant_pos p c M hp hc hM
  apply (memLp_two_iff_integrable_sq_norm hbm).mpr
  apply (hQ.const_mul (singularL2Constant p c M)⁻¹).mono'
    (hbm.norm.aemeasurable.pow_const (2 : ℕ)).aestronglyMeasurable
  filter_upwards [hγlo, ha, hcritical] with x hγx hax hcx
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hbound := quadratic_ge_singularL2Constant p c M (γ x) hp hp2 hc hM hγx (a x) (b x) hax hcx
  exact (le_inv_mul_iff₀ hK).mpr hbound

end WeightedCalderon

end
