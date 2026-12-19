module

public import BoundedTensorMultiplier

/-! Explicit bounds for actual cutoff square-root tensors. In the singular
range only the cutoff support needs a positive background lower bound; the
background may have arbitrary critical points elsewhere. The resulting L2
operators and their bounds are constructed from these literal hypotheses. -/

@[expose] public section

noncomputable section

namespace WeightedCalderon

open Filter MeasureTheory
open scoped InnerProductSpace ENNReal

variable {X E : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem singular_regular_window_coefficient_le (p C R δ κ γ : ℝ)
    (hp2 : p < 2) (hC : 0 ≤ C) (hR : 0 ≤ R) (hδ : 0 < δ)
    (a : E) (hγ : 0 ≤ γ) (hγhi : γ ≤ C) (hκ : |κ| ≤ R) (hwindow : κ = 0 ∨ δ ≤ ‖a‖) :
    κ ^ 2 * (γ * ‖a‖ ^ (p - 2) * max 1 (p - 1)) ≤
      R ^ 2 * (C * δ ^ (p - 2) * max 1 (p - 1)) := by
  have hmax : 0 ≤ max 1 (p - 1) := (by norm_num : (0 : ℝ) ≤ 1).trans (le_max_left _ _)
  rcases hwindow with hκzero | halo
  · rw [hκzero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_mul]
    positivity
  · have hκsq : κ ^ 2 ≤ R ^ 2 := by
      simpa only [← pow_two, sq_abs] using mul_self_le_mul_self (abs_nonneg κ) hκ
    have hpow : ‖a‖ ^ (p - 2) ≤ δ ^ (p - 2) :=
      Real.rpow_le_rpow_of_nonpos hδ halo (sub_neg.mpr hp2).le
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul hγhi hpow (Real.rpow_nonneg (norm_nonneg _) _) hC) hmax
    exact mul_le_mul hκsq hmul (by positivity) (sq_nonneg R)

def singularRegularTensorSqrtLpTwo (p C R δ : ℝ)
    (hp : 1 < p) (hp2 : p < 2) (hC : 0 ≤ C) (hR : 0 ≤ R) (hδ : 0 < δ)
    (κ γ : X → ℝ) (a : X → E)
    (hκm : AEStronglyMeasurable κ μ) (hγm : AEStronglyMeasurable γ μ)
    (ham : AEStronglyMeasurable a μ) (hγnonneg : ∀ᵐ x ∂μ, 0 ≤ γ x)
    (hγhi : ∀ᵐ x ∂μ, γ x ≤ C) (hκ : ∀ᵐ x ∂μ, |κ x| ≤ R)
    (hwindow : ∀ᵐ x ∂μ, κ x = 0 ∨ δ ≤ ‖a x‖) : Lp E 2 μ →L[ℝ] Lp E 2 μ :=
  cutoffTensorSqrtLpTwo p (R ^ 2 * (C * δ ^ (p - 2) * max 1 (p - 1))) hp (by positivity)
    κ γ a hκm hγm ham hγnonneg (by
      filter_upwards [hγnonneg, hγhi, hκ, hwindow] with x hx hxC hxκ hxW
      exact singular_regular_window_coefficient_le p C R δ (κ x) (γ x) hp2 hC hR hδ (a x) hx hxC hxκ hxW)

theorem superquadratic_coefficient_le (p C M κ γ : ℝ)
    (hp : 2 ≤ p) (hC : 0 ≤ C) (hM : 0 ≤ M) (a : E)
    (hγ : 0 ≤ γ) (hγhi : γ ≤ C) (hκ : |κ| ≤ 1) (ha : ‖a‖ ≤ M) :
    κ ^ 2 * (γ * ‖a‖ ^ (p - 2) * max 1 (p - 1)) ≤
      C * M ^ (p - 2) * max 1 (p - 1) := by
  have hmax : 0 ≤ max 1 (p - 1) := (by norm_num : (0 : ℝ) ≤ 1).trans (le_max_left _ _)
  have hκsq : κ ^ 2 ≤ 1 := by
    simpa only [← pow_two, sq_abs, one_pow] using mul_self_le_mul_self (abs_nonneg κ) hκ
  have hpow : ‖a‖ ^ (p - 2) ≤ M ^ (p - 2) := Real.rpow_le_rpow (norm_nonneg _) ha (sub_nonneg.mpr hp)
  have hmul := mul_le_mul_of_nonneg_right
    (mul_le_mul hγhi hpow (Real.rpow_nonneg (norm_nonneg _) _) hC) hmax
  simpa only [one_mul] using mul_le_mul hκsq hmul (by positivity) (by norm_num : (0 : ℝ) ≤ 1)

def superquadraticTensorSqrtLpTwo (p C M : ℝ)
    (hp : 2 ≤ p) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (γ : X → ℝ) (a : X → E) (hγm : AEStronglyMeasurable γ μ)
    (ham : AEStronglyMeasurable a μ) (hγnonneg : ∀ᵐ x ∂μ, 0 ≤ γ x)
    (hγhi : ∀ᵐ x ∂μ, γ x ≤ C) (ha : ∀ᵐ x ∂μ, ‖a x‖ ≤ M) : Lp E 2 μ →L[ℝ] Lp E 2 μ :=
  cutoffTensorSqrtLpTwo p (C * M ^ (p - 2) * max 1 (p - 1)) (by linarith) (by positivity)
    (fun _ => 1) γ a aestronglyMeasurable_const hγm ham hγnonneg (by
      filter_upwards [hγnonneg, hγhi, ha] with x hx hxC hxa
      simpa only [one_pow, one_mul] using
        superquadratic_coefficient_le p C M 1 (γ x) hp hC hM (a x) hx hxC (by norm_num) hxa)

end WeightedCalderon

end
