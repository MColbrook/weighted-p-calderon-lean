module

public import EnergySecondVariation

/-!
# Actual second-remainder coercivity

Source: the compactness estimates following `eq:convexity-lower` in
`weighted_p_calderon.tex`. These pointwise estimates are proved from the
actual nonlinear remainder and the explicit proved Bregman constant.
Uniform gradient bounds, when used in the singular estimate, are explicit
analytic prerequisites; no PDE regularity theorem is silently assumed.
-/

@[expose] public section

namespace WeightedCalderon

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Exact quantitative coercivity before estimating the actual gradient
sum. Both signs of the nonzero parameter and all critical vectors occur. -/
theorem secondRemainder_lower (p γ t : ℝ) (hp : 1 < p) (hγ : 0 ≤ γ)
    (ht : t ≠ 0) (a b : E) :
    2 * γ * lowerBregmanConstant p * (‖a‖ + ‖a + t • b‖) ^ (p - 2) * ‖b‖ ^ 2 ≤
      secondRemainder p γ t a b := by
  have hl := bregman_lower p hp (a + t • b) a
  simp only [add_sub_cancel_left] at hl
  have hscale : 0 ≤ (2 / t ^ 2) * γ :=
    mul_nonneg (div_nonneg (by norm_num) (sq_nonneg t)) hγ
  have hs := mul_le_mul_of_nonneg_left hl hscale
  rw [secondRemainder_eq_bregmanGap, bregmanGap_eq_mul_bregman]
  calc
    _ = ((2 / t ^ 2) * γ) * (lowerBregmanConstant p *
        (‖a‖ + ‖a + t • b‖) ^ (p - 2) * ‖t • b‖ ^ 2) := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      field_simp [ht]
    _ ≤ ((2 / t ^ 2) * γ) * bregman p (a + t • b) a := hs
    _ = _ := by ring

/-- Superquadratic coercivity in the fixed background weight, the bound
used for the weighted-gradient compactness argument. -/
theorem secondRemainder_lower_superquadratic (p γ t : ℝ) (hp : 2 < p) (hγ : 0 ≤ γ)
    (ht : t ≠ 0) (a b : E) :
    2 * γ * lowerBregmanConstant p * ‖a‖ ^ (p - 2) * ‖b‖ ^ 2 ≤
      secondRemainder p γ t a b := by
  have hpow := Real.rpow_le_rpow (norm_nonneg a)
    (le_add_of_nonneg_right (norm_nonneg (a + t • b))) (sub_pos.mpr hp).le
  have hcoef : 0 ≤ 2 * γ * lowerBregmanConstant p :=
    mul_nonneg (mul_nonneg (by norm_num) hγ) (lowerBregmanConstant_pos p (by linarith)).le
  have hbound := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hpow hcoef) (sq_nonneg ‖b‖)
  exact hbound.trans (secondRemainder_lower p γ t (by linarith) hγ ht a b)

/-- Singular coercivity under actual bounds on both gradients. This is the
precise pointwise consequence of a uniform PDE gradient bound, not an
assertion that such a PDE regularity bound has already been proved. -/
theorem secondRemainder_lower_singular_uniform (p γ t M : ℝ)
    (hp : 1 < p) (hp2 : p < 2) (hγ : 0 ≤ γ) (ht : t ≠ 0)
    (a b : E) (ha : ‖a‖ ≤ M) (hat : ‖a + t • b‖ ≤ M) :
    2 * γ * lowerBregmanConstant p * (2 * M) ^ (p - 2) * ‖b‖ ^ 2 ≤
      secondRemainder p γ t a b := by
  by_cases hb : b = 0
  · simp only [hb, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero,
      secondRemainder_zero, le_refl]
  have hsum : 0 < ‖a‖ + ‖a + t • b‖ := by
    by_contra hn
    have hz : ‖a‖ + ‖a + t • b‖ = 0 := by
      nlinarith [norm_nonneg a, norm_nonneg (a + t • b)]
    have ha0 : a = 0 := norm_eq_zero.mp
      (by nlinarith [norm_nonneg a, norm_nonneg (a + t • b)])
    have hat0 : a + t • b = 0 := norm_eq_zero.mp
      (by nlinarith [norm_nonneg a, norm_nonneg (a + t • b)])
    have htb : t • b = 0 := by simpa only [ha0, zero_add] using hat0
    exact hb ((smul_eq_zero.mp htb).resolve_left ht)
  have hpow := Real.rpow_le_rpow_of_nonpos hsum
    (show ‖a‖ + ‖a + t • b‖ ≤ 2 * M by linarith) (sub_neg.mpr hp2).le
  have hcoef : 0 ≤ 2 * γ * lowerBregmanConstant p :=
    mul_nonneg (mul_nonneg (by norm_num) hγ) (lowerBregmanConstant_pos p hp).le
  have hbound := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hpow hcoef) (sq_nonneg ‖b‖)
  exact hbound.trans (secondRemainder_lower p γ t hp hγ ht a b)

end WeightedCalderon
