module

public import TestSemiclassicalNorm

/-!
# Exact ellipticity constants of the source product model

All bounds use the exact trigonometric identity and real inequalities.
No rounded value of a transcendental quantity is used.
-/

@[expose] public section

namespace WeightedCalderon.CompactTest

open scoped ContDiff

noncomputable section

def productModelCoefficient (p rate s : ℝ) : ℝ :=
  Real.sin (rate * s) ^ 2 + (p - 1)⁻¹ * Real.cos (rate * s) ^ 2

def modelEllipticityLower (p : ℝ) : ℝ := min 1 (p - 1)⁻¹

def modelEllipticityUpper (p : ℝ) : ℝ := max 1 (p - 1)⁻¹

theorem modelEllipticityLower_pos (p : ℝ) (hp : 1 < p) :
    0 < modelEllipticityLower p := by
  unfold modelEllipticityLower
  exact lt_min zero_lt_one (inv_pos.mpr (sub_pos.mpr hp))

theorem modelEllipticityUpper_nonneg (p : ℝ) :
    0 ≤ modelEllipticityUpper p :=
  le_trans zero_le_one (le_max_left _ _)

theorem productModelCoefficient_contDiff (p rate : ℝ) :
    ContDiff ℝ ∞ (productModelCoefficient p rate) := by
  unfold productModelCoefficient
  fun_prop

theorem productModelCoefficient_bounds (p rate s : ℝ) :
    modelEllipticityLower p ≤ productModelCoefficient p rate s ∧
      productModelCoefficient p rate s ≤ modelEllipticityUpper p := by
  have ht := Real.sin_sq_add_cos_sq (rate * s)
  have he (c : ℝ) : c =
      c * Real.sin (rate * s) ^ 2 + c * Real.cos (rate * s) ^ 2 := by
    rw [← mul_add, ht, mul_one]
  constructor
  · calc
      _ = modelEllipticityLower p * Real.sin (rate * s) ^ 2 +
          modelEllipticityLower p * Real.cos (rate * s) ^ 2 := he _
      _ ≤ 1 * Real.sin (rate * s) ^ 2 + (p - 1)⁻¹ * Real.cos (rate * s) ^ 2 :=
        add_le_add
          (mul_le_mul_of_nonneg_right (min_le_left 1 (p - 1)⁻¹) (sq_nonneg _))
          (mul_le_mul_of_nonneg_right (min_le_right 1 (p - 1)⁻¹) (sq_nonneg _))
      _ = _ := by unfold productModelCoefficient; ring
  · calc
      _ = 1 * Real.sin (rate * s) ^ 2 + (p - 1)⁻¹ * Real.cos (rate * s) ^ 2 := by
        unfold productModelCoefficient
        ring
      _ ≤ modelEllipticityUpper p * Real.sin (rate * s) ^ 2 +
          modelEllipticityUpper p * Real.cos (rate * s) ^ 2 :=
        add_le_add
          (mul_le_mul_of_nonneg_right (le_max_left 1 (p - 1)⁻¹) (sq_nonneg _))
          (mul_le_mul_of_nonneg_right (le_max_right 1 (p - 1)⁻¹) (sq_nonneg _))
      _ = _ := (he _).symm

theorem productModelCoefficient_abs_le (p : ℝ) (hp : 1 < p) (rate s : ℝ) :
    |productModelCoefficient p rate s| ≤ modelEllipticityUpper p := by
  have hb := productModelCoefficient_bounds p rate s
  rw [abs_of_nonneg ((modelEllipticityLower_pos p hp).le.trans hb.1)]
  exact hb.2


end

end WeightedCalderon.CompactTest
