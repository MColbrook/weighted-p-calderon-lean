module

public import FluxDerivative

/-!
# Exact relative-square formula for the true nonlinear p-flux

A nonzero background Q factors every norm power through the scalar input
T = (2⟪Q,W⟫ + ‖W‖²)/‖Q‖². The final identity separates the exact flux
remainder into a scalar second-order Taylor remainder, a scalar reaction
times W, and a quadratic polynomial in W. These are equalities for the
actual p-flux and its actual Fréchet derivative, including 1 < p < 2.
The algebraic identities themselves hold for every real p and every W,
including Q+W=0 under Mathlib's real-power conventions.

Mathlib supplies the inner-product norm identity and nonnegative real-power
product law. The true flux derivative is reused from FluxDerivative.lean.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.RelativeFlux

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def squareIncrement (Q W : E) : ℝ :=
  (2 * ⟪Q, W⟫_ℝ + ‖W‖ ^ 2) / ‖Q‖ ^ 2

def powerReaction (p t : ℝ) : ℝ := (1 + t) ^ ((p - 2) / 2) - 1

def powerTaylorRemainder (p t : ℝ) : ℝ :=
  (1 + t) ^ ((p - 2) / 2) - 1 - ((p - 2) / 2) * t

theorem one_add_squareIncrement (Q W : E) (hQ : Q ≠ 0) :
    1 + squareIncrement Q W = ‖Q + W‖ ^ 2 / ‖Q‖ ^ 2 := by
  have hn : ‖Q‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hQ)
  have hadd := norm_add_sq_real Q W
  unfold squareIncrement
  field_simp
  nlinarith [hadd]

theorem one_add_squareIncrement_nonneg (Q W : E) (hQ : Q ≠ 0) :
    0 ≤ 1 + squareIncrement Q W := by
  rw [one_add_squareIncrement Q W hQ]
  exact div_nonneg (sq_nonneg _) (sq_nonneg _)

theorem norm_square_factorization (Q W : E) (hQ : Q ≠ 0) :
    ‖Q + W‖ ^ 2 = ‖Q‖ ^ 2 * (1 + squareIncrement Q W) := by
  rw [one_add_squareIncrement Q W hQ]
  exact (mul_div_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hQ))).symm

theorem norm_rpow_factorization (p : ℝ) (Q W : E) (hQ : Q ≠ 0) :
    ‖Q + W‖ ^ (p - 2) =
      ‖Q‖ ^ (p - 2) * (1 + squareIncrement Q W) ^ ((p - 2) / 2) := by
  have hex : ((2 : ℕ) : ℝ) * ((p - 2) / 2) = p - 2 := by norm_num <;> ring
  calc
    ‖Q + W‖ ^ (p - 2) = (‖Q + W‖ ^ 2) ^ ((p - 2) / 2) := by
      rw [← Real.rpow_natCast_mul (norm_nonneg _) 2, hex]
    _ = (‖Q‖ ^ 2 * (1 + squareIncrement Q W)) ^ ((p - 2) / 2) := by
      rw [norm_square_factorization Q W hQ]
    _ = (‖Q‖ ^ 2) ^ ((p - 2) / 2) * (1 + squareIncrement Q W) ^ ((p - 2) / 2) :=
      Real.mul_rpow (sq_nonneg _) (one_add_squareIncrement_nonneg Q W hQ)
    _ = ‖Q‖ ^ (p - 2) * (1 + squareIncrement Q W) ^ ((p - 2) / 2) := by
      rw [← Real.rpow_natCast_mul (norm_nonneg Q) 2, hex]

theorem flux_factorization (p : ℝ) (Q W : E) (hQ : Q ≠ 0) :
    flux p 1 (Q + W) =
      ‖Q‖ ^ (p - 2) • ((1 + squareIncrement Q W) ^ ((p - 2) / 2) • (Q + W)) := by
  simp only [flux, one_mul, norm_rpow_factorization p Q W hQ, smul_smul]

theorem linear_coefficient_eq (p : ℝ) (Q W : E) :
    (p - 2) * ⟪Q, W⟫_ℝ / ‖Q‖ ^ 2 =
      ((p - 2) / 2) * squareIncrement Q W - ((p - 2) / 2) * ‖W‖ ^ 2 / ‖Q‖ ^ 2 := by
  unfold squareIncrement
  ring

/-- The true nonlinear flux minus its value and true derivative at Q. -/
theorem flux_quadratic_remainder (p : ℝ) (Q W : E) (hQ : Q ≠ 0) :
    flux p 1 (Q + W) - flux p 1 Q - fluxDerivative p 1 Q W =
      ‖Q‖ ^ (p - 2) •
        (powerTaylorRemainder p (squareIncrement Q W) • Q +
          powerReaction p (squareIncrement Q W) • W +
          (((p - 2) / 2) * ‖W‖ ^ 2 / ‖Q‖ ^ 2) • Q) := by
  rw [flux_factorization p Q W hQ, fluxDerivative_apply]
  simp only [flux, linearizedAction, one_mul, linear_coefficient_eq,
    powerReaction, powerTaylorRemainder]
  module

/-- The derivative in the remainder identity is the actual Fréchet derivative,
so the decomposition introduces no assumed linearization formula. -/
theorem actual_flux_quadratic_remainder (p : ℝ) (Q W : E) (hQ : Q ≠ 0) :
    flux p 1 (Q + W) - flux p 1 Q - fderiv ℝ (flux p 1) Q W =
      ‖Q‖ ^ (p - 2) •
        (powerTaylorRemainder p (squareIncrement Q W) • Q +
          powerReaction p (squareIncrement Q W) • W +
          (((p - 2) / 2) * ‖W‖ ^ 2 / ‖Q‖ ^ 2) • Q) := by
  rw [fderiv_flux p 1 Q hQ]
  exact flux_quadratic_remainder p Q W hQ

end WeightedCalderon.RelativeFlux
