module

public import UniformH2Budget

/-! Scalar homogeneity of the explicit common H2 budget. These proofs
turn the common quadratic expression into a single positive constant times
the forcing-plus-H1 norm. They use exact real algebra and nonnegative square
roots; no native execution or numerical approximation is used.
Author: Codex AI. -/

@[expose] public section

noncomputable section

namespace WeightedCalderon.Friedrichs

variable {n : ℕ}

theorem uniformH2Budget_self_scale (K L Q P alpha gamma s : ℝ) :
    uniformH2Budget n K L Q P s alpha gamma s =
      uniformH2Budget n K L Q P 1 alpha gamma 1 * s ^ 2 := by
  simp only [uniformH2Budget, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem uniformH2Budget_le_self
    (K L Q P F alpha gamma M : ℝ) (hK : 0 ≤ K) (hL : 0 ≤ L) (hQ : 0 ≤ Q)
    (hP : 0 ≤ P) (hF : 0 ≤ F) (halpha : 0 < alpha) (hgamma : 0 < gamma) (hM : 0 ≤ M) :
    uniformH2Budget n K L Q P F alpha gamma M ≤
      uniformH2Budget n K L Q P (F + M) alpha gamma (F + M) := by
  unfold uniformH2Budget
  gcongr <;> linarith

/-- A positive, coefficient-uniform constant expressed only in the common
budgets and ellipticity floor, independent of the particular operator/state. -/
def uniformH2NormConstant (n : ℕ) (K L Q P alpha gamma : ℝ) : ℝ :=
  1 + Real.sqrt (uniformH2Budget n K L Q P 1 alpha gamma 1 / (alpha / 4))

theorem uniformH2NormConstant_pos (K L Q P alpha gamma : ℝ) :
    0 < uniformH2NormConstant n K L Q P alpha gamma := by
  unfold uniformH2NormConstant
  positivity

theorem sqrt_uniformH2Budget_le_linear
    (K L Q P F alpha gamma M : ℝ) (hK : 0 ≤ K) (hL : 0 ≤ L) (hQ : 0 ≤ Q)
    (hP : 0 ≤ P) (hF : 0 ≤ F) (halpha : 0 < alpha) (hgamma : 0 < gamma) (hM : 0 ≤ M) :
    Real.sqrt (uniformH2Budget n K L Q P F alpha gamma M / (alpha / 4)) ≤
      uniformH2NormConstant n K L Q P alpha gamma * (F + M) := by
  let C := uniformH2Budget n K L Q P 1 alpha gamma 1 / (alpha / 4)
  have hC : 0 ≤ C := by dsimp [C, uniformH2Budget]; positivity
  have hS : 0 ≤ F + M := add_nonneg hF hM
  have hb := uniformH2Budget_le_self (n := n) K L Q P F alpha gamma M hK hL hQ hP hF halpha hgamma hM
  rw [uniformH2Budget_self_scale] at hb
  have hdiv : uniformH2Budget n K L Q P F alpha gamma M / (alpha / 4) ≤ C * (F + M) ^ 2 := by
    simpa only [C, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
      div_le_div_of_nonneg_right hb (show 0 ≤ alpha / 4 by positivity)
  have hsq : (Real.sqrt C * (F + M)) ^ 2 = C * (F + M) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hC]
  have hsqrt : Real.sqrt (C * (F + M) ^ 2) = Real.sqrt C * (F + M) := by
    have hs := Real.sq_sqrt (mul_nonneg hC (sq_nonneg (F + M)))
    have hp := mul_nonneg (Real.sqrt_nonneg C) hS
    nlinarith [Real.sqrt_nonneg (C * (F + M) ^ 2)]
  calc
    _ ≤ Real.sqrt (C * (F + M) ^ 2) := Real.sqrt_le_sqrt hdiv
    _ = Real.sqrt C * (F + M) := hsqrt
    _ ≤ _ := by dsimp only [uniformH2NormConstant, C]; nlinarith

end WeightedCalderon.Friedrichs
