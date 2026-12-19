module

public import GradientMoserPowers

/-!
# Exact geometric bound on the actual dyadic Sobolev coefficient

The literal r-dependent step factor and genuine dyadic cutoff derivative
bound give one geometric sequence with base 4*chi^2. The outside constant
depends only on prescribed data and radii, never on epsilon/L or index.
Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

theorem dyadic_cutoff_coefficient_bound (D R : ℝ) (j : ℕ) :
    1 + ((D / R) * (2 : ℝ) ^ (j + 2)) ^ 2 ≤
      (1 + (4 * D / R) ^ 2) * (4 : ℝ) ^ j := by
  have h4 : 1 ≤ (4 : ℝ) ^ j := one_le_pow₀ (by norm_num)
  have he : ((D / R) * (2 : ℝ) ^ (j + 2)) ^ 2 = (4 * D / R) ^ 2 * (4 : ℝ) ^ j := by
    rw [mul_pow, pow_add, mul_pow]
    have hp : ((2 : ℝ) ^ j) ^ 2 = (4 : ℝ) ^ j := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
    rw [hp]
    norm_num
    ring
  rw [he]
  nlinarith only [h4]

theorem actual_moser_coefficient_geometric_bound (p χ D1 D2 C0 D R : ℝ)
    (hp : 1 < p) (hχ : 1 ≤ χ) (hD2 : 0 ≤ D2) (hC0 : 0 ≤ C0) (j : ℕ) :
    C0 * cappedSobolevStepFactor p (gradientMoserPower p χ j) D1 D2 *
      (1 + ((D / R) * (2 : ℝ) ^ (j + 2)) ^ 2) ≤
        (C0 * gradientMoserStepBound p D1 D2 * (1 + (4 * D / R) ^ 2)) * (4 * χ ^ 2) ^ j := by
  have hm : 0 < min 1 (p - 1) := lt_min (by norm_num) (by linarith)
  have hK := cappedCaccioppoliRatioBound_pos p D1 D2 hp hD2
  have hβ := cappedIterationBaseExponent_pos p hp
  have hstep0 : 0 ≤ gradientMoserStepBound p D1 D2 := by unfold gradientMoserStepBound; positivity
  have hstep := mul_le_mul_of_nonneg_left (cappedSobolevStepFactor_moser_le p χ D1 D2 hp hχ hD2 j) hC0
  have hcut := dyadic_cutoff_coefficient_bound D R j
  have hh := mul_le_mul hstep hcut (by positivity : 0 ≤ 1 + ((D / R) * (2 : ℝ) ^ (j + 2)) ^ 2)
    (mul_nonneg hC0 (mul_nonneg hstep0 (pow_nonneg (sq_nonneg χ) _)))
  refine hh.trans_eq ?_
  rw [mul_pow]
  ring


end WeightedCalderon.CriticalRegularity
