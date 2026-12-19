module

public import CappedIterationBudget
public import CappedIterationWeights

/-!
# Actual gradient iteration powers and geometric coefficient budgets

The literal next-power formula is solved explicitly. Its chain-rule factor
and the proved Sobolev-step factor have genuine geometric upper bounds,
with constants chosen independently of the iteration index and all original
regularizations. No energy-sequence estimate is assumed in these lemmas.
Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter
open scoped ENNReal Topology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

def gradientMoserPower (p χ : ℝ) (j : ℕ) : ℝ :=
  2 * cappedIterationBaseExponent p * (χ ^ j - 1)

def gradientMoserStepBound (p D1 D2 : ℝ) : ℝ :=
  4 * (max 1 (p / 2) + 2 + cappedIterationBaseExponent p) ^ 2 / min 1 (p - 1) *
    cappedCaccioppoliRatioBound p D1 D2 + 2

theorem gradientMoserPower_nonneg (p χ : ℝ) (hp : 1 < p) (hχ : 1 ≤ χ) (j : ℕ) :
    0 ≤ gradientMoserPower p χ j := by
  have hβ := cappedIterationBaseExponent_pos p hp
  have hpow : 1 ≤ χ ^ j := one_le_pow₀ hχ
  unfold gradientMoserPower
  positivity

theorem gradientMoserPower_add_base (p χ : ℝ) (j : ℕ) :
    gradientMoserPower p χ j + 2 * cappedIterationBaseExponent p =
      2 * cappedIterationBaseExponent p * χ ^ j := by unfold gradientMoserPower; ring

theorem gradientMoserPower_succ (p χ : ℝ) (j : ℕ) :
    gradientMoserPower p χ (j + 1) =
      χ * (gradientMoserPower p χ j + 2 * cappedIterationBaseExponent p) -
        2 * cappedIterationBaseExponent p := by
  unfold gradientMoserPower
  rw [pow_succ]
  ring

theorem cappedPowerFactor_moser_le (p χ : ℝ) (hp : 1 < p) (hχ : 1 ≤ χ) (j : ℕ) :
    cappedPowerFactor p (gradientMoserPower p χ j) ≤
      (max 1 (p / 2) + 2 + cappedIterationBaseExponent p) * χ ^ j := by
  have hβ := cappedIterationBaseExponent_pos p hp
  have hpow : 1 ≤ χ ^ j := one_le_pow₀ hχ
  have hA : 0 ≤ max 1 (p / 2) + 2 := by have hh := le_max_left (1 : ℝ) (p / 2); linarith
  have hh := mul_nonneg hA (sub_nonneg.mpr hpow)
  unfold cappedPowerFactor gradientMoserPower
  nlinarith only [hh, hβ]

theorem cappedSobolevStepFactor_moser_le (p χ D1 D2 : ℝ)
    (hp : 1 < p) (hχ : 1 ≤ χ) (hD2 : 0 ≤ D2) (j : ℕ) :
    cappedSobolevStepFactor p (gradientMoserPower p χ j) D1 D2 ≤
      gradientMoserStepBound p D1 D2 * (χ ^ 2) ^ j := by
  have hm : 0 < min 1 (p - 1) := lt_min (by norm_num) (by linarith)
  have hK := cappedCaccioppoliRatioBound_pos p D1 D2 hp hD2
  have hβ := cappedIterationBaseExponent_pos p hp
  have hpow : 1 ≤ χ ^ j := one_le_pow₀ hχ
  have hr := gradientMoserPower_nonneg p χ hp hχ j
  have hA : 0 ≤ max 1 (p / 2) + 2 := by have hh := le_max_left (1 : ℝ) (p / 2); linarith
  have hF : 0 ≤ cappedPowerFactor p (gradientMoserPower p χ j) := by unfold cappedPowerFactor; linarith
  have hh := pow_le_pow_left₀ hF (cappedPowerFactor_moser_le p χ hp hχ j) 2
  have he : (χ ^ j) ^ 2 = (χ ^ 2) ^ j := by rw [← pow_mul, ← pow_mul]; congr 1; omega
  rw [mul_pow, he] at hh
  have hcoeff : 0 ≤ 4 / min 1 (p - 1) * cappedCaccioppoliRatioBound p D1 D2 := by positivity
  have hmain := mul_le_mul_of_nonneg_left hh hcoeff
  have hlarge : 1 ≤ (χ ^ 2) ^ j := one_le_pow₀ (one_le_pow₀ hχ)
  have hadd := add_le_add hmain (mul_le_mul_of_nonneg_left hlarge (by norm_num : (0 : ℝ) ≤ 2))
  unfold cappedSobolevStepFactor gradientMoserStepBound
  convert! hadd using 1 <;> ring


end WeightedCalderon.CriticalRegularity
