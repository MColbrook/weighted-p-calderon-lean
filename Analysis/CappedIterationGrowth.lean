module

public import CappedIterationWeights

/-!
# Uniform normalized weighted-power growth for the true gradient iteration

Normalizing (1+|a|^2) by 2 keeps the low-gradient contribution bounded
independently of the test power. The exact next power is
chi*(r+2*min(1,p/2))-2*min(1,p/2). The resulting pointwise growth constant
depends only on p and chi, not on r, epsilon or L.
Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter
open scoped InnerProductSpace ContDiff

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

def nextCappedTestPower (p χ r : ℝ) : ℝ :=
  χ * (r + 2 * cappedIterationBaseExponent p) - 2 * cappedIterationBaseExponent p

def normalizedCappedPowerSize (p ε L r : ℝ) (a : E) : ℝ :=
  (cappedGradientBase ε L a ^ ((p - 2) / 2) * ‖a‖ ^ 2) * ((1 + ‖a‖ ^ 2) / 2) ^ (r / 2)

def cappedPowerGrowthConstant (p χ : ℝ) : ℝ :=
  (2 : ℝ) ^ max 1 (p / 2) + 1 + cappedIterationLowerConstant p ^ (1 - χ)

theorem nextCappedTestPower_nonneg (p χ r : ℝ) (hp : 1 < p) (hχ : 1 ≤ χ) (hr : 0 ≤ r) :
    0 ≤ nextCappedTestPower p χ r := by
  have hβ := cappedIterationBaseExponent_pos p hp
  unfold nextCappedTestPower
  nlinarith [mul_nonneg (sub_nonneg.mpr hχ) hβ.le, mul_nonneg (zero_le_one.trans hχ) hr]

theorem weighted_power_growth_algebra (Y σ c β χ r : ℝ)
    (hY : 0 < Y) (hσ : 0 < σ) (hc : 0 < c) (hχ : 1 ≤ χ)
    (hlower : c * σ ^ β ≤ Y) :
    Y * σ ^ ((χ * (r + 2 * β) - 2 * β) / 2) ≤
      c ^ (1 - χ) * (Y * σ ^ (r / 2)) ^ χ := by
  let e := χ - 1
  let S := Y * σ ^ (r / 2)
  have he : 0 ≤ e := sub_nonneg.mpr hχ
  have hS : 0 < S := mul_pos hY (Real.rpow_pos_of_pos hσ _)
  have hlow : c * σ ^ (β + r / 2) ≤ S := by
    have hh := mul_le_mul_of_nonneg_right hlower (Real.rpow_nonneg hσ.le (r / 2))
    simpa only [Real.rpow_add hσ, mul_assoc, S] using hh
  have hpow := Real.rpow_le_rpow (mul_nonneg hc.le (Real.rpow_nonneg hσ.le _)) hlow he
  have hpow' : c ^ e * σ ^ ((β + r / 2) * e) ≤ S ^ e := by
    simpa only [Real.mul_rpow hc.le (Real.rpow_nonneg hσ.le _), ← Real.rpow_mul hσ.le] using hpow
  have hcancel : c ^ (-e) * c ^ e = 1 := by rw [← Real.rpow_add hc]; simp
  have hσbound : σ ^ ((β + r / 2) * e) ≤ c ^ (-e) * S ^ e := by
    have hh := mul_le_mul_of_nonneg_left hpow' (Real.rpow_nonneg hc.le (-e))
    simpa only [← mul_assoc, hcancel, one_mul] using hh
  have hex : (χ * (r + 2 * β) - 2 * β) / 2 = r / 2 + (β + r / 2) * e := by dsimp [e]; ring
  calc
    _ = S * σ ^ ((β + r / 2) * e) := by rw [hex, Real.rpow_add hσ]; dsimp [S]; ring
    _ ≤ S * (c ^ (-e) * S ^ e) := mul_le_mul_of_nonneg_left hσbound hS.le
    _ = c ^ (1 - χ) * S ^ χ := by
      have heq : -e = 1 - χ := by dsimp [e]; ring
      have hχeq : χ = 1 + e := by dsimp [e]; ring
      rw [heq, hχeq, Real.rpow_add hS, Real.rpow_one]
      ring

theorem normalizedCappedPowerSize_nonneg (p ε L r : ℝ)
    (hε : 0 < ε) (hL : 0 < L) (a : E) : 0 ≤ normalizedCappedPowerSize p ε L r a := by
  unfold normalizedCappedPowerSize
  exact mul_nonneg
    (mul_nonneg (Real.rpow_nonneg (cappedGradientBase_pos ε L hε hL a).le _) (sq_nonneg _))
    (Real.rpow_nonneg (by positivity) _)

theorem normalizedCappedPowerSize_growth (p ε L χ r : ℝ) (hp : 1 < p)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hL : 1 ≤ L) (hχ : 1 ≤ χ) (hr : 0 ≤ r) (a : E) :
    1 + normalizedCappedPowerSize p ε L (nextCappedTestPower p χ r) a ≤
      cappedPowerGrowthConstant p χ * (1 + normalizedCappedPowerSize p ε L r a) ^ χ := by
  have hLp : 0 < L := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hL
  have hn := normalizedCappedPowerSize_nonneg p ε L r hε hLp a
  have hχ0 : 0 ≤ χ := zero_le_one.trans hχ
  have hpower1 : 1 ≤ (1 + normalizedCappedPowerSize p ε L r a) ^ χ :=
    Real.one_le_rpow (by linarith) hχ0
  have hC0 : 0 ≤ (2 : ℝ) ^ max 1 (p / 2) := Real.rpow_nonneg (by norm_num) _
  have hc := cappedIterationLowerConstant_pos p
  have hC1 : 0 ≤ cappedIterationLowerConstant p ^ (1 - χ) := Real.rpow_nonneg hc.le _
  by_cases ha : 1 ≤ ‖a‖ ^ 2
  · have hY : 0 < cappedGradientBase ε L a ^ ((p - 2) / 2) * ‖a‖ ^ 2 :=
      mul_pos (Real.rpow_pos_of_pos (cappedGradientBase_pos ε L hε hLp a) _)
        (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) ha)
    have hh := weighted_power_growth_algebra _ ((1 + ‖a‖ ^ 2) / 2)
      (cappedIterationLowerConstant p) (cappedIterationBaseExponent p) χ r hY (by positivity) hc hχ
      (capped_relative_size_high_lower p ε L hp hε hε1 hL a ha)
    change normalizedCappedPowerSize p ε L (nextCappedTestPower p χ r) a ≤
      cappedIterationLowerConstant p ^ (1 - χ) * normalizedCappedPowerSize p ε L r a ^ χ at hh
    have hs := Real.rpow_le_rpow hn (by linarith : normalizedCappedPowerSize p ε L r a ≤
      1 + normalizedCappedPowerSize p ε L r a) hχ0
    have hmul := mul_le_mul_of_nonneg_left hs hC1
    have hpos := mul_nonneg hC0 (Real.rpow_nonneg (show 0 ≤ 1 + normalizedCappedPowerSize p ε L r a by linarith) χ)
    unfold cappedPowerGrowthConstant
    nlinarith only [hh, hmul, hpower1, hpos]
  · have hlow := capped_relative_size_low_upper p ε L hp hε hε1 hL a (le_of_not_ge ha)
    have hpow : ((1 + ‖a‖ ^ 2) / 2) ^ (nextCappedTestPower p χ r / 2) ≤ 1 :=
      Real.rpow_le_one (by positivity) (by linarith) (by
        have hh := nextCappedTestPower_nonneg p χ r hp hχ hr
        linarith)
    have hY0 : 0 ≤ cappedGradientBase ε L a ^ ((p - 2) / 2) * ‖a‖ ^ 2 :=
      mul_nonneg (Real.rpow_nonneg (cappedGradientBase_pos ε L hε hLp a).le _) (sq_nonneg _)
    have hh := (mul_le_mul_of_nonneg_left hpow hY0).trans ((mul_one _).le.trans hlow)
    change normalizedCappedPowerSize p ε L (nextCappedTestPower p χ r) a ≤ _ at hh
    have hC : 0 ≤ (2 : ℝ) ^ max 1 (p / 2) + 1 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hpower1 hC
    have hpos := mul_nonneg hC1 (Real.rpow_nonneg (show 0 ≤ 1 + normalizedCappedPowerSize p ε L r a by linarith) χ)
    unfold cappedPowerGrowthConstant
    nlinarith only [hh, hmul, hpos]


end WeightedCalderon.CriticalRegularity
