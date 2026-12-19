module

public import CappedUniformSize

/-!
# Uniform global min(p,2)-growth from the true capped relative energy

For epsilon in (0,1] and L>=1 the literal relative energy controls the
min(p,2) power of the gradient globally, with one constant before both
regularizations. The large-gradient singular and degenerate cases are
proved separately, without a global Lp estimate for each capped gradient
when p>2. Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter
open scoped InnerProductSpace ContDiff

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem capped_relative_size_controls_min_power (p ε L : ℝ) (hp : 1 < p)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hL : 1 ≤ L) (a : E) :
    ‖a‖ ^ min p 2 ≤ 1 + (2 : ℝ) ^ |(p - 2) / 2| *
      (cappedGradientBase ε L a ^ ((p - 2) / 2) * ‖a‖ ^ 2) := by
  have hLp : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hbase := cappedGradientBase_pos ε L hε hLp a
  have hsize : 0 ≤ cappedGradientBase ε L a ^ ((p - 2) / 2) * ‖a‖ ^ 2 := by positivity
  by_cases hsmall : ‖a‖ ≤ 1
  · have hh := Real.rpow_le_rpow (norm_nonneg a) hsmall
      (le_min (by linarith : 0 ≤ p) (by norm_num : (0 : ℝ) ≤ 2))
    rw [Real.one_rpow] at hh
    exact hh.trans (le_add_of_nonneg_right (mul_nonneg (Real.rpow_nonneg (by norm_num) _) hsize))
  have hn : 1 ≤ ‖a‖ := le_of_lt (lt_of_not_ge hsmall)
  have hn0 : 0 < ‖a‖ := lt_of_lt_of_le zero_lt_one hn
  have hs : 1 ≤ ‖a‖ ^ 2 := by nlinarith
  let t := (p - 2) / 2
  by_cases ht : 0 ≤ t
  · have hm : min p 2 = 2 := min_eq_right (by dsimp [t] at ht; linarith)
    have hb : (1 / 2 : ℝ) ≤ cappedGradientBase ε L a := by
      apply le_trans ?_ (cappedGradientBase_ge_norm_fraction ε L hε.le hL a)
      apply (le_div_iff₀ (by positivity : 0 < 1 + ‖a‖ ^ 2)).2
      nlinarith
    have hpow := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2) hb ht
    have hc : (2 : ℝ) ^ t * (1 / 2 : ℝ) ^ t = 1 := by
      rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      norm_num
    have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow (sq_nonneg ‖a‖))
      (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) t)
    have hlarge : ‖a‖ ^ min p 2 ≤ (2 : ℝ) ^ |(p - 2) / 2| *
        (cappedGradientBase ε L a ^ ((p - 2) / 2) * ‖a‖ ^ 2) := by
      rw [hm, Real.rpow_two, show |(p - 2) / 2| = t from abs_of_nonneg ht]
      simpa only [← mul_assoc, hc, one_mul] using hh
    exact hlarge.trans (le_add_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1))
  · have ht0 : t ≤ 0 := le_of_not_ge ht
    have hm : min p 2 = p := min_eq_left (by dsimp [t] at ht0; linarith)
    have hb : cappedGradientBase ε L a ≤ 2 * ‖a‖ ^ 2 :=
      (cappedGradientBase_le_epsilon_norm_sq ε L hLp a).trans (by linarith)
    have hpow := Real.rpow_le_rpow_of_nonpos hbase hb ht0
    have hc : (2 : ℝ) ^ (-t) * (2 : ℝ) ^ t = 1 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      simp only [neg_add_cancel, Real.rpow_zero]
    have halg : (2 : ℝ) ^ (-t) * ((2 * ‖a‖ ^ 2) ^ t * ‖a‖ ^ 2) = ‖a‖ ^ p := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg ‖a‖)]
      calc
        _ = ((2 : ℝ) ^ (-t) * (2 : ℝ) ^ t) * ((‖a‖ ^ 2) ^ t * ‖a‖ ^ 2) := by ring
        _ = (‖a‖ ^ 2) ^ (t + 1) := by rw [hc, one_mul, Real.rpow_add (sq_pos_of_pos hn0), Real.rpow_one]
        _ = ‖a‖ ^ p := by rw [← Real.rpow_natCast_mul hn0.le]; congr 1; dsimp [t]; norm_num; ring
    have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow (sq_nonneg ‖a‖))
      (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-t))
    rw [halg] at hh
    have hlarge : ‖a‖ ^ min p 2 ≤ (2 : ℝ) ^ |(p - 2) / 2| *
        (cappedGradientBase ε L a ^ ((p - 2) / 2) * ‖a‖ ^ 2) := by
      simpa only [hm, show |(p - 2) / 2| = -t from abs_of_nonpos ht0] using hh
    exact hlarge.trans (le_add_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1))


end WeightedCalderon.CriticalRegularity
