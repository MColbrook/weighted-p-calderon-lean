module

public import CappedUniformSize

/-!
# Uniform high-gradient lower and low-gradient upper weights

The true capped constitutive factor has a uniform lower comparison above
unit gradient, with exponent min(p/2,1)-1. Its relative size is uniformly
bounded below unit gradient. These are pointwise facts for every real
p>1, epsilon in (0,1] and L>=1; they assume no unknown-gradient bound.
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

def cappedIterationLowerConstant (p : ℝ) : ℝ :=
  (2 : ℝ) ^ (-|((p - 2) / 2)|)

def cappedIterationBaseExponent (p : ℝ) : ℝ := min 1 (p / 2)

theorem cappedIterationLowerConstant_pos (p : ℝ) : 0 < cappedIterationLowerConstant p := by
  unfold cappedIterationLowerConstant
  positivity

theorem cappedIterationBaseExponent_pos (p : ℝ) (hp : 1 < p) :
    0 < cappedIterationBaseExponent p := by
  unfold cappedIterationBaseExponent
  exact lt_min (by norm_num) (by linarith)

theorem cappedIterationBaseExponent_eq (p : ℝ) :
    cappedIterationBaseExponent p = min ((p - 2) / 2) 0 + 1 := by
  by_cases hp : p ≤ 2
  · rw [cappedIterationBaseExponent, min_eq_right (by linarith), min_eq_left (by linarith)]
    ring
  · rw [cappedIterationBaseExponent, min_eq_left (by linarith), min_eq_right (by linarith)]
    ring

theorem capped_constitutive_weight_high_lower (p ε L : ℝ)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hL : 1 ≤ L) (a : E) (ha : 1 ≤ ‖a‖ ^ 2) :
    cappedIterationLowerConstant p * (‖a‖ ^ 2) ^ min ((p - 2) / 2) 0 ≤
      cappedGradientBase ε L a ^ ((p - 2) / 2) := by
  let s := ‖a‖ ^ 2
  let t := (p - 2) / 2
  have hs : 1 ≤ s := ha
  have hs0 : 0 < s := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hs
  have hLp : 0 < L := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hL
  have hbase := cappedGradientBase_pos ε L hε hLp a
  change (2 : ℝ) ^ (-|t|) * s ^ min t 0 ≤ cappedGradientBase ε L a ^ t
  by_cases ht : 0 ≤ t
  · have hfrac : (1 / 2 : ℝ) ≤ s / (1 + s) := by
      apply (le_div_iff₀ (by positivity : 0 < 1 + s)).2
      linarith
    have hb : (1 / 2 : ℝ) ≤ cappedGradientBase ε L a :=
      hfrac.trans (cappedGradientBase_ge_norm_fraction ε L hε.le hL a)
    have hpow := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2) hb ht
    have he : (1 / 2 : ℝ) ^ t = (2 : ℝ) ^ (-t) := by
      rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      ring
    simpa only [abs_of_nonneg ht,
      min_eq_right ht, Real.rpow_zero, mul_one, he] using hpow
  · have ht0 : t ≤ 0 := le_of_not_ge ht
    have hu : cappedGradientBase ε L a ≤ 2 * s :=
      (cappedGradientBase_le_epsilon_norm_sq ε L hLp a).trans (by dsimp [s]; nlinarith)
    have hpow := Real.rpow_le_rpow_of_nonpos hbase hu ht0
    simpa only [abs_of_nonpos ht0, neg_neg,
      min_eq_left ht0, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hs0.le] using hpow

theorem capped_relative_size_high_lower (p ε L : ℝ) (hp : 1 < p)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hL : 1 ≤ L) (a : E) (ha : 1 ≤ ‖a‖ ^ 2) :
    cappedIterationLowerConstant p * ((1 + ‖a‖ ^ 2) / 2) ^ cappedIterationBaseExponent p ≤
      cappedGradientBase ε L a ^ ((p - 2) / 2) * ‖a‖ ^ 2 := by
  have hs : 0 < ‖a‖ ^ 2 := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) ha
  have hc := cappedIterationLowerConstant_pos p
  have hβ := cappedIterationBaseExponent_pos p hp
  have hpow := Real.rpow_le_rpow
    (show 0 ≤ (1 + ‖a‖ ^ 2) / 2 by positivity)
    (show (1 + ‖a‖ ^ 2) / 2 ≤ ‖a‖ ^ 2 by linarith) hβ.le
  have hh := mul_le_mul_of_nonneg_right
    (capped_constitutive_weight_high_lower p ε L hε hε1 hL a ha) hs.le
  calc
    _ ≤ cappedIterationLowerConstant p * (‖a‖ ^ 2) ^ cappedIterationBaseExponent p :=
      mul_le_mul_of_nonneg_left hpow hc.le
    _ = (cappedIterationLowerConstant p * (‖a‖ ^ 2) ^ min ((p - 2) / 2) 0) * ‖a‖ ^ 2 := by
      rw [cappedIterationBaseExponent_eq, Real.rpow_add hs, Real.rpow_one]
      ring
    _ ≤ _ := hh

theorem capped_relative_size_low_upper (p ε L : ℝ) (hp : 1 < p)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hL : 1 ≤ L) (a : E) (ha : ‖a‖ ^ 2 ≤ 1) :
    cappedGradientBase ε L a ^ ((p - 2) / 2) * ‖a‖ ^ 2 ≤ (2 : ℝ) ^ max 1 (p / 2) := by
  refine (capped_relative_size_uniform_upper p ε L hp hε hε1 hL a).trans ?_
  exact Real.rpow_le_rpow (by positivity) (by linarith)
    (zero_le_one.trans (le_max_left (1 : ℝ) (p / 2)))


end WeightedCalderon.CriticalRegularity
