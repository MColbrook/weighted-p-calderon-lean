module

public import CappedUniformSize
public import RadialPowerHomeomorph

/-!
# Uniform vanishing bound for the actual capped half-power gradient

The single bound is independent of epsilon in (0,1] and L>=1. Its norm
power min(1,p/2) is strictly positive for every real p>1, including the
singular range p<2. It therefore supplies genuine continuity at zero
when both regularizations are removed. Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter
open scoped InnerProductSpace ContDiff Topology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

def cappedHalfPower (p ε L : ℝ) (a : E) : E :=
  cappedGradientBase ε L a ^ ((p - 2) / 4) • a

theorem cappedHalfPower_zero (p ε L : ℝ) : cappedHalfPower p ε L (0 : E) = 0 := by
  simp only [cappedHalfPower, smul_zero]

theorem cappedHalfPower_norm (p ε L : ℝ) (hε : 0 < ε) (hL : 0 < L) (a : E) :
    ‖cappedHalfPower p ε L a‖ = cappedGradientBase ε L a ^ ((p - 2) / 4) * ‖a‖ := by
  rw [cappedHalfPower, norm_smul, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos (cappedGradientBase_pos ε L hε hL a) _)]

theorem cappedHalfPower_uniform_norm_bound_of_pos (p ε L : ℝ) (hp : 0 < p)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hL : 1 ≤ L) (a : E) :
    ‖cappedHalfPower p ε L a‖ ≤
      (1 + ‖a‖ ^ 2) ^ |(p - 2) / 4| * ‖a‖ ^ min 1 (p / 2) := by
  have hLp : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hbase := cappedGradientBase_pos ε L hε hLp a
  let t := (p - 2) / 4
  have h1s : 0 < 1 + ‖a‖ ^ 2 := by positivity
  rw [cappedHalfPower_norm p ε L hε hLp]
  by_cases ht : 0 ≤ t
  · have hm : min 1 (p / 2) = 1 := min_eq_left (by dsimp [t] at ht; linarith)
    have hb := (cappedGradientBase_le_epsilon_norm_sq ε L hLp a).trans
      (show ε + ‖a‖ ^ 2 ≤ 1 + ‖a‖ ^ 2 by linarith)
    have hh := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hbase.le hb ht) (norm_nonneg a)
    simpa only [hm, Real.rpow_one, show |(p - 2) / 4| = t from abs_of_nonneg ht] using hh
  · have ht0 : t ≤ 0 := le_of_not_ge ht
    have hm : min 1 (p / 2) = p / 2 := min_eq_right (by dsimp [t] at ht0; linarith)
    by_cases ha : a = 0
    · simp only [ha, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero,
        hm, Real.zero_rpow (by linarith : p / 2 ≠ 0)]
      exact le_rfl
    have hn : 0 < ‖a‖ := norm_pos_iff.mpr ha
    have hs : 0 < ‖a‖ ^ 2 := sq_pos_of_pos hn
    have hf := cappedGradientBase_ge_norm_fraction ε L hε.le hL a
    have hpow := Real.rpow_le_rpow_of_nonpos (div_pos hs h1s) hf ht0
    calc
      _ ≤ (‖a‖ ^ 2 / (1 + ‖a‖ ^ 2)) ^ t * ‖a‖ := mul_le_mul_of_nonneg_right hpow hn.le
      _ = (1 + ‖a‖ ^ 2) ^ (-t) * ‖a‖ ^ (2 * t + 1) := by
        rw [Real.div_rpow hs.le h1s.le, div_eq_mul_inv, ← Real.rpow_neg h1s.le,
          ← Real.rpow_natCast_mul hn.le, Real.rpow_add hn, Real.rpow_one]
        ring
      _ = _ := by
        rw [hm, show |(p - 2) / 4| = -t from abs_of_nonpos ht0]
        congr 2
        dsimp [t]
        ring

theorem cappedHalfPower_uniform_norm_bound (p ε L : ℝ) (hp : 1 < p)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hL : 1 ≤ L) (a : E) :
    ‖cappedHalfPower p ε L a‖ ≤
      (1 + ‖a‖ ^ 2) ^ |(p - 2) / 4| * ‖a‖ ^ min 1 (p / 2) :=
  cappedHalfPower_uniform_norm_bound_of_pos p ε L (by linarith) hε hε1 hL a


end WeightedCalderon.CriticalRegularity
