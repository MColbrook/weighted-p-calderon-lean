module

public import CappedUniformEnergy
public import CappedUncappedPowerMap

/-!
# Uniform polynomial bound on the actual relative gradient size

For epsilon<=1 and L>=1 the literal relative size is bounded by
(1+|a|^2)^max(1,p/2), with no regularization-dependent constant. The
negative exponent case uses the true lower bound |a|^2/(1+|a|^2) and
handles a=0 separately, preserving every real p>1.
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

theorem cappedGradientBase_le_epsilon_norm_sq (ε L : ℝ) (hL : 0 < L) (a : E) :
    cappedGradientBase ε L a ≤ ε + ‖a‖ ^ 2 := by
  have h := capped_test_base_le_uncapped L hL a
  dsimp [cappedGradientBase] at h ⊢
  linarith

theorem cappedGradientBase_ge_norm_fraction (ε L : ℝ)
    (hε : 0 ≤ ε) (hL : 1 ≤ L) (a : E) :
    ‖a‖ ^ 2 / (1 + ‖a‖ ^ 2) ≤ cappedGradientBase ε L a := by
  have hs : 0 ≤ ‖a‖ ^ 2 := sq_nonneg _
  have hd0 : 0 < 1 + ‖a‖ ^ 2 := by positivity
  have hd1 : 0 < L + ‖a‖ ^ 2 := by linarith
  have hfrac : ‖a‖ ^ 2 / (1 + ‖a‖ ^ 2) ≤ L * ‖a‖ ^ 2 / (L + ‖a‖ ^ 2) := by
    apply (div_le_div_iff₀ hd0 hd1).2
    nlinarith [mul_nonneg (sub_nonneg.mpr hL) (sq_nonneg (‖a‖ ^ 2))]
  exact hfrac.trans (by unfold cappedGradientBase; linarith)

theorem capped_relative_size_uniform_upper (p ε L : ℝ) (hp : 1 < p)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hL : 1 ≤ L) (a : E) :
    cappedGradientBase ε L a ^ ((p - 2) / 2) * ‖a‖ ^ 2 ≤
      (1 + ‖a‖ ^ 2) ^ max 1 (p / 2) := by
  let s := ‖a‖ ^ 2
  let t := (p - 2) / 2
  have hs : 0 ≤ s := sq_nonneg _
  have h1s : 0 < 1 + s := by positivity
  have hLp : 0 < L := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hL
  have hbase := cappedGradientBase_pos ε L hε hLp a
  have hu : cappedGradientBase ε L a ≤ 1 + s :=
    (cappedGradientBase_le_epsilon_norm_sq ε L hLp a).trans (by dsimp [s]; linarith)
  by_cases ht : 0 ≤ t
  · have hpow := Real.rpow_le_rpow hbase.le hu ht
    have hprod := mul_le_mul hpow (show s ≤ 1 + s by linarith) hs
      (Real.rpow_nonneg h1s.le t)
    have he : t + 1 = p / 2 := by dsimp [t]; ring
    have hm : max 1 (p / 2) = p / 2 := max_eq_right (by dsimp [t] at ht; linarith)
    calc
      _ ≤ (1 + s) ^ t * (1 + s) := hprod
      _ = (1 + s) ^ (p / 2) := by
        calc
          _ = (1 + s) ^ t * (1 + s) ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_add h1s, he]
      _ = _ := by rw [hm]
  · have ht0 : t ≤ 0 := le_of_not_ge ht
    have hm : max 1 (p / 2) = 1 := max_eq_left (by dsimp [t] at ht0; linarith)
    by_cases ha : a = 0
    · simp only [ha, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero,
        Real.one_rpow]
      norm_num
    have hs0 : 0 < s := sq_pos_of_pos (norm_pos_iff.mpr ha)
    have hf := cappedGradientBase_ge_norm_fraction ε L hε.le hL a
    have hpow := Real.rpow_le_rpow_of_nonpos (div_pos hs0 h1s) hf ht0
    have hsmall : s ^ (t + 1) ≤ (1 + s) ^ (t + 1) :=
      Real.rpow_le_rpow hs (by linarith) (by dsimp [t]; linarith)
    calc
      _ ≤ (s / (1 + s)) ^ t * s := mul_le_mul_of_nonneg_right hpow hs
      _ = s ^ (t + 1) * (1 + s) ^ (-t) := by
        rw [Real.div_rpow hs h1s.le, div_eq_mul_inv, ← Real.rpow_neg h1s.le,
          Real.rpow_add hs0, Real.rpow_one]
        ring
      _ ≤ (1 + s) ^ (t + 1) * (1 + s) ^ (-t) :=
        mul_le_mul_of_nonneg_right hsmall (Real.rpow_nonneg h1s.le _)
      _ = 1 + s := by rw [← Real.rpow_add h1s]; norm_num
      _ = _ := by rw [hm, Real.rpow_one]

theorem cappedEnergyDensity_uniform_upper (p ε L : ℝ) (hp : 1 < p)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hL : 1 ≤ L) (a : E) :
    cappedEnergyDensity p 1 ε L a ≤ (1 + ‖a‖ ^ 2) ^ max 1 (p / 2) :=
  (cappedEnergyDensity_relative_upper p ε L hp hε (lt_of_lt_of_le (by norm_num) hL) a).trans
    (capped_relative_size_uniform_upper p ε L hp hε hε1 hL a)


end WeightedCalderon.CriticalRegularity
