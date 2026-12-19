module

public import CappedRelativeDensity

/-!
# Actual relative energy-density bounds with original-cap-independent constants

Convexity and the actual derivative identify both comparisons. The lower
constant is a positive explicit function only of p, with no epsilon/L
loss. These comparisons concern the genuine radial primitive, not a
replacement density or an assumed a priori estimate.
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

theorem capped_constitutive_weight_half_lower (p ε L : ℝ)
    (hε : 0 < ε) (hL : 0 < L) (a : E) :
    ((1 / 4 : ℝ) ^ max ((p - 2) / 2) 0) * cappedGradientBase ε L a ^ ((p - 2) / 2) ≤
      cappedGradientBase ε L ((1 / 2 : ℝ) • a) ^ ((p - 2) / 2) := by
  obtain ⟨hl, hu⟩ := cappedGradientBase_half_bounds ε L hε hL a
  have h0 := cappedGradientBase_pos ε L hε hL a
  have hh := cappedGradientBase_pos ε L hε hL ((1 / 2 : ℝ) • a)
  by_cases hr : 0 ≤ (p - 2) / 2
  · have h := Real.rpow_le_rpow (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) h0.le) hl hr
    simpa only [max_eq_left hr, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 4) h0.le] using h
  · have h := Real.rpow_le_rpow_of_nonpos hh hu (le_of_not_ge hr)
    simpa only [max_eq_right (le_of_not_ge hr), Real.rpow_zero, one_mul] using h

theorem cappedEnergyDensity_relative_lower (p ε L : ℝ) (hp : 1 < p)
    (hε : 0 < ε) (hL : 0 < L) (a : E) :
    cappedRelativeEnergyConstant p *
      (cappedGradientBase ε L a ^ ((p - 2) / 2)) * ‖a‖ ^ 2 ≤ cappedEnergyDensity p 1 ε L a := by
  let x := (1 / 2 : ℝ) • a
  have hd := (hasFDerivAt_cappedEnergyDensity p 1 ε L hε hL x).differentiableAt.hasFDerivAt
  have hplane := convex_univ_supporting_plane
    (cappedEnergyDensity_convex p 1 ε L hp (by norm_num) hε hL) x a hd
  rw [fderiv_cappedEnergyDensity p 1 ε L hε hL] at hplane
  have hdiff : a - x = x := by dsimp [x]; module
  rw [hdiff] at hplane
  have hn : ‖x‖ ^ 2 = ‖a‖ ^ 2 / 4 := by
    dsimp [x]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    ring
  have hdot : innerSL ℝ (cappedRegularizedFlux p 1 ε L x) x =
      cappedGradientBase ε L x ^ ((p - 2) / 2) * (‖a‖ ^ 2 / 4) := by
    simp only [innerSL_apply_apply, cappedRegularizedFlux, one_mul,
      real_inner_smul_left, real_inner_self_eq_norm_sq, hn]
  rw [hdot] at hplane
  have hnonneg := cappedEnergyDensity_nonneg p 1 ε L hp (by norm_num) hε hL x
  have hpow := capped_constitutive_weight_half_lower p ε L hε hL a
  have hmul := mul_le_mul_of_nonneg_right hpow (show 0 ≤ ‖a‖ ^ 2 / 4 by positivity)
  unfold cappedRelativeEnergyConstant
  dsimp [x] at hplane
  nlinarith only [hplane, hnonneg, hmul]

theorem cappedEnergyDensity_relative_upper (p ε L : ℝ) (hp : 1 < p)
    (hε : 0 < ε) (hL : 0 < L) (a : E) :
    cappedEnergyDensity p 1 ε L a ≤
      cappedGradientBase ε L a ^ ((p - 2) / 2) * ‖a‖ ^ 2 := by
  have hd := (hasFDerivAt_cappedEnergyDensity p 1 ε L hε hL a).differentiableAt.hasFDerivAt
  have hplane := convex_univ_supporting_plane
    (cappedEnergyDensity_convex p 1 ε L hp (by norm_num) hε hL) a 0 hd
  rw [fderiv_cappedEnergyDensity p 1 ε L hε hL, cappedEnergyDensity_zero] at hplane
  have hdot : innerSL ℝ (cappedRegularizedFlux p 1 ε L a) (0 - a) =
      -(cappedGradientBase ε L a ^ ((p - 2) / 2) * ‖a‖ ^ 2) := by
    simp only [zero_sub, innerSL_apply_apply, cappedRegularizedFlux, one_mul,
      inner_neg_right, real_inner_smul_left, real_inner_self_eq_norm_sq, mul_neg]
  rw [hdot] at hplane
  linarith


end WeightedCalderon.CriticalRegularity
