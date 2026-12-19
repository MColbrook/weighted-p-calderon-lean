module

public import CappedWeightedPowerMap

/-!
# Uniform relative derivative bounds for the actual weighted half-power map

The squared map size is exactly the constitutive weight times the test
weight times |a|^2. Its true derivative is bounded by the square root of that
weight, with an explicit factor depending only on p and the test power.
A separate finite global Lipschitz witness is constructed for each fixed
regularization, enabling the genuine weak Sobolev chain rule. That global
witness is not claimed uniform as the regularizations are removed.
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

def cappedPowerFactor (p r : ℝ) : ℝ := max 1 (p / 2) + r / 2 + 2

def cappedWeightedPowerLipBound (p ε L r τ : ℝ) : NNReal :=
  (cappedPowerFactor p r *
    max (ε ^ ((p - 2) / 4)) ((ε + L) ^ ((p - 2) / 4)) *
    max (1 ^ (r / 4)) ((1 + τ) ^ (r / 4))).toNNReal

theorem cappedWeightedPowerTensor_apply_norm_le (p ε L r τ : ℝ)
    (hp : 1 < p) (hε : 0 < ε) (hL : 0 < L) (hr : 0 ≤ r) (hτ : 0 < τ) (a v : E) :
    ‖cappedWeightedPowerTensor p ε L r τ a v‖ ≤
      cappedPowerFactor p r * (cappedGradientBase ε L a ^ ((p - 2) / 4)) *
        (cappedGradientBase 1 τ a ^ (r / 4)) * ‖v‖ := by
  let α0 := cappedGradientBase ε L a ^ ((p - 2) / 4)
  let α1 := cappedGradientBase 1 τ a ^ (r / 4)
  let T0 := cappedRegularizedTensor ((p + 2) / 2) 1 ε L a
  let T1 := cappedRegularizedTensor (r / 2 + 2) 1 1 τ a
  have hα0 : 0 ≤ α0 := (Real.rpow_pos_of_pos (cappedGradientBase_pos ε L hε hL a) _).le
  have hα1 : 0 ≤ α1 := (Real.rpow_pos_of_pos (cappedGradientBase_pos 1 τ (by norm_num) hτ a) _).le
  have hp0 : 1 < (p + 2) / 2 := by linarith
  have hp1 : 1 < r / 2 + 2 := by linarith
  have he0 : (((p + 2) / 2) - 2) / 2 = (p - 2) / 4 := by ring
  have hm0 : (p + 2) / 2 - 1 = p / 2 := by ring
  have he1 : (r / 2 + 2 - 2) / 2 = r / 4 := by ring
  have hm1 : max 1 (r / 2 + 2 - 1) = 1 + r / 2 := by rw [max_eq_right (by linarith)]; ring
  have h0 : ‖T0 v‖ ≤ (α0 * max 1 (p / 2)) * ‖v‖ := by
    simpa only [one_mul, he0, hm0] using
      capped_tensor_apply_relative_norm_le ((p + 2) / 2) 1 ε L hp0 (by norm_num) hε hL a v
  have h1 : ‖T1 v‖ ≤ (α1 * (1 + r / 2)) * ‖v‖ := by
    simpa only [one_mul, he1, hm1] using
      capped_tensor_apply_relative_norm_le (r / 2 + 2) 1 1 τ hp1 (by norm_num) (by norm_num) hτ a v
  change ‖α1 • T0 v + α0 • T1 v - (α0 * α1) • v‖ ≤ _
  calc
    _ ≤ ‖α1 • T0 v‖ + ‖α0 • T1 v‖ + ‖(α0 * α1) • v‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ = α1 * ‖T0 v‖ + α0 * ‖T1 v‖ + (α0 * α1) * ‖v‖ := by
      simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hα0, abs_of_nonneg hα1,
        abs_of_nonneg (mul_nonneg hα0 hα1)]
    _ ≤ α1 * ((α0 * max 1 (p / 2)) * ‖v‖) +
        α0 * ((α1 * (1 + r / 2)) * ‖v‖) + (α0 * α1) * ‖v‖ := by gcongr
    _ = _ := by dsimp [cappedPowerFactor]; ring

theorem capped_half_weights_sq (p ε L r τ : ℝ)
    (hε : 0 < ε) (hL : 0 < L) (hτ : 0 < τ) (a : E) :
    (cappedGradientBase ε L a ^ ((p - 2) / 4)) ^ 2 = cappedGradientBase ε L a ^ ((p - 2) / 2) ∧
      (cappedGradientBase 1 τ a ^ (r / 4)) ^ 2 = cappedGradientBase 1 τ a ^ (r / 2) := by
  have h0 := cappedGradientBase_pos ε L hε hL a
  have h1 := cappedGradientBase_pos 1 τ (by norm_num) hτ a
  constructor
  · rw [← Real.rpow_two, ← Real.rpow_mul h0.le]
    congr 1
    ring
  · rw [← Real.rpow_two, ← Real.rpow_mul h1.le]
    congr 1
    ring

theorem cappedWeightedPowerMap_norm_sq (p ε L r τ : ℝ)
    (hε : 0 < ε) (hL : 0 < L) (hτ : 0 < τ) (a : E) :
    ‖cappedWeightedPowerMap p ε L r τ a‖ ^ 2 =
      (cappedGradientBase ε L a ^ ((p - 2) / 2)) *
        (cappedGradientBase 1 τ a ^ (r / 2)) * ‖a‖ ^ 2 := by
  have he : (r / 2 + 2 - 2) / 2 = r / 4 := by ring
  have h0 := Real.rpow_pos_of_pos (cappedGradientBase_pos ε L hε hL a) ((p - 2) / 4)
  have h1 := Real.rpow_pos_of_pos (cappedGradientBase_pos 1 τ (by norm_num) hτ a) (r / 4)
  obtain ⟨hs0, hs1⟩ := capped_half_weights_sq p ε L r τ hε hL hτ a
  simp only [cappedWeightedPowerMap, cappedRegularizedFlux, one_mul, he,
    norm_smul, Real.norm_eq_abs, abs_of_pos h0, abs_of_pos h1, mul_pow, hs0, hs1, mul_assoc]

theorem cappedWeightedPowerTensor_norm_sq_le (p ε L r τ : ℝ)
    (hp : 1 < p) (hε : 0 < ε) (hL : 0 < L) (hr : 0 ≤ r) (hτ : 0 < τ) (a v : E) :
    ‖cappedWeightedPowerTensor p ε L r τ a v‖ ^ 2 ≤
      (cappedPowerFactor p r) ^ 2 * (cappedGradientBase ε L a ^ ((p - 2) / 2)) *
        (cappedGradientBase 1 τ a ^ (r / 2)) * ‖v‖ ^ 2 := by
  have hn := cappedWeightedPowerTensor_apply_norm_le p ε L r τ hp hε hL hr hτ a v
  have hs := pow_le_pow_left₀ (norm_nonneg _) hn 2
  obtain ⟨hs0, hs1⟩ := capped_half_weights_sq p ε L r τ hε hL hτ a
  simpa only [mul_pow, hs0, hs1] using hs

theorem cappedWeightedPowerMap_lipschitz (p ε L r τ : ℝ)
    (hp : 1 < p) (hε : 0 < ε) (hL : 0 < L) (hr : 0 ≤ r) (hτ : 0 < τ) :
    LipschitzWith (cappedWeightedPowerLipBound p ε L r τ) (cappedWeightedPowerMap p ε L r τ : E → E) := by
  let B0 := max (ε ^ ((p - 2) / 4)) ((ε + L) ^ ((p - 2) / 4))
  let B1 := max (1 ^ (r / 4)) ((1 + τ) ^ (r / 4))
  let C := cappedPowerFactor p r * B0 * B1
  have hfactor : 0 ≤ cappedPowerFactor p r := by
    have hh := le_max_left (1 : ℝ) (p / 2)
    dsimp [cappedPowerFactor]
    linarith
  have hB0 : 0 ≤ B0 := (Real.rpow_pos_of_pos hε _).le.trans (le_max_left _ _)
  have hB1 : 0 ≤ B1 := (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 1) _).le.trans (le_max_left _ _)
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg hfactor hB0) hB1
  apply lipschitzWith_of_nnnorm_fderiv_le
    ((cappedWeightedPowerMap_contDiff p ε L r τ hε hL hτ).differentiable (by simp))
  intro a
  rw [(hasFDerivAt_cappedWeightedPowerMap p ε L r τ hε hL hτ a).fderiv]
  apply ContinuousLinearMap.opNorm_le_bound _ (NNReal.coe_nonneg _)
  intro v
  have h0 := (cappedGradientBase_rpow_bounds ((p - 2) / 4) ε L hε hL a).2
  have h1 := (cappedGradientBase_rpow_bounds (r / 4) 1 τ (by norm_num) hτ a).2
  have hα0 := (Real.rpow_pos_of_pos (cappedGradientBase_pos ε L hε hL a) ((p - 2) / 4)).le
  have hα1 := (Real.rpow_pos_of_pos (cappedGradientBase_pos 1 τ (by norm_num) hτ a) (r / 4)).le
  have hb : ‖cappedWeightedPowerTensor p ε L r τ a v‖ ≤ C * ‖v‖ := by
    refine (cappedWeightedPowerTensor_apply_norm_le p ε L r τ hp hε hL hr hτ a v).trans ?_
    have hprod : cappedPowerFactor p r * cappedGradientBase ε L a ^ ((p - 2) / 4) *
        cappedGradientBase 1 τ a ^ (r / 4) ≤ C :=
      mul_le_mul (mul_le_mul_of_nonneg_left h0 hfactor) h1 hα1 (mul_nonneg hfactor hB0)
    exact mul_le_mul_of_nonneg_right hprod (norm_nonneg _)
  simpa only [cappedWeightedPowerLipBound, B0, B1, C, Real.coe_toNNReal _ hC] using hb


end WeightedCalderon.CriticalRegularity
