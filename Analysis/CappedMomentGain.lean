module

public import CappedUniformNormalizedStep
public import LpSquaredMoment

/-!
# Actual inner weighted moments from the normalized vector Sobolev gain

The cutoff equals one on the inner set. Restricting the genuine Lq class
and using the exact squared-norm identity constructs the true integral
moment, with the exponent q/2 and the same displayed numerical budget.
Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev ContDiff Topology Distributions

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

theorem normalized_weighted_inner_moment {n : ℕ}
    {V S : Set (EuclideanSpace ℝ (Fin n))} (hS : MeasurableSet S)
    {q : ENNReal} (hq0 : q ≠ 0) (hqtop : q ≠ ⊤)
    (p ε L r : ℝ) (hε : 0 < ε) (hL : 0 < L)
    (η : EuclideanSpace ℝ (Fin n) → ℝ) (hη : ∀ x ∈ S, η x = 1)
    (W : WkpSpaceOn n 2 2 V) (B : ℝ)
    (hm : MemLp (fun x => η x • normalizedWeightedPowerMap p ε L r
      (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)) q (domainMeasure n V))
    (hb : (eLpNorm (fun x => η x • normalizedWeightedPowerMap p ε L r
      (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)) q (domainMeasure n V)).toReal ^ 2 ≤ B) :
    Integrable (fun x => normalizedCappedPowerSize p ε L r
      (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x) ^ (q.toReal / 2))
        ((domainMeasure n V).restrict S) ∧
    (∫ x, normalizedCappedPowerSize p ε L r
      (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x) ^ (q.toReal / 2)
        ∂(domainMeasure n V).restrict S) ≤ B ^ (q.toReal / 2) := by
  let f := fun x => η x • normalizedWeightedPowerMap p ε L r
    (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)
  have hmS : MemLp f q ((domainMeasure n V).restrict S) := hm.restrict S
  have hn : (eLpNorm f q ((domainMeasure n V).restrict S)).toReal ≤
      (eLpNorm f q (domainMeasure n V)).toReal :=
    ENNReal.toReal_mono hm.eLpNorm_ne_top (eLpNorm_mono_measure f Measure.restrict_le_self)
  have hbS := (pow_le_pow_left₀ ENNReal.toReal_nonneg hn 2).trans hb
  obtain ⟨hi, hbound⟩ := integral_norm_rpow_le_of_sq_eLpNorm_le
    ((domainMeasure n V).restrict S) hq0 hqtop hmS B hbS
  have heq : (fun x => ‖f x‖ ^ q.toReal) =ᵐ[(domainMeasure n V).restrict S]
      fun x => normalizedCappedPowerSize p ε L r
        (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x) ^ (q.toReal / 2) := by
    filter_upwards [ae_restrict_mem hS] with x hx
    dsimp [f]
    rw [hη x hx, one_smul, ← normalizedWeightedPowerMap_norm_sq p ε L r hε hL]
    rw [← Real.rpow_two, ← Real.rpow_mul (norm_nonneg _)]
    congr 1
    ring
  exact ⟨hi.congr heq, (integral_congr_ae heq).symm.trans_le hbound⟩

theorem one_add_rpow_le_twopow (z χ : ℝ) (hz : 0 ≤ z) (hχ : 0 ≤ χ) :
    (1 + z) ^ χ ≤ (2 : ℝ) ^ χ * (1 + z ^ χ) := by
  have h2 : 0 ≤ (2 : ℝ) ^ χ := Real.rpow_nonneg (by norm_num) _
  have hzpow : 0 ≤ z ^ χ := Real.rpow_nonneg hz _
  by_cases hz1 : z ≤ 1
  · have hh := Real.rpow_le_rpow (by positivity : 0 ≤ 1 + z) (show 1 + z ≤ 2 by linarith) hχ
    have hl := mul_nonneg h2 hzpow
    nlinarith only [hh, hl]
  · have hz1 : 1 ≤ z := le_of_not_ge hz1
    have hh := Real.rpow_le_rpow (by positivity : 0 ≤ 1 + z) (show 1 + z ≤ 2 * z by linarith) hχ
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hz] at hh
    nlinarith only [hh, h2]


end WeightedCalderon.CriticalRegularity
