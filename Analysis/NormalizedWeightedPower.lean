module

public import CappedUniformUncappedStep
public import CappedIterationGrowth
public import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-!
# Literal normalized half-power map and actual Sobolev scaling

The normalization is an actual scalar multiple of the proved uncapped
half-power map. Its squared norm is the exact normalized iteration size.
The true Lq homogeneity and budget scaling retain the same source Sobolev
constant, without an artificial exponential loss in the test power.
Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev ContDiff Topology Distributions

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

def normalizedWeightedPowerMap (p ε L r : ℝ) (a : E) : E :=
  ((2 : ℝ) ^ (-r / 4)) • uncappedWeightedPowerMap p ε L r a

theorem normalizedWeightedPowerMap_norm_sq (p ε L r : ℝ)
    (hε : 0 < ε) (hL : 0 < L) (a : E) :
    ‖normalizedWeightedPowerMap p ε L r a‖ ^ 2 = normalizedCappedPowerSize p ε L r a := by
  have hc : 0 < (2 : ℝ) ^ (-r / 4) := Real.rpow_pos_of_pos (by norm_num) _
  have hc2 : ((2 : ℝ) ^ (-r / 4)) ^ 2 = (2 : ℝ) ^ (-r / 2) := by
    rw [← Real.rpow_two, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    ring
  rw [normalizedWeightedPowerMap, norm_smul, Real.norm_eq_abs, abs_of_pos hc, mul_pow,
    hc2, uncappedWeightedPowerMap_norm_sq p ε L r hε hL a]
  unfold normalizedCappedPowerSize
  rw [Real.div_rpow (by positivity : 0 ≤ 1 + ‖a‖ ^ 2) (by norm_num : (0 : ℝ) ≤ 2),
    div_eq_mul_inv ((1 + ‖a‖ ^ 2) ^ (r / 2)) ((2 : ℝ) ^ (r / 2)),
    ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  rw [show -r / 2 = -(r / 2) by ring]
  ring

def normalizedWeightedSizeCutoffBudget {n : ℕ} {V : Set (EuclideanSpace ℝ (Fin n))}
    (p ε L r : ℝ) (η : EuclideanSpace ℝ (Fin n) → ℝ)
    (W : WkpSpaceOn n 2 2 V) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  normalizedCappedPowerSize p ε L r
    (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x) * ((η x) ^ 2 + ‖gradient η x‖ ^ 2)

theorem uncapped_budget_eq_normalized {n : ℕ} {V : Set (EuclideanSpace ℝ (Fin n))}
    (p ε L r : ℝ) (η : EuclideanSpace ℝ (Fin n) → ℝ)
    (W : WkpSpaceOn n 2 2 V) (x : EuclideanSpace ℝ (Fin n)) :
    uncappedWeightedSizeCutoffBudget p ε L r η W x =
      (2 : ℝ) ^ (r / 2) * normalizedWeightedSizeCutoffBudget p ε L r η W x := by
  have hc : (2 : ℝ) ^ (r / 2) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  unfold uncappedWeightedSizeCutoffBudget uncappedWeightedPowerSize normalizedWeightedSizeCutoffBudget
    normalizedCappedPowerSize cappedConstitutiveWeight
  rw [Real.div_rpow (by positivity : 0 ≤ 1 + ‖wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x‖ ^ 2)
    (by norm_num : (0 : ℝ) ≤ 2)]
  field_simp [hc]
  <;> ring

theorem normalized_weighted_gain_of_uncapped_gain {n : ℕ}
    {V : Set (EuclideanSpace ℝ (Fin n))} {q : ENNReal}
    (p ε L r : ℝ) (η : EuclideanSpace ℝ (Fin n) → ℝ)
    (W : WkpSpaceOn n 2 2 V) (A : ℝ)
    (hi : Integrable (normalizedWeightedSizeCutoffBudget p ε L r η W) (domainMeasure n V))
    (hm : MemLp (fun x => η x • uncappedWeightedPowerMap p ε L r
      (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)) q (domainMeasure n V))
    (hb : (eLpNorm (fun x => η x • uncappedWeightedPowerMap p ε L r
      (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)) q (domainMeasure n V)).toReal ^ 2 ≤
      A * (∫ x, uncappedWeightedSizeCutoffBudget p ε L r η W x ∂domainMeasure n V)) :
    MemLp (fun x => η x • normalizedWeightedPowerMap p ε L r
      (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)) q (domainMeasure n V) ∧
    (eLpNorm (fun x => η x • normalizedWeightedPowerMap p ε L r
      (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)) q (domainMeasure n V)).toReal ^ 2 ≤
      A * (∫ x, normalizedWeightedSizeCutoffBudget p ε L r η W x ∂domainMeasure n V) := by
  let c := (2 : ℝ) ^ (-r / 4)
  let f := fun x => η x • uncappedWeightedPowerMap p ε L r
    (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)
  have hc : 0 < c := Real.rpow_pos_of_pos (by norm_num) _
  have heq : (fun x => η x • normalizedWeightedPowerMap p ε L r
      (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)) = c • f := by
    funext x
    dsimp [c, f, normalizedWeightedPowerMap]
    module
  rw [heq]
  refine ⟨hm.const_smul c, ?_⟩
  have hnorm : (eLpNorm (c • f) q (domainMeasure n V)).toReal =
      c * (eLpNorm f q (domainMeasure n V)).toReal := by
    rw [eLpNorm_const_smul, ENNReal.toReal_mul]
    simp only [enorm_eq_nnnorm, ENNReal.coe_toReal, coe_nnnorm, Real.norm_eq_abs, abs_of_pos hc]
  have hc2 : c ^ 2 * (2 : ℝ) ^ (r / 2) = 1 := by
    dsimp [c]
    rw [← Real.rpow_two, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    have he : -r / 4 * 2 + r / 2 = 0 := by ring
    rw [he, Real.rpow_zero]
  have hint : (∫ x, uncappedWeightedSizeCutoffBudget p ε L r η W x ∂domainMeasure n V) =
      (2 : ℝ) ^ (r / 2) * (∫ x, normalizedWeightedSizeCutoffBudget p ε L r η W x ∂domainMeasure n V) := by
    simp only [uncapped_budget_eq_normalized, integral_const_mul]
  rw [hnorm, mul_pow]
  have hh := mul_le_mul_of_nonneg_left hb (sq_nonneg c)
  rw [hint] at hh
  exact hh.trans_eq (by rw [show c ^ 2 * (A * ((2 : ℝ) ^ (r / 2) *
    (∫ x, normalizedWeightedSizeCutoffBudget p ε L r η W x ∂domainMeasure n V))) =
    (c ^ 2 * (2 : ℝ) ^ (r / 2)) * (A * (∫ x, normalizedWeightedSizeCutoffBudget p ε L r η W x ∂domainMeasure n V)) by ring,
    hc2, one_mul])


end WeightedCalderon.CriticalRegularity
