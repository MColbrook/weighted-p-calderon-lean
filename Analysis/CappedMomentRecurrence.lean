module

public import CappedMomentGain

/-!
# Actual next weighted-moment integrability and integral recurrence

The source-specific pointwise growth and a proved true moment gain yield
integrability of the actual next power and its displayed integral budget.
All real powers and almost-everywhere representatives remain literal.
Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace ContDiff

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {α : Type*} [MeasurableSpace α] {μ : Measure α}

theorem normalizedCappedPowerSize_aestronglyMeasurable (p ε L r : ℝ)
    (hε : 0 < ε) (hL : 0 < L) {G : α → E} (hG : AEStronglyMeasurable G μ) :
    AEStronglyMeasurable (fun x => normalizedCappedPowerSize p ε L r (G x)) μ := by
  have hmap : Continuous (normalizedWeightedPowerMap p ε L r : E → E) :=
    continuous_const.smul (uncappedWeightedPowerMap_continuous p ε L r hε hL)
  have hh := ((hmap.comp_aestronglyMeasurable hG).norm).pow 2
  apply hh.congr
  exact Eventually.of_forall fun x => by
    change ‖normalizedWeightedPowerMap p ε L r (G x)‖ ^ 2 = normalizedCappedPowerSize p ε L r (G x)
    exact normalizedWeightedPowerMap_norm_sq p ε L r hε hL (G x)

theorem normalized_weighted_next_integral_bound [IsFiniteMeasure μ]
    (p ε L χ r : ℝ) (hp : 1 < p) (hε : 0 < ε) (hε1 : ε ≤ 1) (hL : 1 ≤ L)
    (hχ : 1 ≤ χ) (hr : 0 ≤ r) {G : α → E} (hG : AEStronglyMeasurable G μ)
    (hmoment : Integrable (fun x => normalizedCappedPowerSize p ε L r (G x) ^ χ) μ) :
    Integrable (fun x => 1 + normalizedCappedPowerSize p ε L (nextCappedTestPower p χ r) (G x)) μ ∧
      (∫ x, 1 + normalizedCappedPowerSize p ε L (nextCappedTestPower p χ r) (G x) ∂μ) ≤
        (cappedPowerGrowthConstant p χ * (2 : ℝ) ^ χ) *
          (μ.real univ + ∫ x, normalizedCappedPowerSize p ε L r (G x) ^ χ ∂μ) := by
  have hLp : 0 < L := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hL
  have hc := cappedIterationLowerConstant_pos p
  have hC : 0 ≤ cappedPowerGrowthConstant p χ := by unfold cappedPowerGrowthConstant; positivity
  have h2 : 0 ≤ (2 : ℝ) ^ χ := Real.rpow_nonneg (by norm_num) _
  have hmain (x : α) : 1 + normalizedCappedPowerSize p ε L (nextCappedTestPower p χ r) (G x) ≤
      (cappedPowerGrowthConstant p χ * (2 : ℝ) ^ χ) *
        (1 + normalizedCappedPowerSize p ε L r (G x) ^ χ) := by
    have hh := normalizedCappedPowerSize_growth p ε L χ r hp hε hε1 hL hχ hr (G x)
    have hpw := one_add_rpow_le_twopow (normalizedCappedPowerSize p ε L r (G x)) χ
      (normalizedCappedPowerSize_nonneg p ε L r hε hLp (G x)) (zero_le_one.trans hχ)
    exact hh.trans ((mul_le_mul_of_nonneg_left hpw hC).trans_eq (by ring))
  have hi := ((integrable_const (1 : ℝ)).add hmoment).const_mul
    (cappedPowerGrowthConstant p χ * (2 : ℝ) ^ χ)
  have hmeas := (aestronglyMeasurable_const (b := (1 : ℝ))).add
    (normalizedCappedPowerSize_aestronglyMeasurable p ε L (nextCappedTestPower p χ r) hε hLp hG)
  have hactual : Integrable (fun x => 1 + normalizedCappedPowerSize p ε L
      (nextCappedTestPower p χ r) (G x)) μ := by
    apply hi.mono' hmeas
    exact Eventually.of_forall fun x => by
      simp only [Pi.add_apply]
      rw [Real.norm_eq_abs, abs_of_nonneg (by
        have hh := normalizedCappedPowerSize_nonneg p ε L (nextCappedTestPower p χ r) hε hLp (G x)
        linarith)]
      exact hmain x
  refine ⟨hactual, ?_⟩
  have hh := integral_mono_ae hactual hi (Eventually.of_forall hmain)
  have heq : (∫ x, (cappedPowerGrowthConstant p χ * (2 : ℝ) ^ χ) *
      (1 + normalizedCappedPowerSize p ε L r (G x) ^ χ) ∂μ) =
      (cappedPowerGrowthConstant p χ * (2 : ℝ) ^ χ) *
        (μ.real univ + ∫ x, normalizedCappedPowerSize p ε L r (G x) ^ χ ∂μ) := by
    rw [integral_const_mul, integral_add (integrable_const _) hmoment, integral_const]
    simp only [smul_eq_mul, mul_one]
  exact hh.trans_eq heq


end WeightedCalderon.CriticalRegularity
