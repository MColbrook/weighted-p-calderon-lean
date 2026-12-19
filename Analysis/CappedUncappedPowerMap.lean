module

public import CappedWeightedPowerBounds
public import CappedFluxLimit

/-!
# Actual removal of the auxiliary power-test cap

Only the auxiliary cap tends to infinity here. The original constitutive
regularizations remain fixed. These are literal pointwise identities and
bounds for the half-power map, with no PDE or solution-limit hypothesis.
Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter
open scoped InnerProductSpace Topology ContDiff

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def uncappedWeightedPowerMap (p ε L r : ℝ) (a : E) : E :=
  (cappedGradientBase ε L a ^ ((p - 2) / 4) * (1 + ‖a‖ ^ 2) ^ (r / 4)) • a

theorem capped_test_base_le_uncapped (τ : ℝ) (hτ : 0 < τ) (a : E) :
    cappedGradientBase 1 τ a ≤ 1 + ‖a‖ ^ 2 := by
  have hs : 0 ≤ ‖a‖ ^ 2 := sq_nonneg _
  have hd : 0 < τ + ‖a‖ ^ 2 := add_pos_of_pos_of_nonneg hτ hs
  dsimp [cappedGradientBase]
  have hh : τ * ‖a‖ ^ 2 / (τ + ‖a‖ ^ 2) ≤ ‖a‖ ^ 2 := by
    apply (div_le_iff₀ hd).2
    nlinarith [sq_nonneg (‖a‖ ^ 2)]
  linarith

theorem tendsto_capped_test_base {ι : Type*} {l : Filter ι} {τ : ι → ℝ}
    (hτ : Tendsto τ l atTop) (a : E) :
    Tendsto (fun j => cappedGradientBase 1 (τ j) a) l (𝓝 (1 + ‖a‖ ^ 2)) := by
  have h0 := tendsto_cappedGradientBase
    (ε := fun _ : ι => (0 : ℝ)) tendsto_const_nhds hτ a
  simpa only [cappedGradientBase, zero_add] using
    (tendsto_const_nhds (x := (1 : ℝ))).add h0

theorem tendsto_cappedWeightedPowerMap {ι : Type*} {l : Filter ι} {τ : ι → ℝ}
    (hτ : Tendsto τ l atTop) (p ε L r : ℝ) (a : E) :
    Tendsto (fun j => cappedWeightedPowerMap p ε L r (τ j) a) l
      (𝓝 (uncappedWeightedPowerMap p ε L r a)) := by
  have hb : 0 < 1 + ‖a‖ ^ 2 := by positivity
  have ht := (tendsto_capped_test_base hτ a).rpow_const
    (Or.inl hb.ne' : 1 + ‖a‖ ^ 2 ≠ 0 ∨ 0 ≤ r / 4)
  have hh := ((tendsto_const_nhds (x := cappedGradientBase ε L a ^ ((p - 2) / 4))).mul ht).smul
    (tendsto_const_nhds (x := a))
  have he : (r / 2 + 2 - 2) / 2 = r / 4 := by ring
  simpa only [cappedWeightedPowerMap, uncappedWeightedPowerMap, cappedRegularizedFlux,
    one_mul, he, smul_smul] using hh

theorem uncappedWeightedPowerMap_continuous (p ε L r : ℝ)
    (hε : 0 < ε) (hL : 0 < L) :
    Continuous (uncappedWeightedPowerMap p ε L r : E → E) := by
  have h0 : Continuous (fun a : E => cappedGradientBase ε L a ^ ((((p + 2) / 2) - 2) / 2)) := (capped_constitutive_weight_contDiff ((p + 2) / 2) ε L hε hL).continuous
  have he : (((p + 2) / 2) - 2) / 2 = (p - 2) / 4 := by ring
  have hweight : Continuous (fun a : E => cappedGradientBase ε L a ^ ((p - 2) / 4)) := by
    simpa only [he] using h0
  have hbase : Continuous (fun a : E => (1 : ℝ) + ‖a‖ ^ 2) :=
    continuous_const.add (continuous_norm.pow 2)
  have hpow : Continuous (fun a : E => (1 + ‖a‖ ^ 2) ^ (r / 4)) :=
    hbase.rpow_const (fun a => Or.inl (by positivity))
  exact (hweight.mul hpow).smul continuous_id

theorem capped_auxiliary_power_le_uncapped (r τ : ℝ) (hr : 0 ≤ r) (hτ : 0 < τ) (a : E) :
    cappedGradientBase 1 τ a ^ (r / 2) ≤ (1 + ‖a‖ ^ 2) ^ (r / 2) := by
  exact Real.rpow_le_rpow (cappedGradientBase_pos 1 τ (by norm_num) hτ a).le
    (capped_test_base_le_uncapped τ hτ a) (by linarith)

theorem uncappedWeightedPowerMap_norm_sq (p ε L r : ℝ)
    (hε : 0 < ε) (hL : 0 < L) (a : E) :
    ‖uncappedWeightedPowerMap p ε L r a‖ ^ 2 =
      (cappedGradientBase ε L a ^ ((p - 2) / 2)) * (1 + ‖a‖ ^ 2) ^ (r / 2) * ‖a‖ ^ 2 := by
  have h0 := cappedGradientBase_pos ε L hε hL a
  have h1 : 0 < 1 + ‖a‖ ^ 2 := by positivity
  have hs0 : (cappedGradientBase ε L a ^ ((p - 2) / 4)) ^ 2 =
      cappedGradientBase ε L a ^ ((p - 2) / 2) := by
    rw [← Real.rpow_two, ← Real.rpow_mul h0.le]
    congr 1
    ring
  have hs1 : ((1 + ‖a‖ ^ 2) ^ (r / 4)) ^ 2 = (1 + ‖a‖ ^ 2) ^ (r / 2) := by
    rw [← Real.rpow_two, ← Real.rpow_mul h1.le]
    congr 1
    ring
  simp only [uncappedWeightedPowerMap, norm_smul, Real.norm_eq_abs,
    abs_of_pos (mul_pos (Real.rpow_pos_of_pos h0 _) (Real.rpow_pos_of_pos h1 _)),
    mul_pow, hs0, hs1, mul_assoc]


end WeightedCalderon.CriticalRegularity
