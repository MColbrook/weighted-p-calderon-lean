module

public import CappedMinimumGrowth
public import CappedUniformMinimizerEnergy

/-!
# Uniform actual global min(p,2)-gradient budget

The true capped relative energy bounds the genuine min(p,2) norm-power
integral on every bounded measurable domain. Its integrability follows
from actual finite-measure exponent restriction of the native H1 gradient.
No global Lp control of capped gradients is imposed when p>2.
Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev Topology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

theorem native_capped_minimum_power_integral_budget {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩb : Bornology.IsBounded Ω)
    (p ε L : ℝ) (hp : 1 < p) (hε : 0 < ε) (hε1 : ε ≤ 1) (hL : 1 ≤ L)
    (U : WkpSpaceOn n 1 2 Ω) (E0 : ℝ)
    (henergy : (∫ x, nativeCappedRelativeSize p ε L U x ∂domainMeasure n Ω) ≤ E0) :
    Integrable (fun x => ‖wkpGradientCLM U x‖ ^ min p 2) (domainMeasure n Ω) ∧
      (∫ x, ‖wkpGradientCLM U x‖ ^ min p 2 ∂domainMeasure n Ω) ≤
        (domainMeasure n Ω).real univ + (2 : ℝ) ^ |(p - 2) / 2| * E0 := by
  letI : IsFiniteMeasure (domainMeasure n Ω) := ⟨by
    simpa only [domainMeasure, Measure.restrict_apply_univ] using hΩb.measure_lt_top (μ := volume)⟩
  have hq : 0 < min p 2 := lt_min (by linarith) (by norm_num)
  have hmem : MemLp (fun x => wkpGradientCLM U x) (ENNReal.ofReal (min p 2)) (domainMeasure n Ω) :=
    (Lp.memLp (wkpGradientCLM U)).mono_exponent (by
      rw [← ENNReal.ofReal_ofNat (n := 2)]
      exact ENNReal.ofReal_le_ofReal (min_le_right p 2))
  have hi : Integrable (fun x => ‖wkpGradientCLM U x‖ ^ min p 2) (domainMeasure n Ω) := by
    simpa only [ENNReal.toReal_ofReal hq.le] using
      hmem.integrable_norm_rpow (by positivity) (by simp)
  have hsize := nativeCappedRelativeSize_integrable p ε L hp hε
    (lt_of_lt_of_le zero_lt_one hL) U
  let C := (2 : ℝ) ^ |(p - 2) / 2|
  have hC : 0 ≤ C := Real.rpow_nonneg (by norm_num) _
  have hh := integral_mono_ae hi ((integrable_const (1 : ℝ)).add (hsize.const_mul C))
    (Eventually.of_forall fun x => capped_relative_size_controls_min_power p ε L hp hε hε1 hL
      (wkpGradientCLM U x))
  have heq : (∫ x, 1 + C * nativeCappedRelativeSize p ε L U x ∂domainMeasure n Ω) =
      (domainMeasure n Ω).real univ + C * (∫ x, nativeCappedRelativeSize p ε L U x ∂domainMeasure n Ω) := by
    rw [integral_add (integrable_const (1 : ℝ)) (hsize.const_mul C), integral_const,
      integral_const_mul, smul_eq_mul, mul_one]
  exact ⟨hi, hh.trans (heq.trans_le (add_le_add le_rfl (mul_le_mul_of_nonneg_left henergy hC)))⟩


end WeightedCalderon.CriticalRegularity
