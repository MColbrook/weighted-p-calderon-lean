module

public import CappedHalfPowerLimit
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Actual original nonlinear flux as both capped parameters are removed

The true capped p-flux is a half-power map with positive effective
exponent 2(p-1). This supplies a joint limit and one norm budget for every
p>1, including 1<p<3/2; no singular-power continuity at zero is used.
Author: Codex AI; Mathlib real-power continuity.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter
open scoped InnerProductSpace ContDiff Topology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem cappedRegularizedFlux_halfpower (p γ ε L : ℝ) (a : E) :
    cappedRegularizedFlux p γ ε L a = γ • cappedHalfPower (2 * p - 2) ε L a := by
  unfold cappedRegularizedFlux cappedHalfPower
  rw [smul_smul]
  congr 2
  ring

theorem cappedRegularizedFlux_tendsto {α : Type*} {l : Filter α}
    (p : ℝ) (hp : 1 < p) (γ : ℝ) (ε L : α → ℝ) (a : α → E) (v : E)
    (hεpos : ∀ j, 0 < ε j) (hε1 : ∀ j, ε j ≤ 1) (hLone : ∀ j, 1 ≤ L j)
    (hε : Tendsto ε l (𝓝 0)) (hL : Tendsto L l atTop) (ha : Tendsto a l (𝓝 v)) :
    Tendsto (fun j => cappedRegularizedFlux p γ (ε j) (L j) (a j)) l
      (𝓝 ((γ * ‖v‖ ^ (p - 2)) • v)) := by
  have hh := (cappedHalfPower_tendsto_of_pos (2 * p - 2) (by linarith)
    ε L a v hεpos hε1 hLone hε hL ha).const_smul γ
  have he : (2 * p - 2) / 2 - 1 = p - 2 := by ring
  simpa only [← cappedRegularizedFlux_halfpower, radialPowerMap, he, smul_smul] using! hh

theorem cappedRegularizedFlux_uniform_norm_bound (p γ ε L : ℝ) (hp : 1 < p)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hL : 1 ≤ L) (a : E)
    (N : ℝ) (hN : 0 ≤ N) (ha : ‖a‖ ≤ N) :
    ‖cappedRegularizedFlux p γ ε L a‖ ≤
      |γ| * ((1 + N ^ 2) ^ |(p - 2) / 2| * N ^ min 1 (p - 1)) := by
  rw [cappedRegularizedFlux_halfpower, norm_smul, Real.norm_eq_abs]
  have he : (2 * p - 2 - 2) / 4 = (p - 2) / 2 := by ring
  have he' : (2 * p - 2) / 2 = p - 1 := by ring
  have hb := cappedHalfPower_uniform_norm_bound_of_pos (2 * p - 2) ε L (by linarith) hε hε1 hL a
  simp only [he, he'] at hb
  have hs : ‖a‖ ^ 2 ≤ N ^ 2 := pow_le_pow_left₀ (norm_nonneg a) ha 2
  have hfirst := Real.rpow_le_rpow (by positivity : 0 ≤ 1 + ‖a‖ ^ 2)
    (add_le_add (le_rfl : (1 : ℝ) ≤ 1) hs) (abs_nonneg ((p - 2) / 2))
  have hsecond := Real.rpow_le_rpow (norm_nonneg a) ha
    (le_min zero_le_one (by linarith : 0 ≤ p - 1))
  have hprod := mul_le_mul hfirst hsecond
    (Real.rpow_nonneg (norm_nonneg a) _) (Real.rpow_nonneg (by positivity : 0 ≤ 1 + N ^ 2) _)
  exact mul_le_mul_of_nonneg_left (hb.trans hprod) (abs_nonneg γ)


end WeightedCalderon.CriticalRegularity
