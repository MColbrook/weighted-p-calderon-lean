module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Tactic

/-!
# Concrete native exponent for the original-parameter-independent scalar limit

This globally valid NNReal exponent lies in [1,2], and equals min(p,2)
for every source p>1. Hence its native graph spaces are well-defined
without a supplied exponent fact. Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory
open scoped ENNReal NNReal

set_option backward.isDefEq.respectTransparency false

def cappedMinimumExponent (p : ℝ) : NNReal := max 1 (Real.toNNReal (min p 2))

instance cappedMinimumExponent_fact (p : ℝ) : Fact (1 ≤ (cappedMinimumExponent p : ENNReal)) :=
  ⟨by exact_mod_cast (le_max_left (1 : NNReal) (Real.toNNReal (min p 2)))⟩

theorem cappedMinimumExponent_coe (p : ℝ) (hp : 1 < p) :
    (cappedMinimumExponent p : ℝ) = min p 2 := by
  have hq : (1 : ℝ) ≤ min p 2 := le_min hp.le (by norm_num)
  have hq' : (1 : NNReal) ≤ Real.toNNReal (min p 2) := by
    exact_mod_cast (show (1 : ℝ) ≤ (Real.toNNReal (min p 2) : ℝ) by
      rw [Real.coe_toNNReal _ (by linarith : 0 ≤ min p 2)]
      exact hq)
  unfold cappedMinimumExponent
  rw [max_eq_right hq', Real.coe_toNNReal _ (by linarith : 0 ≤ min p 2)]

theorem cappedMinimumExponent_le_two (p : ℝ) : cappedMinimumExponent p ≤ 2 := by
  apply max_le (by norm_num)
  exact (Real.toNNReal_le_toNNReal (min_le_right p 2)).trans (by norm_num)

theorem cappedMinimumExponent_ennreal_le_two (p : ℝ) :
    (cappedMinimumExponent p : ENNReal) ≤ 2 := by
  exact_mod_cast cappedMinimumExponent_le_two p

theorem cappedMinimumExponent_gt_one (p : ℝ) (hp : 1 < p) :
    (1 : NNReal) < cappedMinimumExponent p := by
  have hh : (1 : ℝ) < (cappedMinimumExponent p : ℝ) := by
    rw [cappedMinimumExponent_coe p hp]
    exact lt_min hp (by norm_num)
  exact_mod_cast hh


end WeightedCalderon.CriticalRegularity
