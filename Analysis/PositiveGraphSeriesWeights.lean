module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Tactic

/-!
# Positive summation weights for countably many actual compactness graphs

Every given graph budget is normalized by an explicitly positive weight
so that the norm series is dominated by the real geometric series 2^-i.
The true Banach-space series exists and has norm at most two. Weights are
strictly positive, so a cutoff cover stays positive after summation.
Author: Codex AI; Mathlib geometric series/completeness.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open Filter
open scoped Topology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

def compactnessSeriesWeight (B : ℕ → ℝ) (i : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ i / (1 + |B i|)

theorem compactnessSeriesWeight_pos (B : ℕ → ℝ) (i : ℕ) :
    0 < compactnessSeriesWeight B i := by unfold compactnessSeriesWeight; positivity

theorem compactnessSeriesWeight_le_geometric (B : ℕ → ℝ) (i : ℕ) :
    compactnessSeriesWeight B i ≤ (1 / 2 : ℝ) ^ i := by
  unfold compactnessSeriesWeight
  exact div_le_self (by positivity) (by linarith [abs_nonneg (B i)])

theorem compactnessSeriesWeight_mul_budget_le_geometric (B : ℕ → ℝ) (i : ℕ) :
    compactnessSeriesWeight B i * B i ≤ (1 / 2 : ℝ) ^ i := by
  have hd : 0 < 1 + |B i| := by positivity
  unfold compactnessSeriesWeight
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hd).2
  exact mul_le_mul_of_nonneg_left ((le_abs_self (B i)).trans (by linarith)) (by positivity)

theorem summable_compactnessSeriesWeight (B : ℕ → ℝ) :
    Summable (compactnessSeriesWeight B) := by
  exact (summable_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).of_norm_bounded
    (fun i => by rw [Real.norm_eq_abs, abs_of_pos (compactnessSeriesWeight_pos B i)]; exact compactnessSeriesWeight_le_geometric B i)

theorem weighted_graph_series_summable_and_norm_le_two
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (B : ℕ → ℝ) (T : ℕ → E) (hT : ∀ i, ‖T i‖ ≤ B i) :
    Summable (fun i => compactnessSeriesWeight B i • T i) ∧
      ‖∑' i, compactnessSeriesWeight B i • T i‖ ≤ 2 := by
  have hnorm i : ‖compactnessSeriesWeight B i • T i‖ ≤ (1 / 2 : ℝ) ^ i := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (compactnessSeriesWeight_pos B i)]
    exact (mul_le_mul_of_nonneg_left (hT i) (compactnessSeriesWeight_pos B i).le).trans
      (compactnessSeriesWeight_mul_budget_le_geometric B i)
  have hsum : HasSum (fun i : ℕ => (1 / 2 : ℝ) ^ i) 2 := by
    convert hasSum_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1) using 1 <;> norm_num
  exact ⟨hsum.summable.of_norm_bounded hnorm, tsum_of_norm_bounded hsum hnorm⟩


end WeightedCalderon.CriticalRegularity
