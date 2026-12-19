module

public import CappedHalfPowerLimit

/-!
# Explicit actual parameters for removing both capped regularizations

The positive zero cutoff is 1/(j+1), the upper cutoff is j+1.
Every sign, range and limiting property is kernel proved.
No numerical computation or native execution is used.
Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open Filter
open scoped Topology

set_option backward.isDefEq.respectTransparency false

def canonicalCappedEpsilon (j : ℕ) : ℝ := 1 / ((j : ℝ)+1)
def canonicalCappedUpper (j : ℕ) : ℝ := (j : ℝ)+1

theorem canonicalCappedEpsilon_pos (j : ℕ) : 0 < canonicalCappedEpsilon j := by
  unfold canonicalCappedEpsilon
  positivity

theorem canonicalCappedEpsilon_le_one (j : ℕ) : canonicalCappedEpsilon j ≤ 1 := by
  unfold canonicalCappedEpsilon
  exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_left (Nat.cast_nonneg j))

theorem canonicalCappedUpper_ge_one (j : ℕ) : 1 ≤ canonicalCappedUpper j := by
  unfold canonicalCappedUpper
  exact le_add_of_nonneg_left (Nat.cast_nonneg j)

theorem canonicalCappedEpsilon_tendsto_zero :
    Tendsto canonicalCappedEpsilon atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

theorem canonicalCappedUpper_tendsto_infty : Tendsto canonicalCappedUpper atTop atTop := by
  apply Filter.tendsto_atTop.2
  intro a
  filter_upwards [eventually_ge_atTop (⌈a⌉₊)] with j hj
  have hja : a ≤ (j : ℝ) := (Nat.le_ceil a).trans (by exact_mod_cast hj)
  unfold canonicalCappedUpper
  linarith


end WeightedCalderon.CriticalRegularity
