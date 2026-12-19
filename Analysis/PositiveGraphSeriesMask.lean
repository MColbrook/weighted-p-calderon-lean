module

public import PositiveGraphSeriesWeights
public import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# Actual continuous positive mask from a countable cutoff cover

The explicitly weighted infinite cutoff sum is a genuine everywhere
summable continuous function, bounded by two and strictly positive at
every point covered by a positive cutoff. It need not have compact
support inside the domain; its H10 product graphs will be constructed
by the convergent graph series separately.
Author: Codex AI; Mathlib uniform series continuity.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open Filter
open scoped Topology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {X : Type*}

def compactnessSeriesMask (B : ℕ → ℝ) (η : ℕ → X → ℝ) (x : X) : ℝ :=
  ∑' i, compactnessSeriesWeight B i * η i x

theorem compactnessSeriesMask_term_norm_bound (B : ℕ → ℝ) (η : ℕ → X → ℝ)
    (hη : ∀ i x, 0 ≤ η i x ∧ η i x ≤ 1) (i : ℕ) (x : X) :
    ‖compactnessSeriesWeight B i * η i x‖ ≤ (1 / 2 : ℝ) ^ i := by
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (compactnessSeriesWeight_pos B i).le (hη i x).1)]
  exact (mul_le_of_le_one_right (compactnessSeriesWeight_pos B i).le (hη i x).2).trans
    (compactnessSeriesWeight_le_geometric B i)

theorem compactnessSeriesMask_summable (B : ℕ → ℝ) (η : ℕ → X → ℝ)
    (hη : ∀ i x, 0 ≤ η i x ∧ η i x ≤ 1) (x : X) :
    Summable (fun i => compactnessSeriesWeight B i * η i x) :=
  (summable_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).of_norm_bounded
    (fun i => compactnessSeriesMask_term_norm_bound B η hη i x)

theorem compactnessSeriesMask_nonneg (B : ℕ → ℝ) (η : ℕ → X → ℝ)
    (hη : ∀ i x, 0 ≤ η i x ∧ η i x ≤ 1) (x : X) :
    0 ≤ compactnessSeriesMask B η x :=
  tsum_nonneg fun i => mul_nonneg (compactnessSeriesWeight_pos B i).le (hη i x).1

theorem compactnessSeriesMask_pos (B : ℕ → ℝ) (η : ℕ → X → ℝ)
    (hη : ∀ i x, 0 ≤ η i x ∧ η i x ≤ 1) (x : X) (hcover : ∃ i, 0 < η i x) :
    0 < compactnessSeriesMask B η x := by
  obtain ⟨i, hi⟩ := hcover
  exact (mul_pos (compactnessSeriesWeight_pos B i) hi).trans_le
    ((compactnessSeriesMask_summable B η hη x).le_tsum i
      (fun j _ => mul_nonneg (compactnessSeriesWeight_pos B j).le (hη j x).1))

theorem compactnessSeriesMask_continuous [TopologicalSpace X]
    (B : ℕ → ℝ) (η : ℕ → X → ℝ) (hηcont : ∀ i, Continuous (η i))
    (hη : ∀ i x, 0 ≤ η i x ∧ η i x ≤ 1) :
    Continuous (compactnessSeriesMask B η) :=
  continuous_tsum (fun i => continuous_const.mul (hηcont i))
    (summable_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1))
    (fun i x => compactnessSeriesMask_term_norm_bound B η hη i x)

theorem compactnessSeriesMask_le_two (B : ℕ → ℝ) (η : ℕ → X → ℝ)
    (hη : ∀ i x, 0 ≤ η i x ∧ η i x ≤ 1) (x : X) :
    compactnessSeriesMask B η x ≤ 2 := by
  have hsum : HasSum (fun i : ℕ => (1 / 2 : ℝ) ^ i) 2 := by
    convert hasSum_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1) using 1 <;> norm_num
  exact (le_abs_self _).trans
    (tsum_of_norm_bounded hsum (fun i => compactnessSeriesMask_term_norm_bound B η hη i x))


end WeightedCalderon.CriticalRegularity
