module

public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.Analysis.Real.Sqrt

/-!
# A proved real squared Lp norm bound under actual almost-everywhere convergence

This is the bounded Fatou step used to remove auxiliary nonlinear test caps.
Both measurability and genuine Lp membership of the limit are constructed
from the actual approximants. Reuses Mathlib's kernel-checked Fatou theorem.
Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Filter
open scoped ENNReal Topology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

theorem memLp_and_sq_norm_bound_of_ae_tendsto
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    (μ : Measure α) {q : ENNReal} {f : ℕ → α → E} {g : α → E}
    (B : ℝ) (hB : 0 ≤ B)
    (hf : ∀ j, MemLp (f j) q μ)
    (hbound : ∀ j, (eLpNorm (f j) q μ).toReal ^ 2 ≤ B)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun j => f j x) atTop (𝓝 (g x))) :
    MemLp g q μ ∧ (eLpNorm g q μ).toReal ^ 2 ≤ B := by
  have hmeas : AEStronglyMeasurable g μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun j => (hf j).aestronglyMeasurable) hlim
  have he (j : ℕ) : eLpNorm (f j) q μ ≤ ENNReal.ofReal (Real.sqrt B) := by
    apply (ENNReal.le_ofReal_iff_toReal_le (hf j).eLpNorm_ne_top (Real.sqrt_nonneg _)).2
    exact Real.le_sqrt_of_sq_le (hbound j)
  have he' : eLpNorm g q μ ≤ ENNReal.ofReal (Real.sqrt B) :=
    MeasureTheory.Lp.eLpNorm_le_of_ae_tendsto (Filter.Eventually.of_forall he)
      (fun j => (hf j).aestronglyMeasurable) hmeas hlim
  have hmem : MemLp g q μ := he'.trans_lt ENNReal.ofReal_lt_top
  have hn : (eLpNorm g q μ).toReal ≤ Real.sqrt B :=
    (ENNReal.le_ofReal_iff_toReal_le hmem.eLpNorm_ne_top (Real.sqrt_nonneg _)).1 he'
  have hs := pow_le_pow_left₀ ENNReal.toReal_nonneg hn 2
  exact ⟨hmem, hs.trans_eq (Real.sq_sqrt hB)⟩


end WeightedCalderon.CriticalRegularity
