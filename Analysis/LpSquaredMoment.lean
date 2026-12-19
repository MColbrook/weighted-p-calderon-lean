module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

/-!
# Actual integral moment bound from the true squared Lq norm

The integral identity, integrability and exponent cancellations are proved
for actual measurable functions, using Mathlib's Lq norm formula. No
numerical or integrability oracle is used.
Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter
open scoped ENNReal

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

theorem integral_norm_rpow_le_of_sq_eLpNorm_le
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    (μ : Measure α) {q : ENNReal} (hq0 : q ≠ 0) (hqtop : q ≠ ⊤)
    {f : α → E} (hf : MemLp f q μ) (A : ℝ)
    (hbound : (eLpNorm f q μ).toReal ^ 2 ≤ A) :
    Integrable (fun x => ‖f x‖ ^ q.toReal) μ ∧
      (∫ x, ‖f x‖ ^ q.toReal ∂μ) ≤ A ^ (q.toReal / 2) := by
  have hq : 0 < q.toReal := ENNReal.toReal_pos hq0 hqtop
  have hi := hf.integrable_norm_rpow hq0 hqtop
  have hI : 0 ≤ ∫ x, ‖f x‖ ^ q.toReal ∂μ :=
    integral_nonneg (fun x => Real.rpow_nonneg (norm_nonneg _) _)
  have hn : (eLpNorm f q μ).toReal = (∫ x, ‖f x‖ ^ q.toReal ∂μ) ^ q.toReal⁻¹ := by
    rw [MemLp.eLpNorm_eq_integral_rpow_norm hq0 hqtop hf,
      ENNReal.toReal_ofReal (Real.rpow_nonneg hI _)]
  have hId : (eLpNorm f q μ).toReal ^ q.toReal = ∫ x, ‖f x‖ ^ q.toReal ∂μ := by
    rw [hn, Real.rpow_inv_rpow hI hq.ne']
  have he : ((eLpNorm f q μ).toReal ^ 2) ^ (q.toReal / 2) =
      (eLpNorm f q μ).toReal ^ q.toReal := by
    rw [← Real.rpow_two, ← Real.rpow_mul ENNReal.toReal_nonneg]
    congr 1
    ring
  refine ⟨hi, ?_⟩
  rw [← hId, ← he]
  exact Real.rpow_le_rpow (sq_nonneg _) hbound (by positivity)


end WeightedCalderon.CriticalRegularity
