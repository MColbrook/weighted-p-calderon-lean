/-
Portions of the Holder multiplier construction are adapted from
PDEAtlas Team, PDE/Analysis/MeasureTheory/Lp/Modulation.lean,
commit 5667695a5658fd715b2b0066e961f33fe056b258, Apache-2.0.
The present operator accepts an arbitrary bounded measurable scalar.
-/

module

public import Mathlib.MeasureTheory.Function.Holder

@[expose] public section

namespace WeightedCalderon.LpMultiplier

open MeasureTheory
open scoped ENNReal

noncomputable section

variable {X E : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

def boundedScalarLpMultiplier (m : X → ℝ)
    (hm : AEStronglyMeasurable m μ) (C : ℝ)
    (hb : ∀ᵐ x ∂μ, |m x| ≤ C) : Lp E p μ →L[ℝ] Lp E p μ :=
  (ContinuousLinearMap.lsmul ℝ ℝ).holderL μ ∞ p p
    ((memLp_top_of_bound hm C hb).toLp m)

theorem boundedScalarLpMultiplier_ae (m : X → ℝ)
    (hm : AEStronglyMeasurable m μ) (C : ℝ)
    (hb : ∀ᵐ x ∂μ, |m x| ≤ C) (u : Lp E p μ) :
    boundedScalarLpMultiplier m hm C hb u =ᵐ[μ] (fun x => m x • u x) := by
  unfold boundedScalarLpMultiplier
  rw [ContinuousLinearMap.holderL_apply_apply]
  apply (ContinuousLinearMap.coeFn_holder _ _ u).trans
  filter_upwards [(memLp_top_of_bound hm C hb).coeFn_toLp] with x hx
  simpa only [ContinuousLinearMap.lsmul_apply, Function.comp_def] using
    congrArg (fun a : ℝ => a • u x) hx

theorem boundedScalarLpMultiplier_norm_le (m : X → ℝ)
    (hm : AEStronglyMeasurable m μ) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ᵐ x ∂μ, |m x| ≤ C) (u : Lp E p μ) :
    ‖boundedScalarLpMultiplier m hm C hb u‖ ≤ C * ‖u‖ := by
  have hn : ‖boundedScalarLpMultiplier m hm C hb u‖ ≤ ‖C • u‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [boundedScalarLpMultiplier_ae m hm C hb u,
      Lp.coeFn_smul C u, hb] with x hx hs hbx
    rw [hx, hs, Pi.smul_apply, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg hC]
    exact mul_le_mul_of_nonneg_right hbx (norm_nonneg _)
  simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hC] using hn

theorem boundedScalarLpMultiplier_opNorm_le (m : X → ℝ)
    (hm : AEStronglyMeasurable m μ) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ᵐ x ∂μ, |m x| ≤ C) :
    ‖boundedScalarLpMultiplier (E := E) (p := p) m hm C hb‖ ≤ C :=
  (boundedScalarLpMultiplier (E := E) (p := p) m hm C hb).opNorm_le_bound hC
    (fun u => boundedScalarLpMultiplier_norm_le (E := E) (p := p) m hm C hC hb u)


end

end WeightedCalderon.LpMultiplier
