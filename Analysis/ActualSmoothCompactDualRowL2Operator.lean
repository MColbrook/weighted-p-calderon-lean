module
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Topology.Algebra.Support
/-! A smooth compact H-valued row defines an actual bounded operator on the
full continuous real dual of H. The L2 element, AE reading, single norm bound,
and global smooth compact scalar reading are constructed, with no output
certificate. Reuses Mathlib's strong measurability of compact support,
MemLp.of_bound, and continuous-bilinear compLpL₂. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.BoundarySobolev
open MeasureTheory
open scoped ENNReal ContDiff
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 24000

theorem exists_actual_smooth_compact_dual_row_L2_operator
    {X E H : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [OpensMeasurableSpace E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (μ : Measure X) [IsFiniteMeasure μ]
    (q : X → E) (hq : Measurable q)
    (R : E → H) (hR : ContDiff ℝ ∞ R) (hRc : HasCompactSupport R)
    (M : ℝ) (hM : ∀ x, ‖R x‖ ≤ M) :
    ∃ (T : (H →L[ℝ] ℝ) →L[ℝ] Lp ℝ 2 μ) (C : ℝ),
      0 < C ∧
      (∀ F : H →L[ℝ] ℝ,
        (T F : X → ℝ) =ᵐ[μ] fun x => F (R (q x))) ∧
      (∀ F : H →L[ℝ] ℝ, ‖T F‖ ≤ C * ‖F‖) ∧
      (∀ F : H →L[ℝ] ℝ, ContDiff ℝ ∞ (fun x => F (R x))) ∧
      (∀ F : H →L[ℝ] ℝ, HasCompactSupport (fun x => F (R x))) := by
  classical
  have hSM : StronglyMeasurable (fun x => R (q x)) :=
    (hR.continuous.stronglyMeasurable_of_hasCompactSupport hRc).comp_measurable hq
  have hLp : MemLp (fun x => R (q x)) 2 μ :=
    MemLp.of_bound hSM.aestronglyMeasurable M
      (ae_of_all μ fun x => hM (q x))
  let rowLp : Lp H 2 μ := hLp.toLp (fun x => R (q x))
  let T : (H →L[ℝ] ℝ) →L[ℝ] Lp ℝ 2 μ :=
    ((ContinuousLinearMap.id ℝ (H →L[ℝ] ℝ)).compLpL₂ 2 μ).flip rowLp
  refine ⟨T, ‖rowLp‖ + 1, by positivity, ?_, ?_, ?_, ?_⟩
  · intro F
    change (F.compLp rowLp : X → ℝ) =ᵐ[μ] fun x => F (R (q x))
    filter_upwards [F.coeFn_compLp rowLp, hLp.coeFn_toLp] with x hx hrow
    exact hx.trans (congrArg F hrow)
  · intro F
    change ‖F.compLp rowLp‖ ≤ (‖rowLp‖ + 1) * ‖F‖
    calc
      ‖F.compLp rowLp‖ ≤ ‖F‖ * ‖rowLp‖ := F.norm_compLp_le rowLp
      _ = ‖rowLp‖ * ‖F‖ := mul_comm _ _
      _ ≤ (‖rowLp‖ + 1) * ‖F‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  · intro F
    exact F.contDiff.comp hR
  · intro F
    exact hRc.comp_left F.map_zero

end WeightedCalderon.BoundarySobolev
end
