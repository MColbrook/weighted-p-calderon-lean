module

public import SmoothWeightGlobalExtension
public import PDE.Analysis.Calculus.Gradient

/-!
# Actual global logarithmic coefficient and Hessian bounds

The constants are constructed solely from a compact smooth logarithmic
weight. They precede all weak unknowns and regularization parameters.
The second bound is for the true Frechet derivative of Mathlib's gradient,
not a supplied coefficient graph or a bound on a PDE unknown.
Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter
open scoped InnerProductSpace ContDiff

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

theorem smooth_compact_derivative_norm_bound {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hfc : HasCompactSupport f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖fderiv ℝ f x‖ ≤ C := by
  have hdf : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
  obtain ⟨C, hC⟩ := hfc.exists_bound_of_continuousOn hdf.continuousOn
  refine ⟨max 0 C, le_max_left _ _, ?_⟩
  intro x
  by_cases hx : x ∈ tsupport f
  · exact (hC x hx).trans (le_max_right _ _)
  · rw [fderiv_of_notMem_tsupport ℝ hx, norm_zero]
    exact le_max_left _ _

theorem hasCompactSupport_actual_gradient {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    (b : E → ℝ) (hbc : HasCompactSupport b) : HasCompactSupport (gradient b) := by
  apply hbc.of_isClosed_subset (isClosed_tsupport _)
  change closure (Function.support (gradient b)) ⊆ tsupport b
  apply closure_minimal ?_ (isClosed_tsupport _)
  intro x hx
  by_contra hout
  have hgzero : gradient b x = 0 := by
    change (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ b x) = 0
    rw [fderiv_of_notMem_tsupport ℝ hout, map_zero]
  exact hx hgzero

theorem exists_actual_log_weight_jet_bounds {n : ℕ}
    (b : WeakProblem.Space n → ℝ) (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hbc : HasCompactSupport b) :
    ∃ B0 B1 B2 : ℝ, 0 ≤ B0 ∧ 0 ≤ B1 ∧ 0 ≤ B2 ∧
      ∀ x, |b x| ≤ B0 ∧ ‖gradient b x‖ ≤ B1 ∧ ‖fderiv ℝ (gradient b) x‖ ≤ B2 := by
  obtain ⟨B0, B1, hB0, hB1, hbound⟩ := smooth_compact_scalar_and_gradient_bounds b hb hbc
  obtain ⟨B2, hB2, hsecond⟩ := smooth_compact_derivative_norm_bound (gradient b)
    (PDE.Analysis.contDiff_top_gradient hb) (hasCompactSupport_actual_gradient b hbc)
  exact ⟨B0, B1, B2, hB0, hB1, hB2, fun x => ⟨(hbound x).1, (hbound x).2, hsecond x⟩⟩


end WeightedCalderon.CriticalRegularity
