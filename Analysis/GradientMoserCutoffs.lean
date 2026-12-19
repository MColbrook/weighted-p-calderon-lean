module

public import PDE.Elliptic.Regularity.Interior.DeGiorgi.Cutoffs
public import PDE.Analysis.Calculus.Gradient
public import Mathlib.Tactic

/-!
# Actual dyadic ball cutoff family for the gradient iteration

The radii decrease from R to R/2 and their gaps are R/2^(j+2).
The real smooth compact cutoffs and quantitative derivative bounds are
constructed by the proved PDEAtlas/Mathlib radial cutoff theorem, pinned
commit 5667695a5658fd715b2b0066e961f33fe056b258, Apache-2.0.
Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter Metric
open scoped ENNReal InnerProductSpace ContDiff Distributions

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

def gradientMoserRadius (R : ℝ) (j : ℕ) : ℝ := R / 2 + R / (2 : ℝ) ^ (j + 1)

theorem gradientMoserRadius_pos (R : ℝ) (hR : 0 < R) (j : ℕ) :
    0 < gradientMoserRadius R j := by unfold gradientMoserRadius; positivity

theorem gradientMoserRadius_gap (R : ℝ) (j : ℕ) :
    gradientMoserRadius R j - gradientMoserRadius R (j + 1) = R / (2 : ℝ) ^ (j + 2) := by
  unfold gradientMoserRadius
  rw [show j + 1 + 1 = j + 2 by omega, pow_succ (2 : ℝ) (j + 1)]
  field_simp
  <;> ring

theorem gradientMoserRadius_decreases (R : ℝ) (hR : 0 < R) (j : ℕ) :
    gradientMoserRadius R (j + 1) < gradientMoserRadius R j := by
  have hh : 0 < gradientMoserRadius R j - gradientMoserRadius R (j + 1) := by
    rw [gradientMoserRadius_gap]
    positivity
  linarith

theorem gradientMoserRadius_half_le (R : ℝ) (hR : 0 < R) (j : ℕ) :
    R / 2 ≤ gradientMoserRadius R j := by
  unfold gradientMoserRadius
  exact le_add_of_nonneg_right (div_nonneg hR.le (pow_nonneg (by norm_num) _))

theorem gradientMoserRadius_le (R : ℝ) (hR : 0 < R) (j : ℕ) :
    gradientMoserRadius R j ≤ R := by
  have hh : (2 : ℝ) ≤ (2 : ℝ) ^ (j + 1) := by
    exact le_self_pow₀ (by norm_num) (by omega)
  have hf := div_le_div_of_nonneg_left hR.le (by norm_num : (0 : ℝ) < 2) hh
  unfold gradientMoserRadius
  linarith

theorem exists_gradient_moser_cutoff_family (n : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ (z : EuclideanSpace ℝ (Fin n)) (R : ℝ), 0 < R →
      ∃ η : ℕ → 𝓓((⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))), ℝ),
        ∀ j, tsupport (η j).toFun ⊆ ball z (gradientMoserRadius R j) ∧
          (∀ x ∈ closedBall z (gradientMoserRadius R (j + 1)), (η j) x = 1) ∧
          (∀ x, 0 ≤ (η j) x ∧ (η j) x ≤ 1) ∧
          (∀ x, ‖gradient (η j).toFun x‖ ≤ (D / R) * (2 : ℝ) ^ (j + 2)) := by
  obtain ⟨D, hD, hcutoff⟩ := PDE.Elliptic.Regularity.DeGiorgi.exists_ball_cutoffs_with_derivative_bound (n := n)
  refine ⟨D, hD, ?_⟩
  intro z R hR
  have hf (j : ℕ) := hcutoff z (gradientMoserRadius R (j + 1)) (gradientMoserRadius R j)
    (gradientMoserRadius_pos R hR _) (gradientMoserRadius_decreases R hR j)
  choose η hη using hf
  refine ⟨η, ?_⟩
  intro j
  refine ⟨(hη j).1, (hη j).2.1, (hη j).2.2.1, ?_⟩
  intro x
  have hn : ‖gradient (η j).toFun x‖ = ‖fderiv ℝ (η j).toFun x‖ :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.norm_map _
  rw [hn]
  refine ((hη j).2.2.2 x).trans_eq ?_
  rw [gradientMoserRadius_gap]
  field_simp [hR.ne']


end WeightedCalderon.CriticalRegularity
