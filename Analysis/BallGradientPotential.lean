module

public import PDE.Spaces.Sobolev.Inequalities.Poincare.Mean.Ball
public import Mathlib.Topology.MetricSpace.Antilipschitz
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import Mathlib.Tactic

/-!
# Actual scalar H1 potential for a strong L2 limit of ball gradients

The mean-zero native gradient map has a closed range: the genuine ball
Poincare inequality supplies an inverse norm bound, and the complete
mean-zero graph subspace supplies closedness. Thus the limit of actual
gradients is itself the gradient of an actual native H1 scalar graph.
PDEAtlas Team's concrete mean-zero ball Poincare theorem (Apache-2.0,
pinned commit 5667695a5658fd715b2b0066e961f33fe056b258) and Mathlib
closed-range completeness are reused. Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter Metric SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal InnerProductSpace Sobolev Topology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

theorem exists_ball_H1_potential_of_tendsto_gradients {n : ℕ} (hn : 0 < n)
    (z : EuclideanSpace ℝ (Fin n)) (r : ℝ) (hr : 0 < r)
    (U : ℕ → WkpSpaceOn n 1 2 (ball z r))
    (A : Lp (EuclideanSpace ℝ (Fin n)) 2 (domainMeasure n (ball z r)))
    (hlim : Tendsto (fun j => wkpGradientCLM (U j)) atTop (𝓝 A)) :
    ∃ W : WkpSpaceOn n 1 2 (ball z r),
      wkpGradientCLM W = A ∧ (∫ x, wkpBaseCoordinateCLM W x ∂domainMeasure n (ball z r)) = 0 := by
  letI : Fact (0 < n) := ⟨hn⟩
  letI : IsFiniteMeasure (domainMeasure n (ball z r)) := ⟨by
    simpa only [domainMeasure, Measure.restrict_apply_univ] using
      isBounded_ball.measure_lt_top (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))⟩
  obtain ⟨C, hC, hP⟩ := exists_poincare_mean_ball (n := n) (p := (2 : ENNReal))
  let K := (wkpIntegralCLM (n := n) (p := (2 : ENNReal)) (Ω := ball z r)).ker
  letI : CompleteSpace K :=
    (wkpIntegralCLM (n := n) (p := (2 : ENNReal)) (Ω := ball z r)).isClosed_ker.completeSpace_coe
  let G : K →L[ℝ] Lp (EuclideanSpace ℝ (Fin n)) 2 (domainMeasure n (ball z r)) :=
    wkpGradientCLM.comp K.subtypeL
  have hD : 0 ≤ C * r + (n : ℝ) := add_nonneg (mul_nonneg hC.le hr.le) (Nat.cast_nonneg n)
  have hbound (Z : K) : ‖Z‖ ≤ (⟨C * r + (n : ℝ), hD⟩ : ℝ≥0) * ‖G Z‖ := by
    have hint : wkpIntegralCLM Z.val = 0 := Z.property
    have havg : (⨍ x, wkpBaseCoordinateCLM Z.val x ∂domainMeasure n (ball z r)) = 0 := by
      rw [average_eq, ← wkpIntegralCLM_apply, hint, smul_zero]
    have hb := hP z r hr Z.val
    rw [havg] at hb
    have hb' : ‖wkpBaseCoordinateCLM Z.val‖ ≤ C * r * ‖wkpGradientCLM Z.val‖ := by
      simpa only [sub_zero, ← Lp.norm_def] using! hb
    change ‖Z.val‖ ≤ (C * r + (n : ℝ)) * ‖wkpGradientCLM Z.val‖
    exact (norm_le_base_add_gradient Z.val).trans
      ((add_le_add hb' le_rfl).trans_eq (by ring))
  have hclosed : IsClosed (Set.range G) :=
    (G.antilipschitz_of_bound hbound).isClosed_range G.uniformContinuous
  have hmem (j : ℕ) : wkpGradientCLM (U j) ∈ Set.range G := by
    refine ⟨⟨subtractMean (U j), wkpIntegralCLM_subtractMean (U j)⟩, ?_⟩
    exact wkpGradientCLM_subtractMean (U j)
  obtain ⟨W, hW⟩ := hclosed.mem_of_tendsto hlim (Eventually.of_forall hmem)
  exact ⟨W.val, hW, by rw [← wkpIntegralCLM_apply]; exact W.property⟩


end WeightedCalderon.CriticalRegularity
