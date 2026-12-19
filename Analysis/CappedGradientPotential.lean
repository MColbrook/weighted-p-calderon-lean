module

public import BoundedLpAELimit
public import BallGradientPotential
public import PDE.Spaces.Sobolev.GraphSpace.Local.Restriction

/-!
# Actual native scalar potential for the bounded capped-gradient limit

Restriction preserves the true weak gradient. The proved a.e. limit and
uniform cap give a genuine strong L2 limit; the actual mean-zero ball
gradient range is closed. This constructs a scalar H1 graph with exactly
the limiting vector gradient, without a potential or graph certificate.
Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter Metric SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev Topology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

theorem exists_native_ball_potential_of_bounded_ae_gradient_limit {n : ℕ} (hn : 0 < n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (z : EuclideanSpace ℝ (Fin n)) (r : ℝ) (hr : 0 < r) (hBΩ : ball z r ⊆ Ω)
    (U : ℕ → WkpSpaceOn n 1 2 Ω)
    (a : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ha : AEStronglyMeasurable a (domainMeasure n (ball z r)))
    (N : ℝ) (hN : 0 ≤ N)
    (hbound : ∀ j, ∀ᵐ x ∂domainMeasure n (ball z r), ‖wkpGradientCLM (U j) x‖ ≤ N)
    (halim : ∀ᵐ x ∂domainMeasure n (ball z r),
      Tendsto (fun j => wkpGradientCLM (U j) x) atTop (𝓝 (a x))) :
    ∃ W : WkpSpaceOn n 1 2 (ball z r),
      (wkpGradientCLM W : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[domainMeasure n (ball z r)] a ∧
      (∫ x, wkpBaseCoordinateCLM W x ∂domainMeasure n (ball z r)) = 0 := by
  letI : IsFiniteMeasure (domainMeasure n (ball z r)) := ⟨by
    simpa only [domainMeasure, Measure.restrict_apply_univ] using
      isBounded_ball.measure_lt_top (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))⟩
  let V (j : ℕ) : WkpSpaceOn n 1 2 (ball z r) := restrictCLM measurableSet_ball hBΩ (U j)
  have hgrad j : (wkpGradientCLM (V j) : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[
      domainMeasure n (ball z r)] fun x => wkpGradientCLM (U j) x :=
    wkpGradientCLM_restrictCLM_ae measurableSet_ball hBΩ (U j)
  have hb : ∀ j, ∀ᵐ x ∂domainMeasure n (ball z r), ‖wkpGradientCLM (V j) x‖ ≤ N := by
    intro j
    filter_upwards [hgrad j, hbound j] with x hx hbx
    simpa only [hx] using hbx
  have hl : ∀ᵐ x ∂domainMeasure n (ball z r),
      Tendsto (fun j => wkpGradientCLM (V j) x) atTop (𝓝 (a x)) := by
    filter_upwards [ae_all_iff.mpr hgrad, halim] with x hx hlx
    simpa only [hx] using! hlx
  obtain ⟨A, hA, hlim⟩ := exists_strong_L2_limit_of_bounded_ae_tendsto
    (domainMeasure n (ball z r)) (fun j => wkpGradientCLM (V j)) a ha N hN hb hl
  obtain ⟨W, hW, hmean⟩ := exists_ball_H1_potential_of_tendsto_gradients hn z r hr V A hlim
  refine ⟨W, ?_, hmean⟩
  rw [hW]
  exact hA


end WeightedCalderon.CriticalRegularity
