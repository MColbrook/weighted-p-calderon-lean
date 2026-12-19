module

public import QuarterBallRadii

/-!
# Exact subwindow geometry for the finite gradient stopping argument

The recursive quarter radius has the literal product formula under an
index shift. A single deeper ball therefore lies in every earlier
geometric oscillation window selected before the finite stopping index.
All inclusions use genuine real radii and native balls.
Author: Codex AI.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Metric

set_option autoImplicit false

theorem quarterRadius_add (R : ℝ) (a b : ℕ) :
    quarterRadius R (a+b)=(1/4 : ℝ)^b*quarterRadius R a := by
  rw [quarterRadius_eq_pow,quarterRadius_eq_pow,pow_add]
  ring

theorem quarterBall_subset_geometric_window {n : ℕ}
    (z : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 ≤ R) (a b L : ℕ) (hL : a+b ≤ L) :
    ball z (quarterRadius R L) ⊆ ball z ((1/4 : ℝ)^b*quarterRadius R a) := by
  apply ball_subset_ball
  calc
    quarterRadius R L ≤ quarterRadius R (a+b) := (quarterRadius_antitone hR) hL
    _ = _ := quarterRadius_add R a b


end WeightedCalderon.CriticalRegularity
