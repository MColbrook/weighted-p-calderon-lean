module

public import QuarterBallRadii
public import Mathlib.Topology.MetricSpace.Equicontinuity

/-!
# Actual common-window gradient equicontinuity on a compact inner ball

A single genuine window scale is constructed uniformly for every centre
in the fixed compact ball. Its whole closed ball lies in K and its open
ball lies in the actual AE-representative region. The actual shared
quarter-scale index therefore gives metric equicontinuity of the entire
family on that compact ball. The capped source constructor proves the
window modulus later; no equicontinuity certificate is supplied there.
Author: Codex AI; reuse Mathlib metric equicontinuity.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Metric
open scoped ENNReal Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

theorem gradient_windows_equicontinuous_on_inner_closedBall {n : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin n))) (z : EuclideanSpace ℝ (Fin n))
    {R R0 : ℝ} (hR : 0 < R) (hR0 : 0 < R0) (hBallK : closedBall z R ⊆ K)
    (G : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (J : (δ : ℝ) → 0 < δ → ℕ)
    (hModulus : ∀ (k : ℕ) (w : EuclideanSpace ℝ (Fin n)) (r : ℝ),0 < r → r ≤ R0 →
      closedBall w r ⊆ K → ball w r ⊆ ball z (R/256) → ∀ (δ : ℝ) (hδ : 0 < δ),
      ∀ x ∈ ball w (quarterRadius r (J δ hδ)),∀ y ∈ ball w (quarterRadius r (J δ hδ)),
        ‖G k x-G k y‖ ≤ δ) :
    Equicontinuous (fun (k : ℕ) (x : closedBall z (R/512)) => G k x) := by
  let r := min R0 (R/1024)
  have hr : 0 < r := lt_min hR0 (by positivity)
  have hr0 : r ≤ R0 := min_le_left _ _
  have hrSmall : r ≤ R/1024 := min_le_right _ _
  have hWindowK (w : closedBall z (R/512)) : closedBall (w : EuclideanSpace ℝ (Fin n)) r ⊆ K := by
    intro x hx
    apply hBallK
    change dist x z ≤ R
    have hw : dist (w : EuclideanSpace ℝ (Fin n)) z ≤ R/512 := w.property
    have hxx : dist x (w : EuclideanSpace ℝ (Fin n)) ≤ r := hx
    exact (dist_triangle x (w : EuclideanSpace ℝ (Fin n)) z).trans (by linarith)
  have hWindowInside (w : closedBall z (R/512)) :
      ball (w : EuclideanSpace ℝ (Fin n)) r ⊆ ball z (R/256) := by
    intro x hx
    change dist x z < R/256
    have hw : dist (w : EuclideanSpace ℝ (Fin n)) z ≤ R/512 := w.property
    have hxx : dist x (w : EuclideanSpace ℝ (Fin n)) < r := hx
    exact lt_of_le_of_lt (dist_triangle x (w : EuclideanSpace ℝ (Fin n)) z) (by linarith)
  intro x
  rw [Metric.equicontinuousAt_iff]
  intro ε hε
  let δ := ε/2
  have hδ : 0 < δ := half_pos hε
  let s := quarterRadius r (J δ hδ)
  have hs : 0 < s := quarterRadius_pos hr _
  refine ⟨s,hs,?_⟩
  intro y hy k
  have hyx : dist (y : EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) < s := hy
  have hh := hModulus k x r hr hr0 (hWindowK x) (hWindowInside x) δ hδ
    x (Metric.mem_ball_self hs) y (Metric.mem_ball.mpr hyx)
  have hlt : ‖G k x-G k y‖ < ε := hh.trans_lt (half_lt_self hε)
  simpa only [dist_eq_norm] using hlt


end WeightedCalderon.CriticalRegularity
