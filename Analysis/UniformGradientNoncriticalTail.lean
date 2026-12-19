module

public import CompactGradientSubsequence

/-!
# Actual noncritical compact windows and uniform approximating tails

Continuity at a genuine nonzero vector value constructs an actual closed
ball with a positive lower norm. True convergence in the actual bounded
continuous-function norm then gives one tail index controlling every
point in a given window, with the exact half lower bound. No lower bound
or uniform-convergence certificate is supplied by the source PDE here;
its preceding proved C1/compactness construction supplies these actual
structural inputs in the subsequent original-solution assembly.
Reuse: Mathlib metric continuity, compact-function norm and norm triangle.
New proof: Codex AI.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Metric Filter
open scoped ENNReal Topology BoundedContinuousFunction

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

theorem continuous_nonzero_has_closed_ball_norm_lower {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    (a : EuclideanSpace ℝ (Fin n) → F) (z : EuclideanSpace ℝ (Fin n))
    {O : Set (EuclideanSpace ℝ (Fin n))} (hO : IsOpen O) (hz : z ∈ O)
    (ha : ContinuousAt a z) (hne : a z ≠ 0) :
    ∃ r c : ℝ,0 < r ∧ 0 < c ∧ closedBall z r ⊆ O ∧
      ∀ x ∈ closedBall z r,c ≤ ‖a x‖ := by
  have hc : 0 < ‖a z‖/2 := half_pos (norm_pos_iff.mpr hne)
  obtain ⟨d,hd,hNear⟩ := Metric.continuousAt_iff.mp ha (‖a z‖/2) hc
  obtain ⟨s,hs,hSub⟩ := Metric.isOpen_iff.mp hO z hz
  let r := min d s/2
  have hr : 0 < r := by dsimp only [r]; positivity
  have hrd : r < d := by have := min_le_left d s; dsimp only [r]; linarith
  have hrs : r < s := by have := min_le_right d s; dsimp only [r]; linarith
  refine ⟨r,‖a z‖/2,hr,hc,?_,?_⟩
  · intro x hx
    apply hSub
    exact lt_of_le_of_lt (show dist x z ≤ r from hx) hrs
  · intro x hx
    have hClose : ‖a x-a z‖ < ‖a z‖/2 := by
      simpa only [dist_eq_norm] using hNear (lt_of_le_of_lt (show dist x z ≤ r from hx) hrd)
    have hTriangle : ‖a z‖ ≤ ‖a x-a z‖+‖a x‖ := by
      calc
        _ = ‖(a z-a x)+a x‖ := congrArg norm (by abel)
        _ ≤ ‖a z-a x‖+‖a x‖ := norm_add_le _ _
        _ = _ := by rw [norm_sub_rev]
    linarith

theorem uniform_limit_eventually_preserves_lower_norm
    {X F : Type*} [TopologicalSpace X] [NormedAddCommGroup F]
    (U : ℕ → X →ᵇ F) (G : X →ᵇ F)
    (hLimit : Tendsto U atTop (𝓝 G)) (S : Set X) (c : ℝ) (hc : 0 < c)
    (hLower : ∀ x ∈ S,c ≤ ‖G x‖) :
    ∃ J : ℕ,∀ j : ℕ,J ≤ j → ∀ x ∈ S,c/2 ≤ ‖U j x‖ := by
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (hLimit.eventually (Metric.ball_mem_nhds G (half_pos hc)))
  refine ⟨J,?_⟩
  intro j hj x hx
  have hNorm : ‖U j-G‖ < c/2 := by simpa only [Metric.mem_ball,dist_eq_norm] using hJ j hj
  have hEval : ‖U j x-G x‖ < c/2 := ((U j-G).norm_coe_le_norm x).trans_lt hNorm
  have hTriangle : ‖G x‖ ≤ ‖U j x-G x‖+‖U j x‖ := by
    calc
      _ = ‖(G x-U j x)+U j x‖ := congrArg norm (by abel)
      _ ≤ ‖G x-U j x‖+‖U j x‖ := norm_add_le _ _
      _ = _ := by rw [norm_sub_rev]
  linarith [hLower x hx]


end WeightedCalderon.CriticalRegularity
