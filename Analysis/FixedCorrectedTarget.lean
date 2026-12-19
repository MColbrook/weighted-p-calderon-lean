module

public import WeakProblem
public import CoordinateDomains
public import WeakPiolaZeroDivergence

/-!
# A fixed compact target for every sufficiently small corrected coordinate map

The averaged linear image of an arbitrary physical compact set lies in one
fixed bounded open ball. The proved O(h) coordinate convergence gives a
single positive threshold for actual corrected-map coverage, including the
true homeomorphism preimage domain used in the nonlinear weak equation.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.Profile

open Set
open WeightedCalderon.WeakProblem
open scoped ContDiff

variable {n : ℕ}

set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 1500000 in
theorem exists_fixed_corrected_target (p : ℝ) (hp : 1 < p)
    (ell theta : Space (n + 2) × ℝ → ℝ) (C : SlowCoordinateControl 0 1 ell theta)
    (hellc : HasUniformCompactSlowSupport ell) (hthetac : HasUniformCompactSlowSupport theta)
    (K : Set (Space (n + 2))) (hK : IsCompact K) :
    ∃ (V : TopologicalSpace.Opens (Space (n + 2))) (ε : ℝ),
      IsCompact (closure (V : Set (Space (n + 2)))) ∧
      0 < ε ∧ ε < C.radius ∧ ε ≤ 1 ∧
      ∀ h : ℝ, ∀ hh : 0 < h, h ≤ ε → ∀ hs : |h| < C.radius,
        K ⊆ (homeomorphPreimageTestDomain
          (correctedFlattenHomeomorph n p hp ell theta C h hh.ne' hs) V : Set (Space (n + 2))) ∧
        MapsTo (correctedFlatten n p hp h ell theta) K (V : Set (Space (n + 2))) ∧
        IsCompact (correctedFlatten n p hp h ell theta '' K) := by
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
    (euclideanAverageCLM n p).continuous.continuousOn
  let R : ℝ := max 1 (B + 1)
  let V : TopologicalSpace.Opens (Space (n + 2)) := ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
  have hRV : IsCompact (closure (V : Set (Space (n + 2)))) := by
    apply (isCompact_closedBall (0 : Space (n + 2)) R).of_isClosed_subset isClosed_closure
    exact closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall
  have hmaps : MapsTo (euclideanAverageCLM n p) K (V : Set (Space (n + 2))) := by
    intro x hx
    change euclideanAverageCLM n p x ∈ Metric.ball 0 R
    rw [Metric.mem_ball, dist_zero_right]
    exact (hB x hx).trans_lt (by dsimp only [R]; linarith [le_max_right (1 : ℝ) (B + 1)])
  obtain ⟨ε0, he0, he0R, hfixed⟩ := correctedFlatten_fixed_domains n p hp ell theta C hellc hthetac
    K ∅ (V : Set (Space (n + 2))) Set.univ hK isCompact_empty V.isOpen isOpen_univ hmaps
    (fun x hx => False.elim (notMem_empty x hx))
  let ε := min (ε0 / 2) (min (C.radius / 2) 1)
  have he : 0 < ε := lt_min (half_pos he0) (lt_min (half_pos C.radius_pos) zero_lt_one)
  have heε0 : ε < ε0 := (min_le_left _ _).trans_lt (half_lt_self he0)
  have heR : ε < C.radius := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self C.radius_pos)
  have he1 : ε ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨V, ε, hRV, he, heR, he1, fun h hh hhε hs => ?_⟩
  have hm := hfixed h hh (hhε.trans_lt heε0)
  exact ⟨hm.1, hm.1, hm.2.1⟩


end WeightedCalderon.Profile
