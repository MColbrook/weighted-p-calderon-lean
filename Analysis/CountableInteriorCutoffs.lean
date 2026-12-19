module

public import GradientMoserCutoffs
public import Mathlib.Topology.Compactness.Lindelof

/-!
# Actual countable compact cutoff cover of every nonempty Euclidean open set

Second countability selects a countable subcover of genuine interior balls.
Every doubled closed ball stays in the source open set. Actual compact
smooth cutoffs are supported in the corresponding ball and equal one on
its half ball, which covers the entire open set. These are geometric
constructions, not an exhaustion or cutoff certificate supplied as input.
Author: Codex AI; reuse Mathlib Lindelof and the
PDEAtlas-backed actual radial cutoff construction.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter Metric
open scoped ENNReal InnerProductSpace ContDiff Topology Distributions

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

theorem exists_countable_interior_cutoff_cover (n : ℕ)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) (hΩne : Ω.Nonempty) :
    ∃ (z : ℕ → EuclideanSpace ℝ (Fin n)) (R : ℕ → ℝ)
      (η : ℕ → 𝓓((⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))), ℝ)),
      (∀ i, 0 < R i ∧ closedBall (z i) (2 * R i) ⊆ Ω) ∧
      (∀ i, tsupport (η i).toFun ⊆ ball (z i) (R i)) ∧
      (∀ i x, x ∈ ball (z i) (R i / 2) → η i x = 1) ∧
      (∀ i x, 0 ≤ η i x ∧ η i x ≤ 1) ∧
      Ω = ⋃ i, ball (z i) (R i / 2) := by
  classical
  letI : Nonempty Ω := hΩne.to_subtype
  have hex (x : Ω) : ∃ r : ℝ, 0 < r ∧ closedBall x.val (2 * r) ⊆ Ω := by
    obtain ⟨d, hd, hball⟩ := Metric.mem_nhds_iff.mp (hΩ.mem_nhds x.property)
    refine ⟨d / 4, by positivity, ?_⟩
    exact (closedBall_subset_ball (by linarith : 2 * (d / 4) < d)).trans hball
  choose r hr hclosed using hex
  have hcover : Ω ⊆ ⋃ x : Ω, ball x.val (r x / 2) := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (by linarith [hr ⟨x, hx⟩])⟩
  obtain ⟨c, hc⟩ := (HereditarilyLindelofSpace.isLindelof Ω).indexed_countable_subcover
    (fun x : Ω => ball x.val (r x / 2)) (fun _ => isOpen_ball) hcover
  let z := fun i => (c i).val
  let R := fun i => r (c i)
  obtain ⟨_, _, hcut⟩ := exists_gradient_moser_cutoff_family n
  have hηex i := hcut (z i) (R i) (hr (c i))
  choose η hη using hηex
  refine ⟨z, R, (fun i => η i 0), (fun i => ⟨hr (c i), hclosed (c i)⟩), ?_, ?_, ?_, ?_⟩
  · intro i
    have hh := (hη i 0).1
    have hzero : gradientMoserRadius (R i) 0 = R i := by unfold gradientMoserRadius; norm_num
    simpa only [hzero] using hh
  · intro i x hx
    apply (hη i 0).2.1
    exact mem_closedBall.mpr ((mem_ball.mp hx).le.trans (gradientMoserRadius_half_le (R i) (hr (c i)) 1))
  · intro i x
    exact (hη i 0).2.2.1 x
  · apply Subset.antisymm hc
    apply iUnion_subset
    intro i
    exact (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith [hr (c i)]))).trans
      (hclosed (c i))


end WeightedCalderon.CriticalRegularity
