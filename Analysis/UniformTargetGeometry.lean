module

public import OriginalWeightGeometry

/-!
# Choose the fixed target before constructing any finite phase family

The target ball depends only on the physical compact set and p. The later
finite ansatz changes only the small-h threshold. This quantifier ordering
allows the residual cutoff and all finite correctors to be constructed on
that same fixed target without a circular choice of domains.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.Nonlinear

open MeasureTheory Set
open WeightedCalderon.WeakProblem WeightedCalderon.Profile WeightedCalderon.CompactTest
open scoped ContDiff Distributions InnerProductSpace

variable {n : ℕ}

set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 1500000 in
theorem exists_target_before_corrected_phases (p : ℝ) (hp : 1 < p)
    (K : Set (Space (n + 2))) (hK : IsCompact K) :
    ∃ V : TopologicalSpace.Opens (Space (n + 2)),
      IsCompact (closure (V : Set (Space (n + 2)))) ∧
      ∀ (ell theta : Space (n + 2) × ℝ → ℝ) (C : SlowCoordinateControl 0 1 ell theta),
        HasUniformCompactSlowSupport ell → HasUniformCompactSlowSupport theta →
        ∃ ε : ℝ, 0 < ε ∧ ε < C.radius ∧ ε ≤ 1 ∧
          ∀ h : ℝ, ∀ hh : 0 < h, h ≤ ε → ∀ hs : |h| < C.radius,
            K ⊆ (homeomorphPreimageTestDomain
              (correctedFlattenHomeomorph n p hp ell theta C h hh.ne' hs) V : Set (Space (n + 2))) := by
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
  refine ⟨V, hRV, fun ell theta C hellc hthetac => ?_⟩
  obtain ⟨ε0, he0, he0R, hfixed⟩ := correctedFlatten_fixed_domains n p hp ell theta C hellc hthetac
    K ∅ (V : Set (Space (n + 2))) Set.univ hK isCompact_empty V.isOpen isOpen_univ hmaps
    (fun x hx => False.elim (notMem_empty x hx))
  let ε := min (ε0 / 2) (min (C.radius / 2) 1)
  have he : 0 < ε := lt_min (half_pos he0) (lt_min (half_pos C.radius_pos) zero_lt_one)
  have heε0 : ε < ε0 := (min_le_left _ _).trans_lt (half_lt_self he0)
  have heR : ε < C.radius := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self C.radius_pos)
  exact ⟨ε, he, heR, (min_le_right _ _).trans (min_le_right _ _),
    fun h hh hhε hs => (hfixed h hh (hhε.trans_lt heε0)).1⟩

set_option maxHeartbeats 1500000 in
theorem exists_original_weight_target_before_phases (p : ℝ) (hp : 1 < p)
    (O : Set (Space (n + 2))) (hO : IsOpen O)
    (K : Set (Space (n + 2))) (hK : IsCompact K) (hKO : K ⊆ O)
    (γ : Space (n + 2) → ℝ) (hγ : ContDiffOn ℝ ∞ γ O) (hγpos : ∀ x ∈ O, 0 < γ x) :
    ∃ (c : Space (n + 2) → ℝ) (U V : TopologicalSpace.Opens (Space (n + 2))),
      ContDiff ℝ ∞ c ∧ HasCompactSupport c ∧ tsupport c ⊆ O ∧
      K ⊆ (U : Set (Space (n + 2))) ∧ IsCompact (closure (U : Set (Space (n + 2)))) ∧
      closure (U : Set (Space (n + 2))) ⊆ O ∧
      (∀ x ∈ closure (U : Set (Space (n + 2))), Real.exp (c x) = γ x) ∧
      IsCompact (closure (V : Set (Space (n + 2)))) ∧
      ∀ (ell theta : Space (n + 2) × ℝ → ℝ) (C : SlowCoordinateControl 0 1 ell theta),
        HasUniformCompactSlowSupport ell → HasUniformCompactSlowSupport theta →
        ∃ ε : ℝ, 0 < ε ∧ ε < C.radius ∧ ε ≤ 1 ∧
          ∀ h : ℝ, ∀ hh : 0 < h, h ≤ ε → ∀ hs : |h| < C.radius,
            closure (U : Set (Space (n + 2))) ⊆
              (homeomorphPreimageTestDomain
                (correctedFlattenHomeomorph n p hp ell theta C h hh.ne' hs) V : Set (Space (n + 2))) := by
  obtain ⟨c, U, hc, hcc, hcs, hKU, hUc, hUO, hmatch, hexp, hpos⟩ :=
    exists_compact_log_fixed_domain O hO K hK hKO γ hγ hγpos
  obtain ⟨V, hVc, hcover⟩ := exists_target_before_corrected_phases p hp (closure (U : Set (Space (n + 2)))) hUc
  exact ⟨c, U, V, hc, hcc, hcs, hKU, hUc, hUO, hmatch, hVc, hcover⟩


end WeightedCalderon.Nonlinear
