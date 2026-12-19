module

public import GlobalCappedGradientBounds

/-!
# Actual uniform gradient budget on every compact test support

A finite subcover of the genuine interior ball cover combines the true
weak-PDE Moser constants. One finite positive constant is chosen from the
source weight, energy and compact set before every regularization sequence
and weak unknown. This is interior compact-set control, not a boundary or
whole-domain gradient bound. Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter Metric SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev ContDiff Topology Distributions

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

theorem exists_uniform_capped_gradient_budget_on_compact {n : ℕ} (hn : 0 < n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩne : Ω.Nonempty)
    (p : ℝ) (hp : 1 < p) (b : EuclideanSpace ℝ (Fin n) → ℝ)
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hbc : HasCompactSupport b)
    (E0 : ℝ) (hE0 : 0 ≤ E0)
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ N : ℝ, 0 < N ∧ ∀ (ε L : ℕ → ℝ),
      (∀ j, 0 < ε j) → (∀ j, ε j ≤ 1) → (∀ j, 1 ≤ L j) →
      ∀ U : ℕ → WkpSpaceOn n 1 2 Ω,
      (∀ j, ∀ T : Wkp0SpaceOn n 1 2 Ω,
        Integrable (nativeCappedFluxPair p (fun x => Real.exp (b x)) (ε j) (L j) (U j) T) (domainMeasure n Ω) ∧
        (∫ x, nativeCappedFluxPair p (fun x => Real.exp (b x)) (ε j) (L j) (U j) T x ∂domainMeasure n Ω) = 0) →
      (∀ j, (∫ x, nativeCappedRelativeSize p (ε j) (L j) (U j) x ∂domainMeasure n Ω) ≤ E0) →
      ∀ j, ∀ᵐ x ∂domainMeasure n Ω, x ∈ K → ‖wkpGradientCLM (U j) x‖ ≤ N := by
  classical
  obtain ⟨z, R, _, hR, _, _, _, hcover⟩ := exists_countable_interior_cutoff_cover n hΩ hΩne
  let V := fun i => ball (z i) (2 * R i)
  have hVc i : IsCompact (closure (V i)) := isBounded_ball.isCompact_closure
  have hVΩ i : closure (V i) ⊆ Ω := by
    dsimp [V]
    rw [closure_ball (z i) (by linarith [(hR i).1] : 2 * R i ≠ 0)]
    exact (hR i).2
  have hinner i : closedBall (z i) (R i) ⊆ V i := closedBall_subset_ball (by linarith [(hR i).1])
  have hMoser i := exists_uniform_capped_weak_gradient_bound_of_energy hn hΩ hΩb isOpen_ball
    (hVc i) (hVΩ i) p hp b hb hbc (z i) (R i) (hR i).1 (hinner i)
  choose C hC hfamily using hMoser
  let N := fun i => (2 : ℝ) ^ (1 / 2 : ℝ) *
    (C i * ((domainMeasure n (V i)).real univ + 1 + E0)) ^ ((2 * cappedIterationBaseExponent p)⁻¹)
  have hKcover : K ⊆ ⋃ i, ball (z i) (R i / 2) := by simpa only [← hcover] using hKΩ
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun i => ball (z i) (R i / 2)) (fun _ => isOpen_ball) hKcover
  let M := 1 + ∑ i ∈ s, |N i|
  have hM : 0 < M := by dsimp [M]; positivity
  refine ⟨M, hM, ?_⟩
  intro ε L hε hε1 hL U hweak henergy j
  have hconditional i : ∀ᵐ x ∂domainMeasure n Ω,
      x ∈ ball (z i) (R i / 2) → ‖wkpGradientCLM (U j) x‖ ≤ N i := by
    apply (ae_restrict_iff' measurableSet_ball).1
    have hsub : ball (z i) (R i / 2) ⊆ Ω :=
      (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith [(hR i).1]))).trans (hR i).2
    have hμ : (domainMeasure n Ω).restrict (ball (z i) (R i / 2)) =
        volume.restrict (ball (z i) (R i / 2)) := by
      rw [domainMeasure, Measure.restrict_restrict measurableSet_ball, inter_eq_left.mpr hsub]
    rw [hμ]
    exact hfamily i E0 hE0 (ε j) (hε j) (hε1 j) (L j) (hL j) (U j) (hweak j) (henergy j)
  filter_upwards [ae_all_iff.mpr hconditional] with x hx hxK
  have hxcover := hs hxK
  simp only [mem_iUnion, exists_prop] at hxcover
  obtain ⟨i, hi, hxi⟩ := hxcover
  have hNi : N i ≤ ∑ k ∈ s, |N k| := (le_abs_self (N i)).trans
    (Finset.single_le_sum (fun k _ => abs_nonneg (N k)) hi)
  exact (hx i hxi).trans (hNi.trans (by dsimp [M]; linarith))


end WeightedCalderon.CriticalRegularity
