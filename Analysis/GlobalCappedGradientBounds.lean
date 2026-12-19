module

public import CountableInteriorCutoffs
public import CappedUniformGradientBound

/-!
# Actual a.e. finite local sequence bounds on the whole source domain

One actual countable interior ball cover is constructed. The proved weak-PDE
Moser theorem gives a finite constant on every half ball before all epsilon/L
and unknowns. Countably many full-measure sets combine to give one genuine
a.e. statement: at each interior point the entire sequence is bounded by
some finite real number. No single global or boundary gradient bound is
inferred. Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter Metric SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev ContDiff Topology Distributions

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

theorem ae_exists_sequence_gradient_bound_from_capped_PDE {n : ℕ} (hn : 0 < n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩne : Ω.Nonempty)
    (p : ℝ) (hp : 1 < p) (b : EuclideanSpace ℝ (Fin n) → ℝ)
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hbc : HasCompactSupport b)
    (ε L : ℕ → ℝ) (hε : ∀ j, 0 < ε j) (hε1 : ∀ j, ε j ≤ 1) (hL : ∀ j, 1 ≤ L j)
    (U : ℕ → WkpSpaceOn n 1 2 Ω)
    (hweak : ∀ j, ∀ T : Wkp0SpaceOn n 1 2 Ω,
      Integrable (nativeCappedFluxPair p (fun x => Real.exp (b x)) (ε j) (L j) (U j) T) (domainMeasure n Ω) ∧
      (∫ x, nativeCappedFluxPair p (fun x => Real.exp (b x)) (ε j) (L j) (U j) T x ∂domainMeasure n Ω) = 0)
    (E0 : ℝ) (hE0 : 0 ≤ E0)
    (henergy : ∀ j, (∫ x, nativeCappedRelativeSize p (ε j) (L j) (U j) x ∂domainMeasure n Ω) ≤ E0) :
    ∀ᵐ x ∂domainMeasure n Ω, ∃ N : ℝ, ∀ j, ‖wkpGradientCLM (U j) x‖ ≤ N := by
  obtain ⟨z, R, _, hR, _, _, _, hcover⟩ := exists_countable_interior_cutoff_cover n hΩ hΩne
  let V := fun i => ball (z i) (2 * R i)
  have hVc i : IsCompact (closure (V i)) := isBounded_ball.isCompact_closure
  have hVΩ i : closure (V i) ⊆ Ω := by
    dsimp [V]
    rw [closure_ball (z i) (by linarith [(hR i).1] : 2 * R i ≠ 0)]
    exact (hR i).2
  have hinner i : closedBall (z i) (R i) ⊆ V i :=
    closedBall_subset_ball (by linarith [(hR i).1])
  have hMoser i := exists_uniform_capped_weak_gradient_bound_of_energy hn hΩ hΩb isOpen_ball
    (hVc i) (hVΩ i) p hp b hb hbc (z i) (R i) (hR i).1 (hinner i)
  choose C hC hfamily using hMoser
  let N := fun i => (2 : ℝ) ^ (1 / 2 : ℝ) *
    (C i * ((domainMeasure n (V i)).real univ + 1 + E0)) ^ ((2 * cappedIterationBaseExponent p)⁻¹)
  have hlocal (i : ℕ) : ∀ᵐ x ∂volume.restrict (ball (z i) (R i / 2)),
      ∀ j, ‖wkpGradientCLM (U j) x‖ ≤ N i := by
    apply ae_all_iff.mpr
    intro j
    exact hfamily i E0 hE0 (ε j) (hε j) (hε1 j) (L j) (hL j) (U j) (hweak j) (henergy j)
  have hconditional i : ∀ᵐ x ∂domainMeasure n Ω,
      x ∈ ball (z i) (R i / 2) → ∀ j, ‖wkpGradientCLM (U j) x‖ ≤ N i := by
    apply (ae_restrict_iff' measurableSet_ball).1
    have hsub : ball (z i) (R i / 2) ⊆ Ω :=
      (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith [(hR i).1]))).trans (hR i).2
    have hμ : (domainMeasure n Ω).restrict (ball (z i) (R i / 2)) =
        volume.restrict (ball (z i) (R i / 2)) := by
      rw [domainMeasure, Measure.restrict_restrict measurableSet_ball, inter_eq_left.mpr hsub]
    rw [hμ]
    exact hlocal i
  filter_upwards [ae_all_iff.mpr hconditional, ae_restrict_mem hΩ.measurableSet] with x hx hxΩ
  rw [hcover] at hxΩ
  obtain ⟨i, hi⟩ := mem_iUnion.mp hxΩ
  exact ⟨N i, hx i hi⟩


end WeightedCalderon.CriticalRegularity
