module

public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Quantitative correction in an actual Banach space

This is the small-ball step used after constructing a bounded right
inverse and proving the nonlinear estimates. Those hypotheses are
displayed explicitly; this lemma does not supply the PDE estimates.
The fixed point reuses Mathlib.Topology.MetricSpace.Contracting
(R. Mitta, K. Buzzard, A. Tucker, J. Hoelzl, Y. Kudryashov;
Apache-2.0) at the pinned Mathlib version.
-/

@[expose] public section

namespace WeightedCalderon.Nonlinear

open Set Metric

noncomputable section

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem exists_unique_quadratic_correction
    (R : Y →L[ℝ] X) (N : X → Y) (f : Y) (ρ L : ℝ)
    (hρ : 0 ≤ ρ) (hN0 : N 0 = 0)
    (hdata : ‖R f‖ ≤ ρ / 2)
    (hsmall : ‖R‖ * L * ρ ≤ 1 / 2)
    (hN : ∀ u v : X, ‖u‖ ≤ ρ → ‖v‖ ≤ ρ →
      ‖N u - N v‖ ≤ L * ρ * ‖u - v‖) :
    ∃ u : X, ‖u‖ ≤ ρ ∧ u = -R (f + N u) ∧
      ∀ v : X, ‖v‖ ≤ ρ → v = -R (f + N v) → v = u := by
  let T : X → X := fun u => -R (f + N u)
  have hc (u v : X) (hu : ‖u‖ ≤ ρ) (hv : ‖v‖ ≤ ρ) :
      ‖T u - T v‖ ≤ (1 / 2 : ℝ) * ‖u - v‖ := by
    have he : T u - T v = -R (N u - N v) := by
      simp only [T, map_add, map_sub]
      module
    rw [he, norm_neg]
    calc
      ‖R (N u - N v)‖ ≤ ‖R‖ * ‖N u - N v‖ := R.le_opNorm _
      _ ≤ ‖R‖ * (L * ρ * ‖u - v‖) :=
        mul_le_mul_of_nonneg_left (hN u v hu hv) (norm_nonneg R)
      _ = (‖R‖ * L * ρ) * ‖u - v‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsmall (norm_nonneg _)
  have hT0 : ‖T 0‖ ≤ ρ / 2 := by
    simpa only [T, hN0, add_zero, norm_neg] using hdata
  have hmaps (u : X) (hu : ‖u‖ ≤ ρ) : ‖T u‖ ≤ ρ := by
    have h := hc u 0 hu (by simpa using hρ)
    simp only [sub_zero] at h
    have ht := norm_le_norm_sub_add (T u) (T 0)
    nlinarith
  let B := Metric.closedBall (0 : X) ρ
  haveI : CompleteSpace B := isClosed_closedBall.completeSpace_coe
  haveI : Nonempty B := ⟨⟨0, by simpa only [B, mem_closedBall, dist_self] using hρ⟩⟩
  let S : B → B := fun u => ⟨T u, by
    simpa only [B, mem_closedBall, dist_zero_right] using
      hmaps u (by simpa only [B, mem_closedBall, dist_zero_right] using u.property)⟩
  have hS : ContractingWith (1 / 2) S := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul ?_⟩
    intro u v
    change dist (T u.val) (T v.val) ≤ (1 / 2 : ℝ) * dist u.val v.val
    simp only [dist_eq_norm]
    exact hc u v
      (by simpa only [B, mem_closedBall, dist_zero_right] using u.property)
      (by simpa only [B, mem_closedBall, dist_zero_right] using v.property)
  let u := ContractingWith.fixedPoint S hS
  have hu : ‖u.val‖ ≤ ρ := by
    simpa only [B, mem_closedBall, dist_zero_right] using u.property
  have hTu : T u.val = u.val :=
    congrArg Subtype.val hS.fixedPoint_isFixedPt
  refine ⟨u.val, hu, hTu.symm, ?_⟩
  intro v hv hTv
  have hc' := hc v u.val hv hu
  change v = T v at hTv
  rw [← hTv, hTu] at hc'
  have hn : ‖v - u.val‖ = 0 := by nlinarith [norm_nonneg (v - u.val)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hn)


end

end WeightedCalderon.Nonlinear
