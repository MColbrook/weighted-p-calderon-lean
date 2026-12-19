module

public import CappedGradientEnergy

/-!
# Exact column energy and Young absorption for weak-Hessian estimates

These are exact real inequalities proved by finite Cauchy-Schwarz and
polynomial arithmetic. They control an actual linear map by the sum of
squared norms of its coordinate columns and retain the displayed elliptic
absorption constant. No numerical approximation or native execution is used.
Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter
open scoped InnerProductSpace ContDiff

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

theorem norm_apply_sq_le_columns {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (H : EuclideanSpace ℝ (Fin n) →L[ℝ] E) (a : EuclideanSpace ℝ (Fin n)) :
    ‖H a‖ ^ 2 ≤ ‖a‖ ^ 2 * (∑ i : Fin n, ‖H (EuclideanSpace.single i 1)‖ ^ 2) := by
  classical
  have hvec : (∑ i : Fin n, a i • EuclideanSpace.single i 1) = a := by
    ext j
    simp [EuclideanSpace.single, Pi.single_apply]
  have hsum : (∑ i : Fin n, a i • H (EuclideanSpace.single i 1)) = H a := by
    simpa only [map_sum, map_smul] using congrArg H hvec
  have hnorm : ‖H a‖ ≤ ∑ i : Fin n, |a i| * ‖H (EuclideanSpace.single i 1)‖ := by
    rw [← hsum]
    simpa only [norm_smul, Real.norm_eq_abs] using
      norm_sum_le Finset.univ (fun i : Fin n => a i • H (EuclideanSpace.single i 1))
  have hsum0 : 0 ≤ ∑ i : Fin n, |a i| * ‖H (EuclideanSpace.single i 1)‖ :=
    Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (norm_nonneg _)
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i : Fin n => |a i|) (fun i : Fin n => ‖H (EuclideanSpace.single i 1)‖)
  have hq : (∑ i : Fin n, |a i| ^ 2) = ‖a‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_two, ← abs_mul, abs_of_nonneg (mul_self_nonneg _)]
    ring
  exact hsq.trans (by simpa only [hq] using hc)

theorem elliptic_young_quarter (θ : ℝ) (hθ : 0 < θ) (x y : ℝ) :
    x * y ≤ θ / 4 * x ^ 2 + y ^ 2 / θ := by
  have h : θ * (x * y) ≤ θ ^ 2 / 4 * x ^ 2 + y ^ 2 := by
    nlinarith [sq_nonneg (θ * x - 2 * y)]
  calc
    x * y = θ * (x * y) / θ := by field_simp [hθ.ne']
    _ ≤ (θ ^ 2 / 4 * x ^ 2 + y ^ 2) / θ := div_le_div_of_nonneg_right h hθ.le
    _ = _ := by field_simp [hθ.ne']

theorem norm_apply_elliptic_absorption {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (H : EuclideanSpace ℝ (Fin n) →L[ℝ] E) (a : EuclideanSpace ℝ (Fin n))
    (θ c : ℝ) (hθ : 0 < θ) (hc : 0 ≤ c) :
    c * ‖H a‖ ≤ θ / 4 * (∑ i : Fin n, ‖H (EuclideanSpace.single i 1)‖ ^ 2) +
      (c ^ 2 / θ) * ‖a‖ ^ 2 := by
  let S : ℝ := ∑ i : Fin n, ‖H (EuclideanSpace.single i 1)‖ ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hnorm : ‖H a‖ ≤ ‖a‖ * Real.sqrt S := by
    have hs := norm_apply_sq_le_columns H a
    have hroot := Real.sq_sqrt hS
    have hpos : 0 ≤ ‖a‖ * Real.sqrt S := mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
    nlinarith [sq_nonneg (‖H a‖ + ‖a‖ * Real.sqrt S)]
  calc
    c * ‖H a‖ ≤ Real.sqrt S * (c * ‖a‖) := by
      nlinarith [mul_le_mul_of_nonneg_left hnorm hc]
    _ ≤ θ / 4 * S + (c * ‖a‖) ^ 2 / θ := by
      simpa only [Real.sq_sqrt hS] using elliptic_young_quarter θ hθ (Real.sqrt S) (c * ‖a‖)
    _ = _ := by dsimp [S]; ring


end WeightedCalderon.CriticalRegularity
