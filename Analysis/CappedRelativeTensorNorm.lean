module

public import CriticalSobolevHessian
public import PDE.Analysis.Calculus.Gradient.HessianNorm

/-!
# The actual capped tensor has the relative operator bound

The existing quadratic-form bounds give the sharp relative norm bound
through PDEAtlas's proved positive-bilinear Cauchy-Schwarz theorem and the
Riesz isometry. The half-power chain-rule tensor is consequently controlled
by the original test weight with the explicit power factor. These estimates
are pointwise and require no gradient bound or classical PDE unknown.
Reuse: PDEAtlas Team, Apache-2.0, commit
5667695a5658fd715b2b0066e961f33fe056b258, opNorm_le_of_quadratic_le.
Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter
open scoped InnerProductSpace ContDiff

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

theorem capped_tensor_apply_relative_norm_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    (p γ ε L : ℝ) (hp : 1 < p) (hγ : 0 ≤ γ) (hε : 0 < ε) (hL : 0 < L) (a v : E) :
    ‖cappedRegularizedTensor p γ ε L a v‖ ≤
      (γ * cappedGradientBase ε L a ^ ((p - 2) / 2)) * max 1 (p - 1) * ‖v‖ := by
  let T := cappedRegularizedTensor p γ ε L a
  let B : E →L[ℝ] E →L[ℝ] ℝ := (innerSL ℝ).comp T
  let C := (γ * cappedGradientBase ε L a ^ ((p - 2) / 2)) * max 1 (p - 1)
  have hpow : 0 ≤ cappedGradientBase ε L a ^ ((p - 2) / 2) :=
    (Real.rpow_pos_of_pos (cappedGradientBase_pos ε L hε hL a) _).le
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg hγ hpow) (zero_le_one.trans (le_max_left _ _))
  have hsymm (ξ ζ : E) : B ξ ζ = B ζ ξ := by
    change ⟪T ξ, ζ⟫_ℝ = ⟪T ζ, ξ⟫_ℝ
    rw [cappedRegularizedTensor_symmetric]
    exact real_inner_comm _ _
  have hpos (ξ : E) : 0 ≤ B ξ ξ := by
    have hl := (cappedRegularizedTensor_relative_bounds p γ ε L hγ hε hL a ξ).1
    have hmin : 0 ≤ min 1 (p - 1) := le_min (by norm_num) (by linarith)
    have hcoef : 0 ≤ γ * cappedGradientBase ε L a ^ ((p - 2) / 2) := mul_nonneg hγ hpow
    change 0 ≤ ⟪T ξ, ξ⟫_ℝ
    rw [real_inner_comm]
    exact (mul_nonneg (mul_nonneg hcoef hmin) (sq_nonneg _)).trans hl
  have hupper (ξ : E) : B ξ ξ ≤ C * ‖ξ‖ ^ 2 := by
    change ⟪T ξ, ξ⟫_ℝ ≤ C * ‖ξ‖ ^ 2
    rw [real_inner_comm]
    exact (cappedRegularizedTensor_relative_bounds p γ ε L hγ hε hL a ξ).2
  have hnorm := PDE.Analysis.opNorm_le_of_quadratic_le B hsymm hpos hupper
  have hBv : ‖B v‖ = ‖T v‖ := by
    change ‖(InnerProductSpace.toDual ℝ E) (T v)‖ = ‖T v‖
    exact (InnerProductSpace.toDual ℝ E).norm_map _
  have hle : ‖B v‖ ≤ C * ‖v‖ :=
    (B.le_opNorm v).trans (mul_le_mul_of_nonneg_right
      (by simpa only [Real.coe_toNNReal _ hC] using hnorm) (norm_nonneg _))
  rw [hBv] at hle
  exact hle

theorem capped_half_power_tensor_norm_sq_le {n : ℕ}
    (r τ : ℝ) (hr : 0 ≤ r) (hτ : 0 < τ) (a v : EuclideanSpace ℝ (Fin n)) :
    ‖cappedRegularizedTensor (r / 2 + 2) 1 1 τ a v‖ ^ 2 ≤
      (1 + r / 2) ^ 2 * (cappedGradientBase 1 τ a ^ (r / 2)) * ‖v‖ ^ 2 := by
  have hp : 1 < r / 2 + 2 := by linarith
  have he : (r / 2 + 2 - 2) / 2 = r / 4 := by ring
  have hm : max 1 (r / 2 + 2 - 1) = 1 + r / 2 := by
    rw [max_eq_right (by linarith)]
    ring
  have hnorm := capped_tensor_apply_relative_norm_le (r / 2 + 2) 1 1 τ hp (by norm_num) (by norm_num) hτ a v
  simp only [one_mul, he, hm] at hnorm
  have hsquare := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hbase := cappedGradientBase_pos 1 τ (by norm_num) hτ a
  have hpow : (cappedGradientBase 1 τ a ^ (r / 4)) ^ 2 = cappedGradientBase 1 τ a ^ (r / 2) := by
    rw [← Real.rpow_two, ← Real.rpow_mul hbase.le]
    congr 1
    ring
  simpa only [mul_pow, hpow, mul_comm, mul_left_comm, mul_assoc] using hsquare


end WeightedCalderon.CriticalRegularity
