module
public import NativeAffineGreenJetBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
/-! Proof-producing natural-power form of the Green derivative room estimate.
All dimensions n>=2 and every finite derivative order are explicit.
Mathlib real powers/field algebra (Apache-2.0); AI assembly Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem green_distance_power_reciprocal
    (n : ℕ) (hn : 2≤n) (d : ℝ) (hd : 0<d) :
    (d/2)^(2-(n : ℝ)) = (2 : ℝ)^(n-2)/d^(n-2) := by
  have he : (2 : ℝ)-(n : ℝ) = -((n-2 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hn]
    push_cast
    ring
  rw [he,Real.rpow_neg (by positivity),Real.rpow_natCast,div_pow]
  field_simp

theorem green_derivative_room_power_bound
    (n : ℕ) (hn : 2≤n) (j k : ℕ) (hk : k≤j)
    (d L C : ℝ) (hd : 0<d) (hL : 0≤L) (hC : 0≤C) :
    ((d/8)⁻¹)^k*(L*(C*(d/2)^(2-(n : ℝ)))) ≤
      ((8 : ℝ)^j*(L*C*(2 : ℝ)^(n-2)))/d^((n-2)+k) := by
  rw [green_distance_power_reciprocal n hn d hd]
  have he :
      ((d/8)⁻¹)^k*(L*(C*((2 : ℝ)^(n-2)/d^(n-2)))) =
        ((8 : ℝ)^k*(L*C*(2 : ℝ)^(n-2)))/d^((n-2)+k) := by
    rw [pow_add,inv_div,div_pow]
    field_simp [hd.ne']
    <;> ring
  rw [he]
  apply div_le_div_of_nonneg_right
  · exact mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ)≤8) hk) (by positivity)
  · positivity

end WeightedCalderon.DistributionRegularity
