module

public import CriticalHilbertSchmidt

/-!
# Exact pointwise absorption for logarithmic gradient-energy terms

The drift and Hessian terms and the cutoff cross term are bounded using
finite column energy, Cauchy-Schwarz, and the displayed elliptic Young
constant. These algebraic estimates apply to the actual maps constructed
in the weak H2 chain; no PDE or regularity estimate is assumed here.
Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter
open scoped InnerProductSpace ContDiff

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

theorem norm_apply_scaled_elliptic_absorption {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (H : EuclideanSpace ℝ (Fin n) →L[ℝ] E) (a : EuclideanSpace ℝ (Fin n))
    (θ c t : ℝ) (hθ : 0 < θ) (hc : 0 ≤ c) :
    |t| * c * ‖H a‖ ≤ θ / 4 * t ^ 2 *
      (∑ i : Fin n, ‖H (EuclideanSpace.single i 1)‖ ^ 2) + (c ^ 2 / θ) * ‖a‖ ^ 2 := by
  let S : ℝ := ∑ i : Fin n, ‖H (EuclideanSpace.single i 1)‖ ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hnorm : ‖H a‖ ≤ ‖a‖ * Real.sqrt S := by
    have hs := norm_apply_sq_le_columns H a
    have hroot := Real.sq_sqrt hS
    have hpos : 0 ≤ ‖a‖ * Real.sqrt S := mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
    nlinarith [sq_nonneg (‖H a‖ + ‖a‖ * Real.sqrt S)]
  have htsq : |t| ^ 2 = t ^ 2 := by
    rw [pow_two, ← abs_mul, abs_of_nonneg (mul_self_nonneg _), pow_two]
  calc
    |t| * c * ‖H a‖ ≤ (|t| * Real.sqrt S) * (c * ‖a‖) := by
      nlinarith [mul_le_mul_of_nonneg_left hnorm (mul_nonneg (abs_nonneg t) hc)]
    _ ≤ θ / 4 * t ^ 2 * S + (c * ‖a‖) ^ 2 / θ := by
      simpa only [mul_pow, htsq, Real.sq_sqrt hS, mul_assoc] using
        elliptic_young_quarter θ hθ (|t| * Real.sqrt S) (c * ‖a‖)
    _ = _ := by dsimp [S]; ring

theorem log_forcing_contraction_absorption {n : ℕ}
    (T H C : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (a A g : EuclideanSpace ℝ (Fin n))
    (θ Λ D1 D2 : ℝ) (hθ : 0 < θ) (hΛ : 0 ≤ Λ) (hD1 : 0 ≤ D1) (hD2 : 0 ≤ D2)
    (hT : ‖T‖ ≤ Λ) (hA : ‖A‖ ≤ Λ * ‖a‖) (hg : ‖g‖ ≤ D1) (hC : ‖C‖ ≤ D2) :
    |⟪T (H a), g⟫_ℝ + ⟪A, C a⟫_ℝ| ≤
      θ / 4 * (∑ i : Fin n, ‖H (EuclideanSpace.single i 1)‖ ^ 2) +
        ((Λ * D1) ^ 2 / θ + Λ * D2) * ‖a‖ ^ 2 := by
  have hfirst : |⟪T (H a), g⟫_ℝ| ≤ (Λ * D1) * ‖H a‖ := by
    calc
      _ ≤ ‖T (H a)‖ * ‖g‖ := abs_real_inner_le_norm _ _
      _ ≤ (Λ * ‖H a‖) * D1 := by
        gcongr
        exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_right hT (norm_nonneg _))
      _ = _ := by ring
  have hsecond : |⟪A, C a⟫_ℝ| ≤ Λ * D2 * ‖a‖ ^ 2 := by
    calc
      _ ≤ ‖A‖ * ‖C a‖ := abs_real_inner_le_norm _ _
      _ ≤ (Λ * ‖a‖) * (D2 * ‖a‖) := by
        gcongr
        exact (C.le_opNorm _).trans (mul_le_mul_of_nonneg_right hC (norm_nonneg _))
      _ = _ := by ring
  have hy := norm_apply_elliptic_absorption H a θ (Λ * D1) hθ (mul_nonneg hΛ hD1)
  exact (abs_add_le _ _).trans ((add_le_add (hfirst.trans hy) hsecond).trans_eq (by ring))

theorem cutoff_cross_contraction_absorption {n : ℕ}
    (T H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (a z : EuclideanSpace ℝ (Fin n))
    (θ Λ t : ℝ) (hθ : 0 < θ) (hΛ : 0 ≤ Λ) (hT : ‖T‖ ≤ Λ) :
    |2 * t * ⟪T (H a), z⟫_ℝ| ≤
      θ / 4 * t ^ 2 * (∑ i : Fin n, ‖H (EuclideanSpace.single i 1)‖ ^ 2) +
        ((2 * Λ * ‖z‖) ^ 2 / θ) * ‖a‖ ^ 2 := by
  have hfirst : |⟪T (H a), z⟫_ℝ| ≤ Λ * ‖H a‖ * ‖z‖ := by
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right
        ((T.le_opNorm _).trans (mul_le_mul_of_nonneg_right hT (norm_nonneg _))) (norm_nonneg _))
  calc
    _ = 2 * |t| * |⟪T (H a), z⟫_ℝ| := by rw [abs_mul, abs_mul]; norm_num
    _ ≤ |t| * (2 * Λ * ‖z‖) * ‖H a‖ := by
      nlinarith [mul_le_mul_of_nonneg_left hfirst (by positivity : 0 ≤ 2 * |t|)]
    _ ≤ _ := norm_apply_scaled_elliptic_absorption H a θ (2 * Λ * ‖z‖) t hθ (by positivity)


end WeightedCalderon.CriticalRegularity
