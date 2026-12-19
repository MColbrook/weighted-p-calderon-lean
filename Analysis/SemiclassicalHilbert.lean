module

public import SemiclassicalSobolev

/-!
# Literal square-sum semiclassical Sobolev norm

This is the weighted Hilbert norm in source equation (nc-1.1).
The whole-space dilation identity is exact, with h^(n/2). The derivative
sum used in the operator estimates is also compared to this literal norm.
-/

@[expose] public section

namespace WeightedCalderon.Semiclassical

open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev

noncomputable section

variable {n k : ℕ}

def scaledHilbertNorm (h : ℝ) (U : W^{k,2}(ℝ^n)) : ℝ :=
  Real.sqrt (∑ α : DerivIndex n k,
    (h ^ α.toList.length * ‖wkpCoordinateCLM α U‖) ^ 2)

theorem scaledHilbertNorm_eq_source (h : ℝ) (U : W^{k,2}(ℝ^n)) :
    scaledHilbertNorm h U =
      Real.sqrt (∑ α : DerivIndex n k,
        h ^ (2 * α.toList.length) * ‖wkpCoordinateCLM α U‖ ^ 2) := by
  unfold scaledHilbertNorm
  congr 1
  apply Finset.sum_congr rfl
  intro α _
  simp only [mul_pow, ← pow_mul, Nat.mul_comm]

theorem norm_dilation_eq_scaledHilbertNorm {h : ℝ} (hh : 0 < h)
    (U : W^{k,2}(ℝ^n)) :
    ‖dilationWkpCLM (by norm_num) h hh.ne' U‖ =
      dilationL2Factor n h * scaledHilbertNorm h U := by
  have hD : 0 ≤ dilationL2Factor n h := (dilationL2Factor_pos hh).le
  have hs : (∑ α : DerivIndex n k,
      ‖wkpCoordinateCLM α (dilationWkpCLM (by norm_num) h hh.ne' U)‖ ^ 2) =
      (dilationL2Factor n h) ^ 2 *
        ∑ α : DerivIndex n k, (h ^ α.toList.length * ‖wkpCoordinateCLM α U‖) ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro α _
    rw [norm_dilationWkpCLM_coordinate, abs_of_pos hh]
    unfold dilationL2Factor
    ring
  change ‖(dilationWkpCLM (by norm_num) h hh.ne' U).val‖ = _
  rw [PiLp.norm_eq_of_L2]
  change Real.sqrt (∑ α : DerivIndex n k,
    ‖wkpCoordinateCLM α (dilationWkpCLM (by norm_num) h hh.ne' U)‖ ^ 2) = _
  rw [hs, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hD]
  rfl

theorem normalized_norm_dilation {h : ℝ} (hh : 0 < h)
    (U : W^{k,2}(ℝ^n)) :
    h ^ ((n : ℝ) / 2) *
        ‖dilationWkpCLM (by norm_num) h hh.ne' U‖ = scaledHilbertNorm h U := by
  rw [norm_dilation_eq_scaledHilbertNorm hh U, dilationL2Factor_eq hh]
  have he : -(n : ℝ) / 2 = -((n : ℝ) / 2) := by ring
  rw [he, Real.rpow_neg hh.le, ← mul_assoc,
    mul_inv_cancel₀ (ne_of_gt (Real.rpow_pos_of_pos hh _)), one_mul]

theorem scaledHilbertNorm_compare_sum {h : ℝ} (hh : 0 < h)
    (U : W^{k,2}(ℝ^n)) :
    scaledHilbertNorm h U ≤ scaledDerivativeSum h U ∧
      scaledDerivativeSum h U ≤
        (Fintype.card (DerivIndex n k) : ℝ) * scaledHilbertNorm h U := by
  have hF := (Real.rpow_pos_of_pos hh ((n : ℝ) / 2)).le
  constructor
  · rw [← normalized_norm_dilation hh U, ← normalized_derivativeSum_dilation hh U]
    exact mul_le_mul_of_nonneg_left (norm_le_derivativeSum _) hF
  · rw [← normalized_norm_dilation hh U, ← normalized_derivativeSum_dilation hh U]
    exact (mul_le_mul_of_nonneg_left (derivativeSum_le_card_mul_norm _) hF).trans_eq
      (by ring)

theorem norm_dilation_le_of_scaled_bound {h : ℝ} (hh : 0 < h)
    (U : W^{k,2}(ℝ^n)) (A q : ℝ)
    (hbound : scaledDerivativeSum h U ≤ A * h ^ q) :
    ‖dilationWkpCLM (by norm_num) h hh.ne' U‖ ≤ A * h ^ (q - (n : ℝ) / 2) := by
  have hF := Real.rpow_pos_of_pos hh ((n : ℝ) / 2)
  suffices hb : h ^ ((n : ℝ) / 2) *
      ‖dilationWkpCLM (by norm_num) h hh.ne' U‖ ≤
      h ^ ((n : ℝ) / 2) * (A * h ^ (q - (n : ℝ) / 2)) by
    have hc := mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hF.le)
    simpa only [← mul_assoc, inv_mul_cancel₀ hF.ne', one_mul] using hc
  calc
    h ^ ((n : ℝ) / 2) * ‖dilationWkpCLM (by norm_num) h hh.ne' U‖ ≤
        scaledDerivativeSum h U :=
      (scaledDerivativeSum_norm_comparison hh U).1
    _ ≤ A * h ^ q := hbound
    _ = h ^ ((n : ℝ) / 2) * (A * h ^ (q - (n : ℝ) / 2)) := by
      have he : h ^ ((n : ℝ) / 2) * h ^ (q - (n : ℝ) / 2) = h ^ q := by
        rw [← Real.rpow_add hh]
        congr 1
        ring
      rw [← he]
      ring


end

end WeightedCalderon.Semiclassical
