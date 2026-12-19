module

public import PDE.Spaces.Sobolev.Calculus.Pullback.Dilation.HigherOrder

/-!
# Exact rescaling of the semiclassical Sobolev derivative sum

The norm used here sums all actual weak derivative rows, each with its
semiclassical factor. The comparison with the ordinary Sobolev norm after
dilation retains the precise factor h^(n/2). No derivative or inverse
estimate is supplied as a premise.
-/

@[expose] public section

namespace WeightedCalderon.Semiclassical

open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev

noncomputable section

variable {n k : ℕ}

def derivativeSum (U : W^{k,2}(ℝ^n)) : ℝ :=
  ∑ α : DerivIndex n k, ‖wkpCoordinateCLM α U‖

def scaledDerivativeSum (h : ℝ) (U : W^{k,2}(ℝ^n)) : ℝ :=
  ∑ α : DerivIndex n k, h ^ α.toList.length * ‖wkpCoordinateCLM α U‖

def dilationL2Factor (n : ℕ) (h : ℝ) : ℝ :=
  |(h ^ n)⁻¹| ^ (1 / (2 : ℝ≥0∞)).toReal

theorem norm_le_derivativeSum (U : W^{k,2}(ℝ^n)) : ‖U‖ ≤ derivativeSum U := by
  change ‖U.val‖ ≤ ∑ α : DerivIndex n k, ‖wkpCoordinateCLM α U‖
  rw [PiLp.norm_eq_of_L2]
  have hs : (∑ α : DerivIndex n k, ‖wkpCoordinateCLM α U‖ ^ 2) ≤
      (∑ α : DerivIndex n k, ‖wkpCoordinateCLM α U‖) ^ 2 :=
    Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => norm_nonneg _)
  exact (Real.sqrt_le_sqrt hs).trans_eq
    (Real.sqrt_sq (Finset.sum_nonneg (fun _ _ => norm_nonneg _)))

theorem derivativeSum_le_card_mul_norm (U : W^{k,2}(ℝ^n)) :
    derivativeSum U ≤ (Fintype.card (DerivIndex n k) : ℝ) * ‖U‖ := by
  calc
    derivativeSum U ≤ ∑ _α : DerivIndex n k, ‖U‖ :=
      Finset.sum_le_sum (fun α _ => wkpCoordinateCLM_norm_le α U)
    _ = _ := by simp

theorem dilationL2Factor_pos {h : ℝ} (hh : 0 < h) :
    0 < dilationL2Factor n h := by
  apply Real.rpow_pos_of_pos
  exact abs_pos.mpr (inv_ne_zero (pow_ne_zero _ hh.ne'))

theorem dilationL2Factor_eq {h : ℝ} (hh : 0 < h) :
    dilationL2Factor n h = h ^ (-(n : ℝ) / 2) := by
  have he : (1 / (2 : ℝ≥0∞)).toReal = (1 / 2 : ℝ) := by norm_num
  unfold dilationL2Factor
  rw [he, abs_of_pos (inv_pos.mpr (pow_pos hh n)),
    Real.inv_rpow (pow_nonneg hh.le n), ← Real.rpow_natCast,
    ← Real.rpow_mul hh.le, ← Real.rpow_neg hh.le]
  congr 1
  ring

theorem derivativeSum_dilation {h : ℝ} (hh : 0 < h) (U : W^{k,2}(ℝ^n)) :
    derivativeSum (dilationWkpCLM (by norm_num) h hh.ne' U) =
      dilationL2Factor n h * scaledDerivativeSum h U := by
  unfold derivativeSum scaledDerivativeSum dilationL2Factor
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro α _
  rw [norm_dilationWkpCLM_coordinate, abs_of_pos hh]
  ring

theorem normalized_derivativeSum_dilation {h : ℝ} (hh : 0 < h)
    (U : W^{k,2}(ℝ^n)) :
    h ^ ((n : ℝ) / 2) *
        derivativeSum (dilationWkpCLM (by norm_num) h hh.ne' U) =
      scaledDerivativeSum h U := by
  rw [derivativeSum_dilation hh U, dilationL2Factor_eq hh]
  have he : -(n : ℝ) / 2 = -((n : ℝ) / 2) := by ring
  rw [he, Real.rpow_neg hh.le, ← mul_assoc,
    mul_inv_cancel₀ (ne_of_gt (Real.rpow_pos_of_pos hh _)), one_mul]

theorem scaledDerivativeSum_norm_comparison {h : ℝ} (hh : 0 < h)
    (U : W^{k,2}(ℝ^n)) :
    h ^ ((n : ℝ) / 2) * ‖dilationWkpCLM (by norm_num) h hh.ne' U‖ ≤
        scaledDerivativeSum h U ∧
      scaledDerivativeSum h U ≤
        (Fintype.card (DerivIndex n k) : ℝ) * h ^ ((n : ℝ) / 2) *
          ‖dilationWkpCLM (by norm_num) h hh.ne' U‖ := by
  have hF := (Real.rpow_pos_of_pos hh ((n : ℝ) / 2)).le
  constructor
  · exact (mul_le_mul_of_nonneg_left
      (norm_le_derivativeSum (dilationWkpCLM (by norm_num) h hh.ne' U)) hF).trans_eq
        (normalized_derivativeSum_dilation hh U)
  · calc
      scaledDerivativeSum h U =
          h ^ ((n : ℝ) / 2) *
            derivativeSum (dilationWkpCLM (by norm_num) h hh.ne' U) :=
        (normalized_derivativeSum_dilation hh U).symm
      _ ≤ h ^ ((n : ℝ) / 2) *
          ((Fintype.card (DerivIndex n k) : ℝ) *
            ‖dilationWkpCLM (by norm_num) h hh.ne' U‖) :=
        mul_le_mul_of_nonneg_left
          (derivativeSum_le_card_mul_norm
            (dilationWkpCLM (by norm_num) h hh.ne' U)) hF
      _ = _ := by ring


end

end WeightedCalderon.Semiclassical
