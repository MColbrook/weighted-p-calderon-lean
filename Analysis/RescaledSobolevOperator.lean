module

public import SemiclassicalHilbert
public import WholeSobolevScaling

/-!
# Rescale actual Sobolev linear maps without losing powers of h

Conjugation uses the genuine whole-space dilation maps. The exact h^{-n/2}
factors cancel between input and output. A uniform estimate in the literal
semiclassical Hilbert norm therefore gives the same operator bound after
rescaling. The derivative-sum variant pays only the finite input-row count.
The semiclassical inverse estimate itself remains an explicit hypothesis.
-/

@[expose] public section

namespace WeightedCalderon.Semiclassical

open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.Profile
open scoped ENNReal Sobolev

noncomputable section

variable {n k m : ℕ}

def rescaledSobolevOperator {h : ℝ} (hh : 0 < h)
    (T : W^{k,2}(ℝ^n) →L[ℝ] W^{m,2}(ℝ^n)) :
    W^{k,2}(ℝ^n) →L[ℝ] W^{m,2}(ℝ^n) :=
  (dilationWkpCLM (by norm_num) h hh.ne').comp
    (T.comp (dilationWkpCLM (by norm_num) h⁻¹ (inv_ne_zero hh.ne')))

theorem dilation_reciprocal_right {h : ℝ} (hh : 0 < h)
    (U : W^{k,2}(ℝ^n)) :
    dilationWkpCLM (by norm_num) h hh.ne'
      (dilationWkpCLM (by norm_num) h⁻¹ (inv_ne_zero hh.ne') U) = U := by
  simpa only [inv_inv] using
    dilationWkpCLM_inv_dilationWkpCLM (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
      h⁻¹ (inv_ne_zero hh.ne') U

theorem norm_rescaledSobolevOperator_le {h : ℝ} (hh : 0 < h)
    (T : W^{k,2}(ℝ^n) →L[ℝ] W^{m,2}(ℝ^n)) (C : ℝ) (hC : 0 ≤ C)
    (hT : ∀ U, scaledHilbertNorm h (T U) ≤ C * scaledHilbertNorm h U) :
    ‖rescaledSobolevOperator hh T‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro U
  let V := dilationWkpCLM (by norm_num) h⁻¹ (inv_ne_zero hh.ne') U
  calc
    ‖rescaledSobolevOperator hh T U‖ =
        dilationL2Factor n h * scaledHilbertNorm h (T V) :=
      norm_dilation_eq_scaledHilbertNorm hh _
    _ ≤ dilationL2Factor n h * (C * scaledHilbertNorm h V) :=
      mul_le_mul_of_nonneg_left (hT V) (dilationL2Factor_pos hh).le
    _ = C * (dilationL2Factor n h * scaledHilbertNorm h V) := by ring
    _ = C * ‖U‖ := by
      rw [← norm_dilation_eq_scaledHilbertNorm hh V, dilation_reciprocal_right hh]

theorem norm_rescaledSobolevOperator_le_of_sum {h : ℝ} (hh : 0 < h)
    (T : W^{k,2}(ℝ^n) →L[ℝ] W^{m,2}(ℝ^n)) (C : ℝ) (hC : 0 ≤ C)
    (hT : ∀ U, scaledDerivativeSum h (T U) ≤ C * scaledDerivativeSum h U) :
    ‖rescaledSobolevOperator hh T‖ ≤ C * (Fintype.card (DerivIndex n k) : ℝ) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC (Nat.cast_nonneg _))
  intro U
  let V := dilationWkpCLM (by norm_num) h⁻¹ (inv_ne_zero hh.ne') U
  calc
    ‖rescaledSobolevOperator hh T U‖ ≤
        derivativeSum (dilationWkpCLM (by norm_num) h hh.ne' (T V)) :=
      norm_le_derivativeSum _
    _ = dilationL2Factor n h * scaledDerivativeSum h (T V) :=
      derivativeSum_dilation hh _
    _ ≤ dilationL2Factor n h * (C * scaledDerivativeSum h V) :=
      mul_le_mul_of_nonneg_left (hT V) (dilationL2Factor_pos hh).le
    _ = C * derivativeSum (dilationWkpCLM (by norm_num) h hh.ne' V) := by
      rw [derivativeSum_dilation hh]
      ring
    _ = C * derivativeSum U := by rw [dilation_reciprocal_right hh]
    _ ≤ C * ((Fintype.card (DerivIndex n k) : ℝ) * ‖U‖) :=
      mul_le_mul_of_nonneg_left (derivativeSum_le_card_mul_norm U) hC
    _ = _ := by ring


end

end WeightedCalderon.Semiclassical
