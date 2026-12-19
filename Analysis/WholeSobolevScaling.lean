module

public import CompactSmoothSobolevBounds
public import SemiclassicalHilbert

/-!
# Rescale genuine compact forcing with the exact source exponent

This connects the compact classical-derivative constructor to the actual
whole-space Sobolev dilation. Its input is a bound already proved for the
constructed graph. The exponent after rescaling is exactly M+1-n/2.
-/

@[expose] public section

namespace WeightedCalderon.Profile

open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.Semiclassical
open scoped ENNReal Sobolev

noncomputable section

variable {n k : ℕ}

theorem wholeScaledSobolevSum_eq_scaledDerivativeSum {h : ℝ} (hh : 0 ≤ h)
    (U : W^{k,2}(ℝ^n)) :
    wholeScaledSobolevSum h U = scaledDerivativeSum h U := by
  unfold wholeScaledSobolevSum scaledDerivativeSum
  rw [abs_of_nonneg hh]
  rfl

theorem dilation_base_of_ae {h : ℝ} (hh : 0 < h) (U : W^{k,2}(ℝ^n))
    (f : ℝ^n → ℝ) (hf : baseRepresentative U =ᵐ[volume] f) :
    baseRepresentative (dilationWkpCLM (by norm_num) h hh.ne' U) =ᵐ[volume]
      (fun x => f (h • x)) := by
  have hd := dilationWkpCLM_base_ae (by norm_num : (2 : ℝ≥0∞) ≠ ∞) h hh.ne' U
  simp only [SobolevSpace.domainMeasure, Measure.restrict_univ] at hd
  exact hd.trans ((Measure.quasiMeasurePreserving_smul volume hh.ne').ae_eq_comp hf)

theorem norm_dilation_le_of_wholeScaled_bound {h : ℝ} (hh : 0 < h)
    (U : W^{k,2}(ℝ^n)) (D : ℝ) (M : ℕ)
    (hb : wholeScaledSobolevSum h U ≤ D * h ^ (M + 1)) :
    ‖dilationWkpCLM (by norm_num) h hh.ne' U‖ ≤
      D * h ^ (((M + 1 : ℕ) : ℝ) - (n : ℝ) / 2) := by
  apply norm_dilation_le_of_scaled_bound hh U D ((M + 1 : ℕ) : ℝ)
  rw [Real.rpow_natCast]
  rw [wholeScaledSobolevSum_eq_scaledDerivativeSum hh.le U] at hb
  exact hb

theorem scaledHilbertNorm_le_of_wholeScaled_bound {h : ℝ} (hh : 0 < h)
    (U : W^{k,2}(ℝ^n)) (D : ℝ) (M : ℕ)
    (hb : wholeScaledSobolevSum h U ≤ D * h ^ (M + 1)) :
    scaledHilbertNorm h U ≤ D * h ^ (M + 1) := by
  apply (scaledHilbertNorm_compare_sum hh U).1.trans
  rw [wholeScaledSobolevSum_eq_scaledDerivativeSum hh.le U] at hb
  exact hb


end

end WeightedCalderon.Profile
