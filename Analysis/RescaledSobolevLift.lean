module

public import QuantitativeSobolevLift
public import RescaledSobolevOperator

/-!
# Construct the actual rescaled Sobolev inverse from its L2 realization

A proved semiclassical graph bound is sufficient to construct the bounded
linear rescaled operator directly. The graph lift preserves the same original
L2 output after inverse dilation. The exact dimensional factors cancel, so
the bound loses only the finite input-row count. No unscaled h-dependent
regularity constant is silently promoted to a uniform estimate.
-/

@[expose] public section

namespace WeightedCalderon.SobolevLift

open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.Semiclassical
open scoped ENNReal Sobolev

noncomputable section

variable {n k m : ℕ}

theorem wkpBaseCoordinate_dilation {a : ℝ} (ha : a ≠ 0)
    (U : W^{m,2}(ℝ^n)) :
    wkpBaseCoordinateCLM (dilationWkpCLM (by norm_num) a ha U) =
      Lp.compSMul (domainMeasure n univ) 2 a ha (wkpBaseCoordinateCLM U) := by
  change wkpCoordinateCLM (baseIndex n m)
    (dilationWkpCLM (by norm_num) a ha U) = _
  rw [dilationWkpCLM_coordinate]
  simp only [baseIndex_toList, List.length_nil, pow_zero, one_smul]
  rfl

def rescaledBaseOperator {h : ℝ} (hh : 0 < h)
    (T : W^{k,2}(ℝ^n) →L[ℝ] DerivLp n 2 univ) :
    W^{k,2}(ℝ^n) →L[ℝ] DerivLp n 2 univ :=
  (Lp.compSMul (domainMeasure n univ) 2 h hh.ne').comp
    (T.comp (dilationWkpCLM (by norm_num) h⁻¹ (inv_ne_zero hh.ne')))

set_option maxHeartbeats 600000 in
theorem exists_rescaledSobolevLift_of_scaled_graph_bound {h : ℝ} (hh : 0 < h)
    (T : W^{k,2}(ℝ^n) →L[ℝ] DerivLp n 2 univ)
    (A : ℝ) (hA : 0 ≤ A)
    (hreg : ∀ F : W^{k,2}(ℝ^n), ∃ U : W^{m,2}(ℝ^n),
      wkpBaseCoordinateCLM U = T F ∧
        scaledDerivativeSum h U ≤ A * scaledDerivativeSum h F) :
    ∃ R : W^{k,2}(ℝ^n) →L[ℝ] W^{m,2}(ℝ^n),
      wkpBaseCoordinateCLM.comp R = rescaledBaseOperator hh T ∧
        ‖R‖ ≤ A * (Fintype.card (DerivIndex n k) : ℝ) ∧
        ∀ F : W^{k,2}(ℝ^n),
          wkpBaseCoordinateCLM
            (dilationWkpCLM (by norm_num) h⁻¹ (inv_ne_zero hh.ne') (R F)) =
              T (dilationWkpCLM (by norm_num) h⁻¹ (inv_ne_zero hh.ne') F) := by
  have hbound : ∀ F : W^{k,2}(ℝ^n), ∃ U : W^{m,2}(ℝ^n),
      wkpBaseCoordinateCLM U = rescaledBaseOperator hh T F ∧
        ‖U‖ ≤ (A * (Fintype.card (DerivIndex n k) : ℝ)) * ‖F‖ := by
    intro F
    let V := dilationWkpCLM (by norm_num) h⁻¹ (inv_ne_zero hh.ne') F
    obtain ⟨U, hU, hnorm⟩ := hreg V
    refine ⟨dilationWkpCLM (by norm_num) h hh.ne' U, ?_, ?_⟩
    · rw [wkpBaseCoordinate_dilation, hU]
      rfl
    · calc
        ‖dilationWkpCLM (by norm_num) h hh.ne' U‖ ≤
            derivativeSum (dilationWkpCLM (by norm_num) h hh.ne' U) :=
          norm_le_derivativeSum _
        _ = dilationL2Factor n h * scaledDerivativeSum h U :=
          derivativeSum_dilation hh U
        _ ≤ dilationL2Factor n h * (A * scaledDerivativeSum h V) :=
          mul_le_mul_of_nonneg_left hnorm (dilationL2Factor_pos hh).le
        _ = A * derivativeSum (dilationWkpCLM (by norm_num) h hh.ne' V) := by
          rw [derivativeSum_dilation hh]
          ring
        _ = A * derivativeSum F := by rw [dilation_reciprocal_right hh]
        _ ≤ A * ((Fintype.card (DerivIndex n k) : ℝ) * ‖F‖) :=
          mul_le_mul_of_nonneg_left (derivativeSum_le_card_mul_norm F) hA
        _ = _ := by ring
  obtain ⟨R, hR, hRnorm⟩ := exists_quantitativeSobolevLift isOpen_univ
    (rescaledBaseOperator hh T) (A * (Fintype.card (DerivIndex n k) : ℝ))
      (mul_nonneg hA (Nat.cast_nonneg _)) hbound
  refine ⟨R, hR, hRnorm, ?_⟩
  intro F
  have hbase : wkpBaseCoordinateCLM (R F) = rescaledBaseOperator hh T F :=
    DFunLike.congr_fun hR F
  rw [wkpBaseCoordinate_dilation, hbase]
  change Lp.compSMul (domainMeasure n univ) 2 h⁻¹ (inv_ne_zero hh.ne')
    (Lp.compSMul (domainMeasure n univ) 2 h hh.ne'
      (T (dilationWkpCLM (by norm_num) h⁻¹ (inv_ne_zero hh.ne') F))) = _
  rw [Lp.compSMul_inv_compSMul]


end

end WeightedCalderon.SobolevLift
