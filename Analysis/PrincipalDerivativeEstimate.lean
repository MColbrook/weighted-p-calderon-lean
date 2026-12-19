module

public import WeightedMixedEnergy

/-!
# Uniform second-coordinate estimates for the actual product principal part

The constants depend only on the two ellipticity bounds for k. Their
proof uses compact-support integration by parts and Cauchy-Schwarz.
In particular no derivative of k(x_b/h) enters the bounds.
-/

@[expose] public section

namespace WeightedCalderon.CompactTest

open MeasureTheory Set
open WeightedCalderon.WeakProblem
open scoped ContDiff Distributions InnerProductSpace

noncomputable section

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Space n)}

def principalPositive (h : ℝ) (a b : Fin n) (k : ℝ → ℝ) (hk : ContDiff ℝ ∞ k) :
    SmoothTest Ω →ₗ[ℝ] SmoothTest Ω :=
  positiveFlatLaplacian h {a} + productPositive h b (transverseIndices a b) k hk

theorem principalPositive_parts_bound (h : ℝ) (a b : Fin n) (hab : a ≠ b)
    (k : ℝ → ℝ) (hk : ContDiff ℝ ∞ k) (hkn : ∀ s, 0 ≤ k s) (φ : SmoothTest Ω) :
    ‖toL2 (positiveFlatLaplacian h {a} φ)‖ ≤
        ‖toL2 (principalPositive h a b k hk φ)‖ ∧
    ‖toL2 (productPositive h b (transverseIndices a b) k hk φ)‖ ≤
        ‖toL2 (principalPositive h a b k hk φ)‖ := by
  have hcross : 0 ≤ pairing (positiveFlatLaplacian h {a} φ)
      (productPositive h b (transverseIndices a b) k hk φ) := by
    rw [productPositive_apply, pairing_add_right]
    apply add_nonneg (pairing_positiveFlat_cross_nonneg h {a} {b} φ)
    apply pairing_fast_flat_cross_nonneg h b {a} (transverseIndices a b)
      (fun i hi => by
        have he : i = a := Finset.mem_singleton.mp hi
        subst i
        exact hab)
      (fun j hj => transverseIndices_ne_fast a b j hj) k hk hkn φ
  exact toL2_components_le_sum _ _ hcross

def principalDerivativeConstant (κ C : ℝ) : ℝ := 1 + C / κ + 1 / κ

theorem principalDerivativeConstant_nonneg (κ C : ℝ) (hκ : 0 < κ) (hC : 0 ≤ C) :
    0 ≤ principalDerivativeConstant κ C := by
  unfold principalDerivativeConstant
  positivity

theorem principalPositive_diagonal_bound (h : ℝ) (a b : Fin n) (hab : a ≠ b)
    (k : ℝ → ℝ) (hk : ContDiff ℝ ∞ k) (κ C : ℝ) (hκ : 0 < κ) (hC : 0 ≤ C)
    (hlower : ∀ s, κ ≤ k s) (hupper : ∀ s, |k s| ≤ C)
    (i : Fin n) (φ : SmoothTest Ω) :
    ‖toL2 (h ^ 2 • coordinateTestDerivative i (coordinateTestDerivative i φ))‖ ≤
      principalDerivativeConstant κ C * ‖toL2 (principalPositive h a b k hk φ)‖ := by
  classical
  have hCD := principalDerivativeConstant_nonneg κ C hκ hC
  have hparts := principalPositive_parts_bound h a b hab k hk
    (fun s => hκ.le.trans (hlower s)) φ
  have hone : 1 ≤ principalDerivativeConstant κ C := by
    unfold principalDerivativeConstant
    have hc : 0 ≤ C / κ := div_nonneg hC hκ.le
    have hd : 0 ≤ 1 / κ := by positivity
    linarith
  by_cases hia : i = a
  · subst i
    calc
      _ ≤ ‖toL2 (positiveFlatLaplacian h {a} φ)‖ :=
        positiveFlatLaplacian_mixed_norm_le h {a} a a (by simp) (by simp) φ
      _ ≤ ‖toL2 (principalPositive h a b k hk φ)‖ := hparts.1
      _ ≤ _ := le_mul_of_one_le_left (norm_nonneg _) hone
  by_cases hib : i = b
  · subst i
    have hcoef : 1 + C / κ ≤ principalDerivativeConstant κ C := by
      unfold principalDerivativeConstant
      have hd : 0 ≤ 1 / κ := by positivity
      linarith
    calc
      _ ≤ ‖toL2 (positiveFlatLaplacian h {b} φ)‖ :=
        positiveFlatLaplacian_mixed_norm_le h {b} b b (by simp) (by simp) φ
      _ ≤ (1 + C / κ) * ‖toL2 (productPositive h b (transverseIndices a b) k hk φ)‖ :=
        productPositive_coordinate_bound h b (transverseIndices a b) k hk κ C hκ hC hlower hupper φ
      _ ≤ _ := mul_le_mul hcoef hparts.2 (norm_nonneg _) hCD
  · have hi : i ∈ transverseIndices a b := by simp [transverseIndices, hia, hib]
    have hJ : ‖toL2 (positiveFlatLaplacian h (transverseIndices a b) φ)‖ ≤
        (1 / κ) * ‖toL2 (productPositive h b (transverseIndices a b) k hk φ)‖ := by
      calc
        _ ≤ ‖toL2 (productPositive h b (transverseIndices a b) k hk φ)‖ / κ := by
          apply (le_div_iff₀ hκ).mpr
          simpa only [mul_comm] using
            productPositive_transverse_bound h b (transverseIndices a b) k hk κ hκ hlower φ
        _ = _ := by ring
    have hcoef : 1 / κ ≤ principalDerivativeConstant κ C := by
      unfold principalDerivativeConstant
      have hc : 0 ≤ C / κ := div_nonneg hC hκ.le
      linarith
    calc
      _ ≤ ‖toL2 (positiveFlatLaplacian h (transverseIndices a b) φ)‖ :=
        positiveFlatLaplacian_mixed_norm_le h (transverseIndices a b) i i hi hi φ
      _ ≤ (1 / κ) * ‖toL2 (productPositive h b (transverseIndices a b) k hk φ)‖ := hJ
      _ ≤ _ := mul_le_mul hcoef hparts.2 (norm_nonneg _) hCD

theorem principalPositive_mixed_bound (h : ℝ) (a b : Fin n) (hab : a ≠ b)
    (k : ℝ → ℝ) (hk : ContDiff ℝ ∞ k) (κ C : ℝ) (hκ : 0 < κ) (hC : 0 ≤ C)
    (hlower : ∀ s, κ ≤ k s) (hupper : ∀ s, |k s| ≤ C)
    (i j : Fin n) (φ : SmoothTest Ω) :
    ‖toL2 (h ^ 2 • coordinateTestDerivative i (coordinateTestDerivative j φ))‖ ≤
      principalDerivativeConstant κ C * ‖toL2 (principalPositive h a b k hk φ)‖ := by
  have hCD := principalDerivativeConstant_nonneg κ C hκ hC
  have hi := principalPositive_diagonal_bound h a b hab k hk κ C hκ hC hlower hupper i φ
  have hj := principalPositive_diagonal_bound h a b hab k hk κ C hκ hC hlower hupper j φ
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hCD (norm_nonneg _))).mp
  calc
    _ = h ^ 4 * pairing (coordinateTestDerivative i (coordinateTestDerivative j φ))
        (coordinateTestDerivative i (coordinateTestDerivative j φ)) := by
      rw [toL2_norm_sq, pairing_smul_left, pairing_smul_right]
      ring
    _ = h ^ 4 * pairing (coordinateTestDerivative i (coordinateTestDerivative i φ))
        (coordinateTestDerivative j (coordinateTestDerivative j φ)) := by
      rw [pairing_coordinate_second_cross i j φ]
    _ = pairing (h ^ 2 • coordinateTestDerivative i (coordinateTestDerivative i φ))
        (h ^ 2 • coordinateTestDerivative j (coordinateTestDerivative j φ)) := by
      rw [pairing_smul_left, pairing_smul_right]
      ring
    _ ≤ ‖toL2 (h ^ 2 • coordinateTestDerivative i (coordinateTestDerivative i φ))‖ *
        ‖toL2 (h ^ 2 • coordinateTestDerivative j (coordinateTestDerivative j φ))‖ :=
      toL2_pairing_le _ _
    _ ≤ (principalDerivativeConstant κ C * ‖toL2 (principalPositive h a b k hk φ)‖) *
        (principalDerivativeConstant κ C * ‖toL2 (principalPositive h a b k hk φ)‖) :=
      mul_le_mul hi hj (norm_nonneg _) (mul_nonneg hCD (norm_nonneg _))
    _ = _ := (pow_two _).symm


end

end WeightedCalderon.CompactTest
