module

public import SecondOrderTestOperator

/-!
# Actual formal-adjoint smallness on compact tests

The bounds below use the genuine coefficient derivatives, the actual
Leibniz rule, and the literal semiclassical test-function H² sum.  No
operator-bound or adjoint hypothesis is assumed.
-/

@[expose] public section

namespace WeightedCalderon.CompactTest

open MeasureTheory Set
open WeightedCalderon.WeakProblem
open scoped ContDiff Distributions InnerProductSpace

noncomputable section

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Space n)}

def scaledCoefficientDerivative (h : ℝ) (i : Fin n) (b : Space n → ℝ) : Space n → ℝ :=
  fun x => h * fderiv ℝ b x (EuclideanSpace.basisFun (Fin n) ℝ i)

theorem scaledCoefficientDerivative_contDiff (h : ℝ) (i : Fin n)
    (b : Space n → ℝ) (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (scaledCoefficientDerivative h i b) :=
  contDiff_const.mul (directionalDerivative_contDiff _ b hb)

theorem scaled_derivative_multiplier (h : ℝ) (i : Fin n)
    (b : Space n → ℝ) (hb : ContDiff ℝ ∞ b) (φ : SmoothTest Ω) :
    h • coordinateTestDerivative i (multiplier b hb φ) =
      multiplier (scaledCoefficientDerivative h i b)
        (scaledCoefficientDerivative_contDiff h i b hb) φ +
      multiplier b hb (h • coordinateTestDerivative i φ) := by
  simp only [coordinateTestDerivative_apply]
  rw [derivative_multiplier]
  ext x
  change h * (fderiv ℝ b x (EuclideanSpace.basisFun (Fin n) ℝ i) * φ x +
      b x * derivative (EuclideanSpace.basisFun (Fin n) ℝ i) φ x) =
    (h * fderiv ℝ b x (EuclideanSpace.basisFun (Fin n) ℝ i)) * φ x +
      b x * (h * derivative (EuclideanSpace.basisFun (Fin n) ℝ i) φ x)
  ring

theorem scaled_derivative_twice_multiplier (h : ℝ) (i j : Fin n)
    (b : Space n → ℝ) (hb : ContDiff ℝ ∞ b) (φ : SmoothTest Ω) :
    h ^ 2 • coordinateTestDerivative j (coordinateTestDerivative i (multiplier b hb φ)) =
      multiplier (scaledCoefficientDerivative h j (scaledCoefficientDerivative h i b))
        (scaledCoefficientDerivative_contDiff h j _
          (scaledCoefficientDerivative_contDiff h i b hb)) φ +
      multiplier (scaledCoefficientDerivative h i b)
        (scaledCoefficientDerivative_contDiff h i b hb) (h • coordinateTestDerivative j φ) +
      multiplier (scaledCoefficientDerivative h j b)
        (scaledCoefficientDerivative_contDiff h j b hb) (h • coordinateTestDerivative i φ) +
      multiplier b hb (h ^ 2 • coordinateTestDerivative j (coordinateTestDerivative i φ)) := by
  have heq : h ^ 2 • coordinateTestDerivative j (coordinateTestDerivative i (multiplier b hb φ)) =
      h • coordinateTestDerivative j (h • coordinateTestDerivative i (multiplier b hb φ)) := by
    rw [map_smul, smul_smul, pow_two]
  rw [heq, scaled_derivative_multiplier, map_add, smul_add,
    scaled_derivative_multiplier, scaled_derivative_multiplier]
  simp only [map_smul, smul_smul, ← pow_two]
  abel

theorem scaled_derivative_multiplier_norm_le (h : ℝ) (i : Fin n)
    (b : Space n → ℝ) (hb : ContDiff ℝ ∞ b) (C : ℝ) (hC : 0 ≤ C)
    (h0 : ∀ x ∈ Ω, |b x| ≤ C)
    (h1 : ∀ x ∈ Ω, |scaledCoefficientDerivative h i b x| ≤ C) (φ : SmoothTest Ω) :
    ‖toL2 (h • coordinateTestDerivative i (multiplier b hb φ))‖ ≤
      2 * C * testH2Norm h φ := by
  rw [scaled_derivative_multiplier, map_add]
  calc
    _ ≤ ‖toL2 (multiplier (scaledCoefficientDerivative h i b)
          (scaledCoefficientDerivative_contDiff h i b hb) φ)‖ +
        ‖toL2 (multiplier b hb (h • coordinateTestDerivative i φ))‖ := norm_add_le _ _
    _ ≤ C * ‖toL2 φ‖ + C * ‖toL2 (h • coordinateTestDerivative i φ)‖ :=
      add_le_add (toL2_multiplier_norm_le _ _ C hC h1 φ)
        (toL2_multiplier_norm_le b hb C hC h0 _)
    _ ≤ C * testH2Norm h φ + C * testH2Norm h φ :=
      add_le_add (mul_le_mul_of_nonneg_left (toL2_norm_le_testH2Norm h φ) hC)
        (mul_le_mul_of_nonneg_left (first_norm_le_testH2Norm h i φ) hC)
    _ = _ := by ring

theorem scaled_derivative_twice_multiplier_norm_le (h : ℝ) (i j : Fin n)
    (b : Space n → ℝ) (hb : ContDiff ℝ ∞ b) (C : ℝ) (hC : 0 ≤ C)
    (h0 : ∀ x ∈ Ω, |b x| ≤ C)
    (h1i : ∀ x ∈ Ω, |scaledCoefficientDerivative h i b x| ≤ C)
    (h1j : ∀ x ∈ Ω, |scaledCoefficientDerivative h j b x| ≤ C)
    (h2 : ∀ x ∈ Ω, |scaledCoefficientDerivative h j (scaledCoefficientDerivative h i b) x| ≤ C)
    (φ : SmoothTest Ω) :
    ‖toL2 (h ^ 2 • coordinateTestDerivative j (coordinateTestDerivative i (multiplier b hb φ)))‖ ≤
      4 * C * testH2Norm h φ := by
  rw [scaled_derivative_twice_multiplier, map_add, map_add, map_add]
  calc
    _ ≤ ‖toL2 (multiplier (scaledCoefficientDerivative h j (scaledCoefficientDerivative h i b))
          (scaledCoefficientDerivative_contDiff h j _
            (scaledCoefficientDerivative_contDiff h i b hb)) φ)‖ +
        ‖toL2 (multiplier (scaledCoefficientDerivative h i b)
          (scaledCoefficientDerivative_contDiff h i b hb) (h • coordinateTestDerivative j φ))‖ +
        ‖toL2 (multiplier (scaledCoefficientDerivative h j b)
          (scaledCoefficientDerivative_contDiff h j b hb) (h • coordinateTestDerivative i φ))‖ +
        ‖toL2 (multiplier b hb (h ^ 2 • coordinateTestDerivative j (coordinateTestDerivative i φ)))‖ :=
      (norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
    _ ≤ C * ‖toL2 φ‖ + C * ‖toL2 (h • coordinateTestDerivative j φ)‖ +
        C * ‖toL2 (h • coordinateTestDerivative i φ)‖ +
        C * ‖toL2 (h ^ 2 • coordinateTestDerivative j (coordinateTestDerivative i φ))‖ :=
      add_le_add (add_le_add (add_le_add
        (toL2_multiplier_norm_le _ _ C hC h2 φ)
        (toL2_multiplier_norm_le _ _ C hC h1i _))
        (toL2_multiplier_norm_le _ _ C hC h1j _))
        (toL2_multiplier_norm_le b hb C hC h0 _)
    _ ≤ C * testH2Norm h φ + C * testH2Norm h φ +
        C * testH2Norm h φ + C * testH2Norm h φ :=
      add_le_add (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left (toL2_norm_le_testH2Norm h φ) hC)
        (mul_le_mul_of_nonneg_left (first_norm_le_testH2Norm h j φ) hC))
        (mul_le_mul_of_nonneg_left (first_norm_le_testH2Norm h i φ) hC))
        (mul_le_mul_of_nonneg_left (second_norm_le_testH2Norm h j i φ) hC)
    _ = _ := by ring

def secondOrderAdjointConstant (n : ℕ) (C : ℝ) : ℝ :=
  C * (1 + 2 * n + 4 * n ^ 2)

theorem scaledSecondOrderTestFormalAdjoint_norm_bound (h : ℝ) (hh : 0 ≤ h)
    (b0 : Space n → ℝ) (hb0 : ContDiff ℝ ∞ b0)
    (b1 : Fin n → Space n → ℝ) (hb1 : ∀ i, ContDiff ℝ ∞ (b1 i))
    (b2 : Fin n → Fin n → Space n → ℝ) (hb2 : ∀ i j, ContDiff ℝ ∞ (b2 i j))
    (C : ℝ) (hC : 0 ≤ C) (h0 : ∀ x ∈ Ω, |b0 x| ≤ C)
    (h1 : ∀ i x, x ∈ Ω → |b1 i x| ≤ C)
    (h1D : ∀ i x, x ∈ Ω → |scaledCoefficientDerivative h i (b1 i) x| ≤ C)
    (h2 : ∀ i j x, x ∈ Ω → |b2 i j x| ≤ C)
    (h2Di : ∀ i j x, x ∈ Ω → |scaledCoefficientDerivative h i (b2 i j) x| ≤ C)
    (h2Dj : ∀ i j x, x ∈ Ω → |scaledCoefficientDerivative h j (b2 i j) x| ≤ C)
    (h2Dji : ∀ i j x, x ∈ Ω →
      |scaledCoefficientDerivative h j (scaledCoefficientDerivative h i (b2 i j)) x| ≤ C)
    (φ : SmoothTest Ω) :
    ‖toL2 (scaledSecondOrderTestFormalAdjoint h b0 hb0 b1 hb1 b2 hb2 φ)‖ ≤
      h * secondOrderAdjointConstant n C * testH2Norm h φ := by
  rw [scaledSecondOrderTestFormalAdjoint_apply, map_smul, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg hh]
  apply (mul_le_mul_of_nonneg_left ?_ hh).trans_eq
    (mul_assoc h (secondOrderAdjointConstant n C) (testH2Norm h φ)).symm
  simp only [map_add, map_sum]
  calc
    _ ≤ ‖toL2 (multiplier b0 hb0 φ)‖ +
        (∑ i, ‖toL2 ((-h) • coordinateTestDerivative i (multiplier (b1 i) (hb1 i) φ))‖) +
        ∑ i, ∑ j, ‖toL2 (h ^ 2 • coordinateTestDerivative j
          (coordinateTestDerivative i (multiplier (b2 i j) (hb2 i j) φ)))‖ :=
      (norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _)))
        ((norm_sum_le _ _).trans (Finset.sum_le_sum (fun i hi => norm_sum_le _ _))))
    _ ≤ C * testH2Norm h φ + (∑ _i : Fin n, 2 * C * testH2Norm h φ) +
        ∑ _i : Fin n, ∑ _j : Fin n, 4 * C * testH2Norm h φ := by
      apply add_le_add (add_le_add ?_ ?_) ?_
      · exact (toL2_multiplier_norm_le b0 hb0 C hC h0 φ).trans
          (mul_le_mul_of_nonneg_left (toL2_norm_le_testH2Norm h φ) hC)
      · apply Finset.sum_le_sum
        intro i hi
        rw [neg_smul, map_neg, norm_neg]
        exact scaled_derivative_multiplier_norm_le h i (b1 i) (hb1 i) C hC (h1 i) (h1D i) φ
      · apply Finset.sum_le_sum
        intro i hi
        apply Finset.sum_le_sum
        intro j hj
        exact scaled_derivative_twice_multiplier_norm_le h i j (b2 i j) (hb2 i j) C hC
          (h2 i j) (h2Di i j) (h2Dj i j) (h2Dji i j) φ
    _ = _ := by simp [secondOrderAdjointConstant, Finset.sum_const]; ring

end

end WeightedCalderon.CompactTest
