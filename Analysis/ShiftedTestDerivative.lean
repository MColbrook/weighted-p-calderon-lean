module

public import TestConjugation
public import SecondOrderAdjointBound

/-! Actual shifted test derivatives and their L2 estimates. -/

@[expose] public section

namespace WeightedCalderon.CompactTest

open WeightedCalderon.WeakProblem
open scoped ContDiff Distributions

noncomputable section

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Space n)}

def shiftedScaledTestDerivative (h : ℝ) (i : Fin n)
    (v : Space n → ℝ) (hv : ContDiff ℝ ∞ v) : Module.End ℝ (SmoothTest Ω) :=
  scaledAxialDerivative h i + multiplier v hv

theorem shiftedScaledTestDerivative_apply (h : ℝ) (i : Fin n)
    (v : Space n → ℝ) (hv : ContDiff ℝ ∞ v) (φ : SmoothTest Ω) :
    shiftedScaledTestDerivative h i v hv φ =
      h • coordinateTestDerivative i φ + multiplier v hv φ := rfl

theorem exponentialConjugation_scaled (f : Space n → ℝ) (hf : ContDiff ℝ ∞ f)
    (h : ℝ) (i : Fin n) :
    exponentialConjugation (Ω := Ω) f hf (scaledAxialDerivative h i) =
      shiftedScaledTestDerivative h i (scaledCoefficientDerivative h i f)
        (scaledCoefficientDerivative_contDiff h i f hf) := by
  simp only [scaledAxialDerivative, map_smul, exponentialConjugation_coordinate]
  ext φ x
  change h * (coordinateTestDerivative i φ x +
      fderiv ℝ f x (EuclideanSpace.basisFun (Fin n) ℝ i) * φ x) =
    h * coordinateTestDerivative i φ x +
      (h * fderiv ℝ f x (EuclideanSpace.basisFun (Fin n) ℝ i)) * φ x
  ring

theorem shiftedScaledTestDerivative_twice (h : ℝ) (i j : Fin n)
    (vi vj : Space n → ℝ) (hvi : ContDiff ℝ ∞ vi) (hvj : ContDiff ℝ ∞ vj)
    (φ : SmoothTest Ω) :
    shiftedScaledTestDerivative h j vj hvj (shiftedScaledTestDerivative h i vi hvi φ) =
      h ^ 2 • coordinateTestDerivative j (coordinateTestDerivative i φ) +
      multiplier vi hvi (h • coordinateTestDerivative j φ) +
      multiplier vj hvj (h • coordinateTestDerivative i φ) +
      multiplier (scaledCoefficientDerivative h j vi)
        (scaledCoefficientDerivative_contDiff h j vi hvi) φ +
      multiplier vj hvj (multiplier vi hvi φ) := by
  simp only [shiftedScaledTestDerivative_apply, map_add, smul_add]
  rw [scaled_derivative_multiplier]
  simp only [map_smul, smul_smul, ← pow_two]
  abel

theorem multiplier_norm_test_bound (b : Space n → ℝ) (hb : ContDiff ℝ ∞ b)
    (C : ℝ) (hC : 0 ≤ C) (h0 : ∀ x ∈ Ω, |b x| ≤ C) (h : ℝ) (φ : SmoothTest Ω) :
    ‖toL2 (multiplier b hb φ)‖ ≤ C * testH2Norm h φ :=
  (toL2_multiplier_norm_le b hb C hC h0 φ).trans
    (mul_le_mul_of_nonneg_left (toL2_norm_le_testH2Norm h φ) hC)

theorem shiftedScaledTestDerivative_multiplier_norm_le (h : ℝ) (i : Fin n)
    (b v : Space n → ℝ) (hb : ContDiff ℝ ∞ b) (hv : ContDiff ℝ ∞ v)
    (C B : ℝ) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hb0 : ∀ x ∈ Ω, |b x| ≤ C)
    (hb1 : ∀ x ∈ Ω, |scaledCoefficientDerivative h i b x| ≤ C)
    (hv0 : ∀ x ∈ Ω, |v x| ≤ B) (φ : SmoothTest Ω) :
    ‖toL2 (shiftedScaledTestDerivative h i v hv (multiplier b hb φ))‖ ≤
      C * (2 + B) * testH2Norm h φ := by
  rw [shiftedScaledTestDerivative_apply, map_add]
  calc
    _ ≤ ‖toL2 (h • coordinateTestDerivative i (multiplier b hb φ))‖ +
      ‖toL2 (multiplier v hv (multiplier b hb φ))‖ := norm_add_le _ _
    _ ≤ 2 * C * testH2Norm h φ + B * (C * testH2Norm h φ) :=
      add_le_add (scaled_derivative_multiplier_norm_le h i b hb C hC hb0 hb1 φ)
        ((toL2_multiplier_norm_le v hv B hB hv0 _).trans
          (mul_le_mul_of_nonneg_left (multiplier_norm_test_bound b hb C hC hb0 h φ) hB))
    _ = _ := by ring

theorem shiftedScaledTestDerivative_twice_multiplier_norm_le (h : ℝ) (i j : Fin n)
    (b vi vj : Space n → ℝ) (hb : ContDiff ℝ ∞ b)
    (hvi : ContDiff ℝ ∞ vi) (hvj : ContDiff ℝ ∞ vj)
    (C B D : ℝ) (hC : 0 ≤ C) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hb0 : ∀ x ∈ Ω, |b x| ≤ C)
    (hb1i : ∀ x ∈ Ω, |scaledCoefficientDerivative h i b x| ≤ C)
    (hb1j : ∀ x ∈ Ω, |scaledCoefficientDerivative h j b x| ≤ C)
    (hb2 : ∀ x ∈ Ω, |scaledCoefficientDerivative h j (scaledCoefficientDerivative h i b) x| ≤ C)
    (hvi0 : ∀ x ∈ Ω, |vi x| ≤ B) (hvj0 : ∀ x ∈ Ω, |vj x| ≤ B)
    (hvi1 : ∀ x ∈ Ω, |scaledCoefficientDerivative h j vi x| ≤ D)
    (φ : SmoothTest Ω) :
    ‖toL2 (shiftedScaledTestDerivative h j vj hvj
      (shiftedScaledTestDerivative h i vi hvi (multiplier b hb φ)))‖ ≤
        C * (4 + 4 * B + D + B ^ 2) * testH2Norm h φ := by
  have hn := multiplier_norm_test_bound b hb C hC hb0 h φ
  have hdi := scaled_derivative_multiplier_norm_le h i b hb C hC hb0 hb1i φ
  have hdj := scaled_derivative_multiplier_norm_le h j b hb C hC hb0 hb1j φ
  have hdji := scaled_derivative_twice_multiplier_norm_le h i j b hb C hC
    hb0 hb1i hb1j hb2 φ
  rw [shiftedScaledTestDerivative_twice, map_add, map_add, map_add, map_add]
  calc
    _ ≤ ‖toL2 (h ^ 2 • coordinateTestDerivative j
          (coordinateTestDerivative i (multiplier b hb φ)))‖ +
        ‖toL2 (multiplier vi hvi (h • coordinateTestDerivative j (multiplier b hb φ)))‖ +
        ‖toL2 (multiplier vj hvj (h • coordinateTestDerivative i (multiplier b hb φ)))‖ +
        ‖toL2 (multiplier (scaledCoefficientDerivative h j vi)
          (scaledCoefficientDerivative_contDiff h j vi hvi) (multiplier b hb φ))‖ +
        ‖toL2 (multiplier vj hvj (multiplier vi hvi (multiplier b hb φ)))‖ :=
      (norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add
          ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)) le_rfl)
    _ ≤ 4 * C * testH2Norm h φ +
        B * (2 * C * testH2Norm h φ) +
        B * (2 * C * testH2Norm h φ) +
        D * (C * testH2Norm h φ) +
        B * (B * (C * testH2Norm h φ)) := by
      apply add_le_add (add_le_add (add_le_add (add_le_add hdji ?_) ?_) ?_) ?_
      · exact (toL2_multiplier_norm_le vi hvi B hB hvi0 _).trans
          (mul_le_mul_of_nonneg_left hdj hB)
      · exact (toL2_multiplier_norm_le vj hvj B hB hvj0 _).trans
          (mul_le_mul_of_nonneg_left hdi hB)
      · exact (toL2_multiplier_norm_le _ _ D hD hvi1 _).trans
          (mul_le_mul_of_nonneg_left hn hD)
      · exact (toL2_multiplier_norm_le vj hvj B hB hvj0 _).trans
          (mul_le_mul_of_nonneg_left
            ((toL2_multiplier_norm_le vi hvi B hB hvi0 _).trans
              (mul_le_mul_of_nonneg_left hn hB)) hB)
    _ = _ := by ring


end

end WeightedCalderon.CompactTest
