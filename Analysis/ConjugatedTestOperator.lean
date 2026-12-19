module

public import ShiftedTestDerivative

/-! Exact conjugation and bounds for the literal perturbation adjoint. -/

@[expose] public section

namespace WeightedCalderon.CompactTest

open WeightedCalderon.WeakProblem
open scoped ContDiff Distributions

noncomputable section

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Space n)}

def phaseShiftedTestDerivative (f : Space n → ℝ) (hf : ContDiff ℝ ∞ f)
    (h : ℝ) (i : Fin n) : Module.End ℝ (SmoothTest Ω) :=
  shiftedScaledTestDerivative h i (scaledCoefficientDerivative h i f)
    (scaledCoefficientDerivative_contDiff h i f hf)

theorem scaledSecondOrderTestFormalAdjoint_ring (h : ℝ)
    (b0 : Space n → ℝ) (hb0 : ContDiff ℝ ∞ b0)
    (b1 : Fin n → Space n → ℝ) (hb1 : ∀ i, ContDiff ℝ ∞ (b1 i))
    (b2 : Fin n → Fin n → Space n → ℝ) (hb2 : ∀ i j, ContDiff ℝ ∞ (b2 i j)) :
    scaledSecondOrderTestFormalAdjoint (Ω := Ω) h b0 hb0 b1 hb1 b2 hb2 =
      h • (multiplier b0 hb0 +
        (∑ i, (-scaledAxialDerivative h i) * multiplier (b1 i) (hb1 i)) +
        ∑ i, ∑ j, (scaledAxialDerivative h j * scaledAxialDerivative h i) *
          multiplier (b2 i j) (hb2 i j)) := by
  apply LinearMap.ext
  intro φ
  simp only [scaledSecondOrderTestFormalAdjoint, LinearMap.smul_apply,
    LinearMap.add_apply, LinearMap.sum_apply, LinearMap.comp_apply,
    Module.End.mul_apply, scaledAxialDerivative, map_smul, smul_smul,
    neg_smul, LinearMap.neg_apply, pow_two]

theorem conjugatedSecondOrderTestFormalAdjoint_apply
    (f : Space n → ℝ) (hf : ContDiff ℝ ∞ f) (h : ℝ)
    (b0 : Space n → ℝ) (hb0 : ContDiff ℝ ∞ b0)
    (b1 : Fin n → Space n → ℝ) (hb1 : ∀ i, ContDiff ℝ ∞ (b1 i))
    (b2 : Fin n → Fin n → Space n → ℝ) (hb2 : ∀ i j, ContDiff ℝ ∞ (b2 i j))
    (φ : SmoothTest Ω) :
    exponentialConjugation f hf
      (scaledSecondOrderTestFormalAdjoint h b0 hb0 b1 hb1 b2 hb2) φ =
      h • (multiplier b0 hb0 φ +
        (∑ i, -phaseShiftedTestDerivative f hf h i (multiplier (b1 i) (hb1 i) φ)) +
        ∑ i, ∑ j, phaseShiftedTestDerivative f hf h j
          (phaseShiftedTestDerivative f hf h i (multiplier (b2 i j) (hb2 i j) φ))) := by
  rw [scaledSecondOrderTestFormalAdjoint_ring]
  simp only [map_smul, map_add, map_sum, map_mul, map_neg,
    exponentialConjugation_scaled, exponentialConjugation_multiplier,
    LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sum_apply,
    Module.End.mul_apply, LinearMap.neg_apply, phaseShiftedTestDerivative]

def conjugatedAdjointConstant (n : ℕ) (C B D : ℝ) : ℝ :=
  C * (1 + n * (2 + B) + n ^ 2 * (4 + 4 * B + D + B ^ 2))

theorem conjugatedAdjointConstant_nonneg (C B D : ℝ)
    (hC : 0 ≤ C) (hB : 0 ≤ B) (hD : 0 ≤ D) :
    0 ≤ conjugatedAdjointConstant n C B D := by
  unfold conjugatedAdjointConstant
  positivity

theorem conjugatedSecondOrderTestFormalAdjoint_norm_bound
    (f : Space n → ℝ) (hf : ContDiff ℝ ∞ f) (h : ℝ) (hh : 0 ≤ h)
    (b0 : Space n → ℝ) (hb0 : ContDiff ℝ ∞ b0)
    (b1 : Fin n → Space n → ℝ) (hb1 : ∀ i, ContDiff ℝ ∞ (b1 i))
    (b2 : Fin n → Fin n → Space n → ℝ) (hb2 : ∀ i j, ContDiff ℝ ∞ (b2 i j))
    (C B D : ℝ) (hC : 0 ≤ C) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (h0 : ∀ x ∈ Ω, |b0 x| ≤ C)
    (h1 : ∀ i x, x ∈ Ω → |b1 i x| ≤ C)
    (h1D : ∀ i x, x ∈ Ω → |scaledCoefficientDerivative h i (b1 i) x| ≤ C)
    (h2 : ∀ i j x, x ∈ Ω → |b2 i j x| ≤ C)
    (h2Di : ∀ i j x, x ∈ Ω → |scaledCoefficientDerivative h i (b2 i j) x| ≤ C)
    (h2Dj : ∀ i j x, x ∈ Ω → |scaledCoefficientDerivative h j (b2 i j) x| ≤ C)
    (h2Dji : ∀ i j x, x ∈ Ω →
      |scaledCoefficientDerivative h j (scaledCoefficientDerivative h i (b2 i j)) x| ≤ C)
    (hv : ∀ i x, x ∈ Ω → |scaledCoefficientDerivative h i f x| ≤ B)
    (hw : ∀ i j x, x ∈ Ω →
      |scaledCoefficientDerivative h j (scaledCoefficientDerivative h i f) x| ≤ D)
    (φ : SmoothTest Ω) :
    ‖toL2 (exponentialConjugation f hf
      (scaledSecondOrderTestFormalAdjoint h b0 hb0 b1 hb1 b2 hb2) φ)‖ ≤
        h * conjugatedAdjointConstant n C B D * testH2Norm h φ := by
  rw [conjugatedSecondOrderTestFormalAdjoint_apply, map_smul, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg hh]
  apply (mul_le_mul_of_nonneg_left ?_ hh).trans_eq
    (mul_assoc h (conjugatedAdjointConstant n C B D) (testH2Norm h φ)).symm
  simp only [map_add, map_sum]
  calc
    _ ≤ ‖toL2 (multiplier b0 hb0 φ)‖ +
        (∑ i, ‖toL2 (-phaseShiftedTestDerivative f hf h i (multiplier (b1 i) (hb1 i) φ))‖) +
        ∑ i, ∑ j, ‖toL2 (phaseShiftedTestDerivative f hf h j
          (phaseShiftedTestDerivative f hf h i (multiplier (b2 i j) (hb2 i j) φ)))‖ :=
      (norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _)))
        ((norm_sum_le _ _).trans (Finset.sum_le_sum (fun i hi => norm_sum_le _ _))))
    _ ≤ C * testH2Norm h φ +
        (∑ _i : Fin n, C * (2 + B) * testH2Norm h φ) +
        ∑ _i : Fin n, ∑ _j : Fin n,
          C * (4 + 4 * B + D + B ^ 2) * testH2Norm h φ := by
      apply add_le_add (add_le_add (multiplier_norm_test_bound b0 hb0 C hC h0 h φ) ?_) ?_
      · apply Finset.sum_le_sum
        intro i hi
        rw [map_neg, norm_neg]
        exact shiftedScaledTestDerivative_multiplier_norm_le h i (b1 i)
          (scaledCoefficientDerivative h i f) (hb1 i)
          (scaledCoefficientDerivative_contDiff h i f hf)
          C B hC hB (h1 i) (h1D i) (hv i) φ
      · apply Finset.sum_le_sum
        intro i hi
        apply Finset.sum_le_sum
        intro j hj
        exact shiftedScaledTestDerivative_twice_multiplier_norm_le h i j (b2 i j)
          (scaledCoefficientDerivative h i f) (scaledCoefficientDerivative h j f)
          (hb2 i j) (scaledCoefficientDerivative_contDiff h i f hf)
          (scaledCoefficientDerivative_contDiff h j f hf)
          C B D hC hB hD (h2 i j) (h2Di i j) (h2Dj i j) (h2Dji i j)
          (hv i) (hv j) (hw i j) φ
    _ = _ := by
      simp only [conjugatedAdjointConstant, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
      ring


end

end WeightedCalderon.CompactTest
