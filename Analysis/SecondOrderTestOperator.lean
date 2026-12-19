module

public import TestSemiclassicalNorm
public import ProductEllipticEstimate

/-!
# Actual compact-test second-order operators and their formal adjoints

These operators use the genuine smooth test functions, actual scaled
coordinate derivatives, multipliers and real Lebesgue integral pairing.
The forward norm estimate is proved directly from the actual L2 bounds.
-/

@[expose] public section

namespace WeightedCalderon.CompactTest

open MeasureTheory Set
open WeightedCalderon.WeakProblem
open scoped ContDiff Distributions InnerProductSpace

noncomputable section

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Space n)}

def scaledSecondOrderTestOperator (h : ℝ)
    (b0 : Space n → ℝ) (hb0 : ContDiff ℝ ∞ b0)
    (b1 : Fin n → Space n → ℝ) (hb1 : ∀ i, ContDiff ℝ ∞ (b1 i))
    (b2 : Fin n → Fin n → Space n → ℝ) (hb2 : ∀ i j, ContDiff ℝ ∞ (b2 i j)) :
    Module.End ℝ (SmoothTest Ω) :=
  h • (multiplier b0 hb0 +
    (∑ i, (multiplier (b1 i) (hb1 i)).comp (h • coordinateTestDerivative i)) +
    ∑ i, ∑ j, (multiplier (b2 i j) (hb2 i j)).comp
      (h ^ 2 • (coordinateTestDerivative i).comp (coordinateTestDerivative j)))

def scaledSecondOrderTestFormalAdjoint (h : ℝ)
    (b0 : Space n → ℝ) (hb0 : ContDiff ℝ ∞ b0)
    (b1 : Fin n → Space n → ℝ) (hb1 : ∀ i, ContDiff ℝ ∞ (b1 i))
    (b2 : Fin n → Fin n → Space n → ℝ) (hb2 : ∀ i j, ContDiff ℝ ∞ (b2 i j)) :
    Module.End ℝ (SmoothTest Ω) :=
  h • (multiplier b0 hb0 +
    (∑ i, ((-h) • coordinateTestDerivative i).comp (multiplier (b1 i) (hb1 i))) +
    ∑ i, ∑ j, (h ^ 2 • (coordinateTestDerivative j).comp (coordinateTestDerivative i)).comp
      (multiplier (b2 i j) (hb2 i j)))

theorem scaledSecondOrderTestOperator_apply (h : ℝ)
    (b0 : Space n → ℝ) (hb0 : ContDiff ℝ ∞ b0)
    (b1 : Fin n → Space n → ℝ) (hb1 : ∀ i, ContDiff ℝ ∞ (b1 i))
    (b2 : Fin n → Fin n → Space n → ℝ) (hb2 : ∀ i j, ContDiff ℝ ∞ (b2 i j)) (φ : SmoothTest Ω) :
    scaledSecondOrderTestOperator h b0 hb0 b1 hb1 b2 hb2 φ =
      h • (multiplier b0 hb0 φ +
        (∑ i, multiplier (b1 i) (hb1 i) (h • coordinateTestDerivative i φ)) +
        ∑ i, ∑ j, multiplier (b2 i j) (hb2 i j)
          (h ^ 2 • coordinateTestDerivative i (coordinateTestDerivative j φ))) := by
  simp only [scaledSecondOrderTestOperator, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.sum_apply, LinearMap.comp_apply]

theorem scaledSecondOrderTestFormalAdjoint_apply (h : ℝ)
    (b0 : Space n → ℝ) (hb0 : ContDiff ℝ ∞ b0)
    (b1 : Fin n → Space n → ℝ) (hb1 : ∀ i, ContDiff ℝ ∞ (b1 i))
    (b2 : Fin n → Fin n → Space n → ℝ) (hb2 : ∀ i j, ContDiff ℝ ∞ (b2 i j)) (φ : SmoothTest Ω) :
    scaledSecondOrderTestFormalAdjoint h b0 hb0 b1 hb1 b2 hb2 φ =
      h • (multiplier b0 hb0 φ +
        (∑ i, (-h) • coordinateTestDerivative i (multiplier (b1 i) (hb1 i) φ)) +
        ∑ i, ∑ j, h ^ 2 • coordinateTestDerivative j
          (coordinateTestDerivative i (multiplier (b2 i j) (hb2 i j) φ))) := by
  simp only [scaledSecondOrderTestFormalAdjoint, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.sum_apply, LinearMap.comp_apply]

theorem scaledSecondOrderTest_formalAdjoint (h : ℝ)
    (b0 : Space n → ℝ) (hb0 : ContDiff ℝ ∞ b0)
    (b1 : Fin n → Space n → ℝ) (hb1 : ∀ i, ContDiff ℝ ∞ (b1 i))
    (b2 : Fin n → Fin n → Space n → ℝ) (hb2 : ∀ i j, ContDiff ℝ ∞ (b2 i j))
    (φ ψ : SmoothTest Ω) :
    pairing (scaledSecondOrderTestOperator h b0 hb0 b1 hb1 b2 hb2 φ) ψ =
      pairing φ (scaledSecondOrderTestFormalAdjoint h b0 hb0 b1 hb1 b2 hb2 ψ) := by
  have hfirst (i : Fin n) : pairing (multiplier (b1 i) (hb1 i) (h • coordinateTestDerivative i φ)) ψ =
      pairing φ ((-h) • coordinateTestDerivative i (multiplier (b1 i) (hb1 i) ψ)) := by
    rw [pairing_multiplier, pairing_smul_left, pairing_smul_right]
    simp only [coordinateTestDerivative_apply]
    rw [pairing_derivative]
    ring
  have hsecond (i j : Fin n) : pairing (multiplier (b2 i j) (hb2 i j)
      (h ^ 2 • coordinateTestDerivative i (coordinateTestDerivative j φ))) ψ =
      pairing φ (h ^ 2 • coordinateTestDerivative j (coordinateTestDerivative i
        (multiplier (b2 i j) (hb2 i j) ψ))) := by
    rw [pairing_multiplier, pairing_smul_left, pairing_smul_right]
    simp only [coordinateTestDerivative_apply]
    rw [pairing_derivative, pairing_derivative]
    ring
  simp only [scaledSecondOrderTestOperator_apply, scaledSecondOrderTestFormalAdjoint_apply,
    pairing_smul_left, pairing_smul_right, pairing_add_left, pairing_add_right,
    pairing_sum_left, pairing_sum_right]
  simp_rw [hfirst, hsecond, pairing_multiplier b0 hb0 φ ψ]
  simp only [pairing_smul_right]

theorem scaledSecondOrderTestOperator_norm_bound (h : ℝ) (hh : 0 ≤ h)
    (b0 : Space n → ℝ) (hb0 : ContDiff ℝ ∞ b0)
    (b1 : Fin n → Space n → ℝ) (hb1 : ∀ i, ContDiff ℝ ∞ (b1 i))
    (b2 : Fin n → Fin n → Space n → ℝ) (hb2 : ∀ i j, ContDiff ℝ ∞ (b2 i j))
    (C : ℝ) (hC : 0 ≤ C) (h0 : ∀ x ∈ Ω, |b0 x| ≤ C)
    (h1 : ∀ i x, x ∈ Ω → |b1 i x| ≤ C) (h2 : ∀ i j x, x ∈ Ω → |b2 i j x| ≤ C)
    (φ : SmoothTest Ω) :
    ‖toL2 (scaledSecondOrderTestOperator h b0 hb0 b1 hb1 b2 hb2 φ)‖ ≤ h * C * testH2Norm h φ := by
  rw [scaledSecondOrderTestOperator_apply, map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hh]
  apply (mul_le_mul_of_nonneg_left ?_ hh).trans_eq (mul_assoc h C (testH2Norm h φ)).symm
  simp only [map_add, map_sum]
  calc
    _ ≤ ‖toL2 (multiplier b0 hb0 φ)‖ +
        (∑ i, ‖toL2 (multiplier (b1 i) (hb1 i) (h • coordinateTestDerivative i φ))‖) +
        ∑ i, ∑ j, ‖toL2 (multiplier (b2 i j) (hb2 i j)
          (h ^ 2 • coordinateTestDerivative i (coordinateTestDerivative j φ)))‖ :=
      (norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _)))
        ((norm_sum_le _ _).trans (Finset.sum_le_sum (fun i hi => norm_sum_le _ _))))
    _ ≤ C * ‖toL2 φ‖ +
        (∑ i, C * ‖toL2 (h • coordinateTestDerivative i φ)‖) +
        ∑ i, ∑ j, C * ‖toL2 (h ^ 2 • coordinateTestDerivative i (coordinateTestDerivative j φ))‖ :=
      add_le_add (add_le_add (toL2_multiplier_norm_le b0 hb0 C hC h0 φ)
        (Finset.sum_le_sum (fun i hi => toL2_multiplier_norm_le (b1 i) (hb1 i) C hC (h1 i) _)))
        (Finset.sum_le_sum (fun i hi => Finset.sum_le_sum (fun j hj =>
          toL2_multiplier_norm_le (b2 i j) (hb2 i j) C hC (h2 i j) _)))
    _ = _ := by simp only [testH2Norm, mul_add, Finset.mul_sum]

end

end WeightedCalderon.CompactTest
