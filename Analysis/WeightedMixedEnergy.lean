module

public import ProductEllipticEstimate

/-!
# Weighted mixed second-derivative positivity for the actual product model

All identities are on the genuine compact-test domain with the
Lebesgue integral. Fast coefficients are differentiated only in
directions in which they are proved constant.
-/

@[expose] public section

namespace WeightedCalderon.CompactTest

open MeasureTheory Set
open WeightedCalderon.WeakProblem
open scoped ContDiff Distributions InnerProductSpace

noncomputable section

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Space n)}

theorem pairing_coordinate_weighted_second_cross (i j : Fin n)
    (c : Space n → ℝ) (hc : ContDiff ℝ ∞ c)
    (hci : ∀ x, fderiv ℝ c x (EuclideanSpace.basisFun (Fin n) ℝ i) = 0)
    (hcj : ∀ x, fderiv ℝ c x (EuclideanSpace.basisFun (Fin n) ℝ j) = 0)
    (φ : SmoothTest Ω) :
    pairing (coordinateTestDerivative i (coordinateTestDerivative i φ))
      (multiplier c hc (coordinateTestDerivative j (coordinateTestDerivative j φ))) =
      pairing (multiplier c hc (coordinateTestDerivative i (coordinateTestDerivative j φ)))
        (coordinateTestDerivative i (coordinateTestDerivative j φ)) := by
  have hi := pairing_derivative (EuclideanSpace.basisFun (Fin n) ℝ i)
    (coordinateTestDerivative i φ)
    (multiplier c hc (coordinateTestDerivative j (coordinateTestDerivative j φ)))
  change pairing (coordinateTestDerivative i φ)
      (coordinateTestDerivative i
        (multiplier c hc (coordinateTestDerivative j (coordinateTestDerivative j φ)))) =
    -pairing (coordinateTestDerivative i (coordinateTestDerivative i φ))
      (multiplier c hc (coordinateTestDerivative j (coordinateTestDerivative j φ))) at hi
  have hmove : coordinateTestDerivative i
      (multiplier c hc (coordinateTestDerivative j (coordinateTestDerivative j φ))) =
      multiplier c hc (coordinateTestDerivative i
        (coordinateTestDerivative j (coordinateTestDerivative j φ))) :=
    derivative_multiplier_of_zero _ c hc hci _
  have hcomm : coordinateTestDerivative i (coordinateTestDerivative j (coordinateTestDerivative j φ)) =
      coordinateTestDerivative j (coordinateTestDerivative j (coordinateTestDerivative i φ)) := by
    rw [coordinateTestDerivative_apply_commute i j (coordinateTestDerivative j φ),
      coordinateTestDerivative_apply_commute i j φ]
  rw [hmove, hcomm] at hi
  have hj := pairing_weighted_derivative_energy (EuclideanSpace.basisFun (Fin n) ℝ j)
    c hc hcj (coordinateTestDerivative i φ)
  change -pairing (multiplier c hc
      (coordinateTestDerivative j (coordinateTestDerivative j (coordinateTestDerivative i φ))))
        (coordinateTestDerivative i φ) =
    pairing (multiplier c hc (coordinateTestDerivative j (coordinateTestDerivative i φ)))
      (coordinateTestDerivative j (coordinateTestDerivative i φ)) at hj
  rw [pairing_symm (multiplier c hc
    (coordinateTestDerivative j (coordinateTestDerivative j (coordinateTestDerivative i φ))))
      (coordinateTestDerivative i φ)] at hj
  calc
    _ = -pairing (coordinateTestDerivative i φ)
        (multiplier c hc (coordinateTestDerivative j
          (coordinateTestDerivative j (coordinateTestDerivative i φ)))) := by linarith
    _ = _ := by
      rw [hj, coordinateTestDerivative_apply_commute j i φ]

theorem pairing_fast_flat_cross (h : ℝ) (b : Fin n) (I J : Finset (Fin n))
    (hI : ∀ i ∈ I, i ≠ b) (hJ : ∀ j ∈ J, j ≠ b)
    (k : ℝ → ℝ) (hk : ContDiff ℝ ∞ k) (φ : SmoothTest Ω) :
    pairing (positiveFlatLaplacian h I φ)
      (fastMultiplier k hk h b (positiveFlatLaplacian h J φ)) =
      h ^ 4 * ∑ i ∈ I, ∑ j ∈ J,
        pairing (fastMultiplier k hk h b
          (coordinateTestDerivative i (coordinateTestDerivative j φ)))
            (coordinateTestDerivative i (coordinateTestDerivative j φ)) := by
  rw [positiveFlatLaplacian_apply, positiveFlatLaplacian_apply, map_smul]
  simp only [map_sum, pairing_smul_left, pairing_smul_right,
    pairing_sum_left, pairing_sum_right]
  have heq : (∑ i ∈ I, ∑ j ∈ J,
      pairing (coordinateTestDerivative i (coordinateTestDerivative i φ))
        (fastMultiplier k hk h b (coordinateTestDerivative j (coordinateTestDerivative j φ)))) =
      ∑ i ∈ I, ∑ j ∈ J,
        pairing (fastMultiplier k hk h b
          (coordinateTestDerivative i (coordinateTestDerivative j φ)))
            (coordinateTestDerivative i (coordinateTestDerivative j φ)) := by
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    exact pairing_coordinate_weighted_second_cross i j (fastCoefficient k h b)
      (fastCoefficient_contDiff k hk h b)
      (fastCoefficient_direction_zero k hk h b i (hI i hi))
      (fastCoefficient_direction_zero k hk h b j (hJ j hj)) φ
  rw [← Finset.mul_sum, Finset.sum_comm, heq]
  ring

theorem pairing_fast_flat_cross_nonneg (h : ℝ) (b : Fin n) (I J : Finset (Fin n))
    (hI : ∀ i ∈ I, i ≠ b) (hJ : ∀ j ∈ J, j ≠ b)
    (k : ℝ → ℝ) (hk : ContDiff ℝ ∞ k) (hkn : ∀ s, 0 ≤ k s) (φ : SmoothTest Ω) :
    0 ≤ pairing (positiveFlatLaplacian h I φ)
      (fastMultiplier k hk h b (positiveFlatLaplacian h J φ)) := by
  rw [pairing_fast_flat_cross h b I J hI hJ k hk φ]
  apply mul_nonneg (by positivity)
  apply Finset.sum_nonneg
  intro i hi
  apply Finset.sum_nonneg
  intro j hj
  have hm := pairing_weighted_lower (fastCoefficient k h b)
    (fastCoefficient_contDiff k hk h b) 0 (fun x => hkn _)
      (coordinateTestDerivative i (coordinateTestDerivative j φ))
  simpa only [zero_mul, fastMultiplier] using! hm

theorem toL2_components_le_sum (φ ψ : SmoothTest Ω) (hpos : 0 ≤ pairing φ ψ) :
    ‖toL2 φ‖ ≤ ‖toL2 (φ + ψ)‖ ∧ ‖toL2 ψ‖ ≤ ‖toL2 (φ + ψ)‖ := by
  rw [map_add]
  have heq : ‖toL2 φ + toL2 ψ‖ ^ 2 =
      ‖toL2 φ‖ ^ 2 + ‖toL2 ψ‖ ^ 2 + 2 * pairing φ ψ := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, real_inner_self_eq_norm_sq,
      toL2_inner]
    rw [pairing_symm ψ φ]
    ring
  constructor
  · apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    nlinarith [sq_nonneg ‖toL2 ψ‖]
  · apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    nlinarith [sq_nonneg ‖toL2 φ‖]


end

end WeightedCalderon.CompactTest
