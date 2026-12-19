module

public import CompactModel

/-!
# Actual mixed second derivative energy on compact tests

Repeated genuine Lebesgue integration by parts proves positivity of
cross terms between flat coordinate Laplacians. No derivatives of a
fast transverse coefficient occur in this identity.
-/

@[expose] public section

namespace WeightedCalderon.CompactTest

open MeasureTheory Set
open WeightedCalderon.WeakProblem
open scoped ContDiff Distributions InnerProductSpace

noncomputable section

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Space n)}

theorem coordinateTestDerivative_apply_commute (i j : Fin n) (φ : SmoothTest Ω) :
    coordinateTestDerivative i (coordinateTestDerivative j φ) =
      coordinateTestDerivative j (coordinateTestDerivative i φ) :=
  derivative_commute _ _ φ

theorem pairing_coordinate_second_cross (i j : Fin n) (φ : SmoothTest Ω) :
    pairing (coordinateTestDerivative i (coordinateTestDerivative i φ))
      (coordinateTestDerivative j (coordinateTestDerivative j φ)) =
    pairing (coordinateTestDerivative i (coordinateTestDerivative j φ))
      (coordinateTestDerivative i (coordinateTestDerivative j φ)) := by
  have hi := pairing_derivative (EuclideanSpace.basisFun (Fin n) ℝ i)
    (coordinateTestDerivative i φ) (coordinateTestDerivative j (coordinateTestDerivative j φ))
  have hj := pairing_derivative (EuclideanSpace.basisFun (Fin n) ℝ j)
    (coordinateTestDerivative i φ) (coordinateTestDerivative i (coordinateTestDerivative j φ))
  change pairing (coordinateTestDerivative i φ)
    (coordinateTestDerivative i (coordinateTestDerivative j (coordinateTestDerivative j φ))) =
    -pairing (coordinateTestDerivative i (coordinateTestDerivative i φ))
      (coordinateTestDerivative j (coordinateTestDerivative j φ)) at hi
  change pairing (coordinateTestDerivative i φ)
    (coordinateTestDerivative j (coordinateTestDerivative i (coordinateTestDerivative j φ))) =
    -pairing (coordinateTestDerivative j (coordinateTestDerivative i φ))
      (coordinateTestDerivative i (coordinateTestDerivative j φ)) at hj
  rw [coordinateTestDerivative_apply_commute i j (coordinateTestDerivative j φ)] at hi
  rw [coordinateTestDerivative_apply_commute j i φ] at hj
  linarith

theorem pairing_coordinate_second_nonneg (i j : Fin n) (φ : SmoothTest Ω) :
    0 ≤ pairing (coordinateTestDerivative i (coordinateTestDerivative i φ))
      (coordinateTestDerivative j (coordinateTestDerivative j φ)) := by
  rw [pairing_coordinate_second_cross]
  exact pairing_self_nonneg _

def positiveFlatLaplacian (h : ℝ) (I : Finset (Fin n)) :
    SmoothTest Ω →ₗ[ℝ] SmoothTest Ω :=
  (-h ^ 2) • ∑ i ∈ I, (coordinateTestDerivative i).comp (coordinateTestDerivative i)

theorem positiveFlatLaplacian_apply (h : ℝ) (I : Finset (Fin n)) (φ : SmoothTest Ω) :
    positiveFlatLaplacian h I φ =
      (-h ^ 2) • ∑ i ∈ I, coordinateTestDerivative i (coordinateTestDerivative i φ) := by
  simp only [positiveFlatLaplacian, LinearMap.smul_apply, LinearMap.sum_apply,
    LinearMap.comp_apply]

theorem pairing_positiveFlat_cross (h : ℝ) (I J : Finset (Fin n)) (φ : SmoothTest Ω) :
    pairing (positiveFlatLaplacian h I φ) (positiveFlatLaplacian h J φ) =
      h ^ 4 * ∑ i ∈ I, ∑ j ∈ J,
        pairing (coordinateTestDerivative i (coordinateTestDerivative j φ))
          (coordinateTestDerivative i (coordinateTestDerivative j φ)) := by
  rw [positiveFlatLaplacian_apply, positiveFlatLaplacian_apply,
    pairing_smul_left, pairing_smul_right, pairing_sum_left]
  simp only [pairing_sum_right]
  have heq : (∑ i ∈ I, ∑ j ∈ J,
      pairing (coordinateTestDerivative i (coordinateTestDerivative i φ))
        (coordinateTestDerivative j (coordinateTestDerivative j φ))) =
      ∑ i ∈ I, ∑ j ∈ J,
        pairing (coordinateTestDerivative i (coordinateTestDerivative j φ))
          (coordinateTestDerivative i (coordinateTestDerivative j φ)) := by
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    exact pairing_coordinate_second_cross i j φ
  rw [heq]
  ring

theorem pairing_positiveFlat_cross_nonneg (h : ℝ) (I J : Finset (Fin n))
    (φ : SmoothTest Ω) :
    0 ≤ pairing (positiveFlatLaplacian h I φ) (positiveFlatLaplacian h J φ) := by
  rw [pairing_positiveFlat_cross]
  apply mul_nonneg (by positivity)
  exact Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj => pairing_self_nonneg _

theorem positiveFlatLaplacian_mixed_norm_le (h : ℝ) (I : Finset (Fin n))
    (i j : Fin n) (hi : i ∈ I) (hj : j ∈ I) (φ : SmoothTest Ω) :
    ‖toL2 (h ^ 2 • coordinateTestDerivative i (coordinateTestDerivative j φ))‖ ≤
      ‖toL2 (positiveFlatLaplacian h I φ)‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [toL2_norm_sq, toL2_norm_sq, pairing_positiveFlat_cross,
    pairing_smul_left, pairing_smul_right]
  have hinner : pairing (coordinateTestDerivative i (coordinateTestDerivative j φ))
      (coordinateTestDerivative i (coordinateTestDerivative j φ)) ≤
      ∑ b ∈ I, pairing (coordinateTestDerivative i (coordinateTestDerivative b φ))
        (coordinateTestDerivative i (coordinateTestDerivative b φ)) :=
    Finset.single_le_sum (f := fun b => pairing (coordinateTestDerivative i (coordinateTestDerivative b φ))
      (coordinateTestDerivative i (coordinateTestDerivative b φ)))
      (fun b hb => pairing_self_nonneg _) hj
  have houter : (∑ b ∈ I, pairing (coordinateTestDerivative i (coordinateTestDerivative b φ))
        (coordinateTestDerivative i (coordinateTestDerivative b φ))) ≤
      ∑ a ∈ I, ∑ b ∈ I,
        pairing (coordinateTestDerivative a (coordinateTestDerivative b φ))
          (coordinateTestDerivative a (coordinateTestDerivative b φ)) :=
    Finset.single_le_sum
      (f := fun a => ∑ b ∈ I,
        pairing (coordinateTestDerivative a (coordinateTestDerivative b φ))
          (coordinateTestDerivative a (coordinateTestDerivative b φ)))
      (fun a ha => Finset.sum_nonneg fun b hb => pairing_self_nonneg _) hi
  calc
    _ = h ^ 4 * pairing (coordinateTestDerivative i (coordinateTestDerivative j φ))
      (coordinateTestDerivative i (coordinateTestDerivative j φ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hinner.trans houter) (by positivity)

theorem positiveFlatLaplacian_symmetric (h : ℝ) (I : Finset (Fin n))
    (φ ψ : SmoothTest Ω) :
    pairing (positiveFlatLaplacian h I φ) ψ =
      pairing φ (positiveFlatLaplacian h I ψ) := by
  rw [positiveFlatLaplacian_apply, positiveFlatLaplacian_apply,
    pairing_smul_left, pairing_smul_right, pairing_sum_left, pairing_sum_right]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  exact pairing_derivative_twice (EuclideanSpace.basisFun (Fin n) ℝ i) φ ψ


end

end WeightedCalderon.CompactTest
