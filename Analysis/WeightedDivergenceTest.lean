module

public import SecondOrderAdjointBound

/-!
# Actual shifted weighted divergence on compact tests

The operator is formed from the literal first derivatives and smooth
multipliers. The expansion is proved using the actual Leibniz rule.
-/

@[expose] public section

namespace WeightedCalderon.CompactTest

open MeasureTheory Set
open WeightedCalderon.WeakProblem
open scoped ContDiff Distributions InnerProductSpace

noncomputable section

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Space n)}

def shiftedWeightedDivergenceTest (h : ℝ) (a : Fin n)
    (l : Fin n → Space n → ℝ) (hl : ∀ i, ContDiff ℝ ∞ (l i))
    (A : Fin n → Fin n → Space n → ℝ) (hA : ∀ i j, ContDiff ℝ ∞ (A i j)) :
    Module.End ℝ (SmoothTest Ω) := by
  classical
  exact ∑ i, (h • coordinateTestDerivative i + multiplier (l i) (hl i)).comp
    (∑ j, (multiplier (A i j) (hA i j)).comp
      (h • coordinateTestDerivative j + (if j = a then (1 : ℝ) else 0) • LinearMap.id))

def divergenceFirstCoefficient (h : ℝ)
    (l : Fin n → Space n → ℝ) (A : Fin n → Fin n → Space n → ℝ) (i j : Fin n) :
    Space n → ℝ :=
  fun x => scaledCoefficientDerivative h i (A i j) x + l i x * A i j x

theorem divergenceFirstCoefficient_contDiff (h : ℝ)
    (l : Fin n → Space n → ℝ) (hl : ∀ i, ContDiff ℝ ∞ (l i))
    (A : Fin n → Fin n → Space n → ℝ) (hA : ∀ i j, ContDiff ℝ ∞ (A i j)) (i j : Fin n) :
    ContDiff ℝ ∞ (divergenceFirstCoefficient h l A i j) :=
  (scaledCoefficientDerivative_contDiff h i _ (hA i j)).add ((hl i).mul (hA i j))

theorem shiftedWeightedDivergenceTest_pair_expand (h : ℝ) (a i j : Fin n)
    (l : Fin n → Space n → ℝ) (hl : ∀ i, ContDiff ℝ ∞ (l i))
    (A : Fin n → Fin n → Space n → ℝ) (hA : ∀ i j, ContDiff ℝ ∞ (A i j))
    (φ : SmoothTest Ω) :
    ((h • coordinateTestDerivative i + multiplier (l i) (hl i)) : Module.End ℝ (SmoothTest Ω))
      (multiplier (A i j) (hA i j)
        (((h • coordinateTestDerivative j + (if j = a then (1 : ℝ) else 0) • LinearMap.id) :
          Module.End ℝ (SmoothTest Ω)) φ)) =
      multiplier (A i j) (hA i j)
        (h ^ 2 • coordinateTestDerivative i (coordinateTestDerivative j φ)) +
      multiplier (divergenceFirstCoefficient h l A i j)
        (divergenceFirstCoefficient_contDiff h l hl A hA i j) (h • coordinateTestDerivative j φ) +
      (if j = a then (1 : ℝ) else 0) •
        (multiplier (A i j) (hA i j) (h • coordinateTestDerivative i φ) +
        multiplier (divergenceFirstCoefficient h l A i j)
          (divergenceFirstCoefficient_contDiff h l hl A hA i j) φ) := by
  classical
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply]
  rw [scaled_derivative_multiplier]
  simp only [map_add, map_smul]
  ext x
  change (h * (scaledCoefficientDerivative h i (A i j) x * coordinateTestDerivative j φ x) +
      (if j = a then (1 : ℝ) else 0) * (scaledCoefficientDerivative h i (A i j) x * φ x) +
      h * (h * (A i j x * coordinateTestDerivative i (coordinateTestDerivative j φ) x) +
        (if j = a then (1 : ℝ) else 0) * (A i j x * coordinateTestDerivative i φ x))) +
      (h * (l i x * (A i j x * coordinateTestDerivative j φ x)) +
        (if j = a then (1 : ℝ) else 0) * (l i x * (A i j x * φ x))) =
    h ^ 2 * (A i j x * coordinateTestDerivative i (coordinateTestDerivative j φ) x) +
      h * ((scaledCoefficientDerivative h i (A i j) x + l i x * A i j x) * coordinateTestDerivative j φ x) +
      (if j = a then (1 : ℝ) else 0) * (h * (A i j x * coordinateTestDerivative i φ x) +
        (scaledCoefficientDerivative h i (A i j) x + l i x * A i j x) * φ x)
  ring

theorem shiftedWeightedDivergenceTest_expand (h : ℝ) (a : Fin n)
    (l : Fin n → Space n → ℝ) (hl : ∀ i, ContDiff ℝ ∞ (l i))
    (A : Fin n → Fin n → Space n → ℝ) (hA : ∀ i j, ContDiff ℝ ∞ (A i j))
    (φ : SmoothTest Ω) :
    shiftedWeightedDivergenceTest h a l hl A hA φ =
      ∑ i, ∑ j,
        (multiplier (A i j) (hA i j)
          (h ^ 2 • coordinateTestDerivative i (coordinateTestDerivative j φ)) +
        multiplier (divergenceFirstCoefficient h l A i j)
          (divergenceFirstCoefficient_contDiff h l hl A hA i j) (h • coordinateTestDerivative j φ) +
        (if j = a then (1 : ℝ) else 0) •
          (multiplier (A i j) (hA i j) (h • coordinateTestDerivative i φ) +
          multiplier (divergenceFirstCoefficient h l A i j)
            (divergenceFirstCoefficient_contDiff h l hl A hA i j) φ)) := by
  classical
  simp only [shiftedWeightedDivergenceTest, LinearMap.sum_apply, LinearMap.comp_apply, map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  exact shiftedWeightedDivergenceTest_pair_expand h a i j l hl A hA φ

end

end WeightedCalderon.CompactTest
