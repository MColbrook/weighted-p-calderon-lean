module

public import DiagonalModelDivergence
public import PerturbedModel

/-! Explicit ellipticity bounds for the actual small matrix perturbation. -/

@[expose] public section

namespace WeightedCalderon.CompactTest

open WeightedCalderon.WeakProblem
open scoped ContDiff Distributions

noncomputable section

variable {n : ℕ}

theorem finite_matrix_quadratic_abs_bound
    (E : Fin n → Fin n → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hE : ∀ i j, |E i j| ≤ C) (ξ : Fin n → ℝ) :
    |∑ i, ∑ j, E i j * ξ j * ξ i| ≤
      (n : ℝ) * C * ∑ i, ξ i ^ 2 := by
  have he (i j : Fin n) :
      |E i j * ξ j * ξ i| ≤ C * ((ξ i ^ 2 + ξ j ^ 2) / 2) := by
    have hy : |ξ j| * |ξ i| ≤ (ξ i ^ 2 + ξ j ^ 2) / 2 := by
      nlinarith [sq_nonneg (|ξ i| - |ξ j|), sq_abs (ξ i), sq_abs (ξ j)]
    calc
      _ = |E i j| * (|ξ j| * |ξ i|) := by rw [abs_mul, abs_mul]; ring
      _ ≤ C * (|ξ j| * |ξ i|) :=
        mul_le_mul_of_nonneg_right (hE i j) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      _ ≤ _ := mul_le_mul_of_nonneg_left hy hC
  calc
    _ ≤ ∑ i, |∑ j, E i j * ξ j * ξ i| := by
      simpa only [Real.norm_eq_abs] using norm_sum_le Finset.univ
        (fun i => ∑ j, E i j * ξ j * ξ i)
    _ ≤ ∑ i, ∑ j, |E i j * ξ j * ξ i| := by
      apply Finset.sum_le_sum
      intro i hi
      simpa only [Real.norm_eq_abs] using norm_sum_le Finset.univ
        (fun j => E i j * ξ j * ξ i)
    _ ≤ ∑ i, ∑ j, C * ((ξ i ^ 2 + ξ j ^ 2) / 2) :=
      Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => he i j
    _ = _ := by
      simp only [add_div, mul_add, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum, ← Finset.sum_div]
      ring

theorem finite_matrix_perturbation_lower
    (A E : Fin n → Fin n → ℝ) (κ C h : ℝ) (hC : 0 ≤ C) (hh : 0 ≤ h)
    (hA : ∀ ξ : Fin n → ℝ,
      κ * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, A i j * ξ j * ξ i)
    (hE : ∀ i j, |E i j| ≤ C) (hsmall : h * n * C ≤ κ / 2)
    (ξ : Fin n → ℝ) :
    (κ / 2) * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, (A i j + h * E i j) * ξ j * ξ i := by
  have habs := finite_matrix_quadratic_abs_bound E C hC hE ξ
  have helower := mul_le_mul_of_nonneg_left (abs_le.mp habs).1 hh
  have hsum : 0 ≤ ∑ i : Fin n, ξ i ^ 2 :=
    Finset.sum_nonneg (fun i hi => sq_nonneg (ξ i))
  have hbudget := mul_le_mul_of_nonneg_right hsmall hsum
  have heq : (∑ i, ∑ j, (A i j + h * E i j) * ξ j * ξ i) =
      (∑ i, ∑ j, A i j * ξ j * ξ i) + h * (∑ i, ∑ j, E i j * ξ j * ξ i) := by
    simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [heq]
  have hbase := hA ξ
  nlinarith only [hbase, helower, hbudget]

theorem diagonalModelMatrix_lower (h : ℝ) (a b : Fin n)
    (k : ℝ → ℝ) (κ : ℝ) (hκ1 : κ ≤ 1) (hlower : ∀ s, κ ≤ k s)
    (x : Space n) (ξ : Fin n → ℝ) :
    κ * ∑ i, ξ i ^ 2 ≤
      ∑ i, ∑ j, diagonalModelMatrix h a b k i j x * ξ j * ξ i := by
  classical
  have hform : (∑ i, ∑ j, diagonalModelMatrix h a b k i j x * ξ j * ξ i) =
      ∑ i, (if i = a ∨ i = b then 1 else fastCoefficient k h b x) * ξ i ^ 2 := by
    apply Finset.sum_congr rfl
    intro i hi
    simp [diagonalModelMatrix, ite_mul, pow_two, mul_assoc]
  rw [hform, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  split_ifs
  · exact hκ1
  · exact hlower _

theorem perturbed_diagonal_matrix_lower (h : ℝ) (a b : Fin n)
    (k : ℝ → ℝ) (κ C : ℝ) (hκ1 : κ ≤ 1) (hlower : ∀ s, κ ≤ k s)
    (E : Fin n → Fin n → Space n → ℝ) (hC : 0 ≤ C) (hh : 0 ≤ h)
    (x : Space n) (hE : ∀ i j, |E i j x| ≤ C) (hsmall : h * n * C ≤ κ / 2)
    (ξ : Fin n → ℝ) :
    (κ / 2) * ∑ i, ξ i ^ 2 ≤
      ∑ i, ∑ j, (diagonalModelMatrix h a b k i j x + h * E i j x) * ξ j * ξ i :=
  finite_matrix_perturbation_lower _ _ κ C h hC hh
    (diagonalModelMatrix_lower h a b k κ hκ1 hlower x) hE hsmall ξ


end

end WeightedCalderon.CompactTest
