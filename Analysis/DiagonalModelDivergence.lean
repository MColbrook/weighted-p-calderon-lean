module

public import ModelOperators
public import WeightedDivergenceExpansion

/-! The actual shifted diagonal divergence is exactly the source product model. -/

@[expose] public section

namespace WeightedCalderon.CompactTest

open MeasureTheory Set
open WeightedCalderon.WeakProblem
open scoped ContDiff Distributions InnerProductSpace

noncomputable section

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Space n)}

def diagonalModelMatrix (h : ℝ) (a b : Fin n) (k : ℝ → ℝ) (i j : Fin n) : Space n → ℝ := by
  classical
  exact fun x => if i = j then (if i = a ∨ i = b then 1 else fastCoefficient k h b x) else 0

theorem diagonalModelMatrix_contDiff (h : ℝ) (a b : Fin n) (k : ℝ → ℝ)
    (hk : ContDiff ℝ ∞ k) (i j : Fin n) : ContDiff ℝ ∞ (diagonalModelMatrix h a b k i j) := by
  classical
  by_cases hij : i = j
  · subst j
    by_cases hi : i = a ∨ i = b
    · convert! (contDiff_const : ContDiff ℝ ∞ (fun _ : Space n => (1 : ℝ))) using 1
      funext x
      simp [diagonalModelMatrix, hi]
    · convert! fastCoefficient_contDiff k hk h b using 1
      funext x
      simp [diagonalModelMatrix, hi]
  · convert! (contDiff_const : ContDiff ℝ ∞ (fun _ : Space n => (0 : ℝ))) using 1
    funext x
    simp [diagonalModelMatrix, hij]

def modelLeftDrift (p : ℝ) (a i : Fin n) : Space n → ℝ := by
  classical
  exact fun _ => if i = a then p - 1 else 0

theorem modelLeftDrift_contDiff (p : ℝ) (a i : Fin n) : ContDiff ℝ ∞ (modelLeftDrift p a i) :=
  contDiff_const

theorem diagonalModelMatrix_scaled_divergence_zero (h : ℝ) (a b : Fin n) (k : ℝ → ℝ)
    (hk : ContDiff ℝ ∞ k) (i j : Fin n) (x : Space n) :
    scaledCoefficientDerivative h i (diagonalModelMatrix h a b k i j) x = 0 := by
  classical
  by_cases hij : i = j
  · subst j
    by_cases hi : i = a ∨ i = b
    · have heq : diagonalModelMatrix h a b k i i = fun _ => (1 : ℝ) := by
        funext x
        simp [diagonalModelMatrix, hi]
      simp [heq, scaledCoefficientDerivative]
    · have heq : diagonalModelMatrix h a b k i i = fastCoefficient k h b := by
        funext x
        simp [diagonalModelMatrix, hi]
      rw [heq]
      unfold scaledCoefficientDerivative
      rw [fastCoefficient_direction_zero k hk h b i (fun he => hi (Or.inr he)) x, mul_zero]
  · have heq : diagonalModelMatrix h a b k i j = fun _ => (0 : ℝ) := by
      funext x
      simp [diagonalModelMatrix, hij]
    simp [heq, scaledCoefficientDerivative]

theorem diagonalModel_firstCoefficient (p h : ℝ) (a b : Fin n) (k : ℝ → ℝ)
    (hk : ContDiff ℝ ∞ k) (i j : Fin n) (x : Space n) :
    divergenceFirstCoefficient h (modelLeftDrift p a) (diagonalModelMatrix h a b k) i j x =
      if i = a ∧ j = a then p - 1 else 0 := by
  classical
  unfold divergenceFirstCoefficient
  rw [diagonalModelMatrix_scaled_divergence_zero h a b k hk i j x]
  by_cases hi : i = a
  · subst i
    by_cases hj : j = a
    · subst j
      simp [modelLeftDrift, diagonalModelMatrix]
    · simp [modelLeftDrift, diagonalModelMatrix, hj, Ne.symm hj]
  · simp [modelLeftDrift, hi]

theorem sum_eq_axial_fast_transverse {M : Type*} [AddCommMonoid M]
    (a b : Fin n) (hab : a ≠ b) (f : Fin n → M) :
    (∑ i, f i) = f a + f b + ∑ i ∈ transverseIndices a b, f i := by
  classical
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ a)]
  rw [← Finset.add_sum_erase (Finset.univ.erase a) f
    (Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_univ b⟩)]
  simp only [transverseIndices]
  abel

theorem shiftedDiagonalModel_eq_productModel (p h : ℝ) (a b : Fin n) (hab : a ≠ b)
    (k : ℝ → ℝ) (hk : ContDiff ℝ ∞ k) :
    shiftedWeightedDivergenceTest (Ω := Ω) h a (modelLeftDrift p a) (modelLeftDrift_contDiff p a)
      (diagonalModelMatrix h a b k) (diagonalModelMatrix_contDiff h a b k hk) =
      productModelForward p h a b k hk := by
  classical
  apply LinearMap.ext
  intro φ
  rw [shiftedWeightedDivergenceTest_expand, productModelForward_apply]
  ext x
  simp only [FunLike.coe_sum, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    Finset.sum_apply, smul_eq_mul, multiplier_apply]
  simp only [diagonalModel_firstCoefficient p h a b k hk]
  have hsecond : (∑ i, ∑ j, diagonalModelMatrix h a b k i j x *
        (h ^ 2 * coordinateTestDerivative i (coordinateTestDerivative j φ) x)) =
      h ^ 2 * coordinateTestDerivative a (coordinateTestDerivative a φ) x +
      h ^ 2 * coordinateTestDerivative b (coordinateTestDerivative b φ) x +
      h ^ 2 * ∑ i ∈ transverseIndices a b,
        fastCoefficient k h b x * coordinateTestDerivative i (coordinateTestDerivative i φ) x := by
    simp only [diagonalModelMatrix, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [sum_eq_axial_fast_transverse a b hab]
    simp only [ite_mul, one_mul]
    have heq : (∑ i ∈ transverseIndices a b,
        (if i = a ∨ i = b then 1 else fastCoefficient k h b x) *
          (h ^ 2 * coordinateTestDerivative i (coordinateTestDerivative i φ) x)) =
        h ^ 2 * ∑ i ∈ transverseIndices a b,
          fastCoefficient k h b x * coordinateTestDerivative i (coordinateTestDerivative i φ) x := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have hia : i ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      have hib : i ≠ b := (Finset.mem_erase.mp hi).1
      simp only [hia, hib, or_self, ite_false]
      ring
    simp only [ite_mul, one_mul] at heq
    rw [heq]
    simp
  simp only [Finset.sum_add_distrib, Finset.sum_mul, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, and_iff_right_iff_imp]
  rw [hsecond]
  simp [diagonalModelMatrix, modelLeftDrift, ite_and]
  simp only [transverseDiffusion, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, LinearMap.sum_apply, weightedSecond, fastMultiplier,
    FunLike.coe_add, FunLike.coe_smul, FunLike.coe_sum, Pi.add_apply, Pi.smul_apply,
    Finset.sum_apply, multiplier_apply, smul_eq_mul]
  simp only [coordinateTestDerivative_apply, EuclideanSpace.basisFun_apply]
  ring

end

end WeightedCalderon.CompactTest
