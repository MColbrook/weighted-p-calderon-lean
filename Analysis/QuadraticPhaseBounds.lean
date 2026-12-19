module

public import QuadraticPhase
public import SecondOrderAdjointBound

/-!
# Uniform bounds for the actual scaled quadratic conjugation shifts

The shift h dψ has size at most L when hK≤1 on |x_a|≤L.
Its scaled derivative has size at most one when also h≤1.
These bounds are independent of K, as required before selecting K in
the perturbation absorption argument.
-/

@[expose] public section

namespace WeightedCalderon.CompactTest

open WeightedCalderon.WeakProblem WeightedCalderon.Profile
open scoped ContDiff Distributions

noncomputable section

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Space n)}

theorem quadratic_scaled_phase_derivative (h K : ℝ) (a i : Fin n) :
    scaledCoefficientDerivative h i (quadraticPhase K a) =
      if i = a then (fun x => (-h * K) * waveCoordinate a x) else 0 := by
  by_cases hi : i = a
  · subst i
    rw [if_pos rfl]
    ext x
    simp only [scaledCoefficientDerivative, quadraticPhase_direction_axial]
    ring
  · rw [if_neg hi]
    ext x
    simp only [scaledCoefficientDerivative, Pi.zero_apply,
      quadraticPhase_direction_other K a i hi, mul_zero]

theorem scaledCoefficientDerivative_coordinate (h c : ℝ) (a j : Fin n)
    (x : Space n) :
    scaledCoefficientDerivative h j (fun y => c * waveCoordinate a y) x =
      if j = a then h * c else 0 := by
  unfold scaledCoefficientDerivative
  rw [((waveCoordinate a).hasFDerivAt (x := x)).const_mul c |>.fderiv]
  by_cases hj : j = a
  · subst j
    simp [waveCoordinate_apply, EuclideanSpace.basisFun_apply]
  · simp [waveCoordinate_apply, EuclideanSpace.basisFun_apply, hj, Ne.symm hj]

theorem quadratic_scaled_phase_derivative_twice (h K : ℝ) (a i j : Fin n)
    (x : Space n) :
    scaledCoefficientDerivative h j (scaledCoefficientDerivative h i (quadraticPhase K a)) x =
      if i = a ∧ j = a then -h ^ 2 * K else 0 := by
  rw [quadratic_scaled_phase_derivative]
  by_cases hi : i = a
  · rw [if_pos hi, scaledCoefficientDerivative_coordinate]
    by_cases hj : j = a
    · simp [hi, hj]
      <;> ring
    · simp [hi, hj]
  · simp [hi, scaledCoefficientDerivative]

theorem quadratic_scaled_phase_bound (h K L : ℝ) (hh : 0 ≤ h) (hK : 0 ≤ K)
    (hsmall : h * K ≤ 1) (hL : 0 ≤ L) (a i : Fin n)
    (hslab : ∀ x ∈ Ω, |x a| ≤ L) :
    ∀ x ∈ Ω, |scaledCoefficientDerivative h i (quadraticPhase K a) x| ≤ L := by
  intro x hx
  rw [quadratic_scaled_phase_derivative]
  by_cases hi : i = a
  · rw [if_pos hi]
    rw [waveCoordinate_apply]
    calc
      _ = (h * K) * |x a| := by
        rw [abs_mul, show -h * K = -(h * K) by ring, abs_neg,
          abs_of_nonneg (mul_nonneg hh hK)]
      _ ≤ 1 * L := mul_le_mul hsmall (hslab x hx) (abs_nonneg _) (by positivity)
      _ = L := one_mul L
  · simp only [if_neg hi, Pi.zero_apply, abs_zero]
    exact hL

theorem quadratic_scaled_phase_derivative_bound (h K : ℝ)
    (hh : 0 ≤ h) (hh1 : h ≤ 1) (hK : 0 ≤ K) (hsmall : h * K ≤ 1)
    (a i j : Fin n) (x : Space n) :
    |scaledCoefficientDerivative h j (scaledCoefficientDerivative h i (quadraticPhase K a)) x|
      ≤ 1 := by
  rw [quadratic_scaled_phase_derivative_twice]
  split_ifs
  · have hb : h ^ 2 * K ≤ 1 := by
      calc
        _ = h * (h * K) := by ring
        _ ≤ 1 * 1 := mul_le_mul hh1 hsmall (mul_nonneg hh hK) zero_le_one
        _ = 1 := one_mul 1
    rw [show -h ^ 2 * K = -(h ^ 2 * K) by ring, abs_neg,
      abs_of_nonneg (mul_nonneg (sq_nonneg h) hK)]
    exact hb
  · norm_num


end

end WeightedCalderon.CompactTest
