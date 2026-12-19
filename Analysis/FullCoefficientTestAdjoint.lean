module

public import NativeFullLinearOperator
public import C1RelativeGradientAdjoint

/-! The genuine unscaled second-order compact-test adjoint and its uniqueness. -/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CompactTest

open WeightedCalderon.WeakProblem WeightedCalderon.Profile
open scoped ContDiff Distributions

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Space n)}

theorem pairing_sub_right_full (ξ φ ψ : SmoothTest Ω) :
    pairing ξ (φ - ψ) = pairing ξ φ - pairing ξ ψ := by
  rw [pairing_symm, pairing_sub_left, pairing_symm φ ξ, pairing_symm ψ ξ]
def fullCoefficientTestAdjoint (h : ℝ)
    (F : FullLinearCoefficientIndex n → Space n → ℝ)
    (hF : ∀ t, ContDiff ℝ ∞ (F t)) : Module.End ℝ (SmoothTest Ω) :=
  h ^ 2 • (∑ i : Fin n, ∑ j : Fin n,
    (coordinateTestDerivative j).comp ((coordinateTestDerivative i).comp
      (multiplier (F (.inr (.inr (i,j)))) (hF _)))) -
    h • (∑ i : Fin n, (coordinateTestDerivative i).comp
      (multiplier (F (.inr (.inl i))) (hF _))) +
    multiplier (F (.inl ())) (hF _)

set_option maxHeartbeats 1000000 in
theorem fullCoefficientTest_formalAdjoint (h : ℝ)
    (F : FullLinearCoefficientIndex n → Space n → ℝ)
    (hF : ∀ t, ContDiff ℝ ∞ (F t)) (ξ φ : SmoothTest Ω) :
    pairing (secondOrderTestOperator h (F (.inl ())) (hF _)
      (fun i => F (.inr (.inl i))) (fun i => hF _)
      (fun i j => F (.inr (.inr (i,j)))) (fun i j => hF _) ξ) φ =
        pairing ξ (fullCoefficientTestAdjoint h F hF φ) := by
  have hfirst (i : Fin n) : pairing (multiplier (F (.inr (.inl i))) (hF _) (h • coordinateTestDerivative i ξ)) φ =
      -h * pairing ξ (coordinateTestDerivative i (multiplier (F (.inr (.inl i))) (hF _) φ)) := by
    rw [pairing_multiplier, pairing_smul_left]
    simp only [coordinateTestDerivative_apply]
    rw [pairing_derivative]
    ring
  have hsecond (i j : Fin n) : pairing (multiplier (F (.inr (.inr (i,j)))) (hF _)
      (h ^ 2 • coordinateTestDerivative i (coordinateTestDerivative j ξ))) φ =
        h ^ 2 * pairing ξ (coordinateTestDerivative j (coordinateTestDerivative i
          (multiplier (F (.inr (.inr (i,j)))) (hF _) φ))) := by
    rw [pairing_multiplier, pairing_smul_left]
    simp only [coordinateTestDerivative_apply]
    rw [pairing_derivative, pairing_derivative]
    ring
  simp only [secondOrderTestOperator_apply, fullCoefficientTestAdjoint,
    LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply,
    pairing_add_left, pairing_add_right, pairing_sub_right_full, pairing_smul_right, pairing_sum_left, pairing_sum_right]
  simp_rw [hfirst, hsecond, pairing_multiplier]
  simp only [← Finset.mul_sum]
  ring

set_option maxHeartbeats 1000000 in
theorem fullCoefficientTestAdjoint_eq_any (h : ℝ)
    (F : FullLinearCoefficientIndex n → Space n → ℝ)
    (hF : ∀ t, ContDiff ℝ ∞ (F t))
    (T Pstar : Module.End ℝ (SmoothTest Ω))
    (hT : ∀ ξ : SmoothTest Ω, ∀ x ∈ Ω,
      secondOrderTestOperator h (F (.inl ())) (hF _)
        (fun i => F (.inr (.inl i))) (fun i => hF _)
        (fun i j => F (.inr (.inr (i,j)))) (fun i j => hF _) ξ x = T ξ x)
    (hPstar : ∀ ξ φ : SmoothTest Ω, pairing (T ξ) φ = pairing ξ (Pstar φ))
    (φ : SmoothTest Ω) : fullCoefficientTestAdjoint h F hF φ = Pstar φ := by
  apply test_pairing_nondegenerate
  intro ξ
  rw [← hPstar ξ φ, ← fullCoefficientTest_formalAdjoint h F hF ξ φ]
  have heq : secondOrderTestOperator h (F (.inl ())) (hF _)
      (fun i => F (.inr (.inl i))) (fun i => hF _)
      (fun i j => F (.inr (.inr (i,j)))) (fun i j => hF _) ξ = T ξ :=
    test_eq_of_eqOn_domain _ _ (hT ξ)
  rw [heq]


end WeightedCalderon.CompactTest
