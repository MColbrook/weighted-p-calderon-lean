module

public import ExtendedLinearTestOperator
public import TestJetAlgebra

/-!
# The actual full source operator in the native finite-word calculus

The coordinate derivatives on the genuine compact tests agree with the
PDEAtlas partial derivatives. Thus the literal global coefficient operator
is exactly the finite-word operator used by the higher-order commutator.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.Profile

open Set
open WeightedCalderon.WeakProblem WeightedCalderon.CompactTest WeightedCalderon.Friedrichs
open scoped ContDiff Distributions Sobolev

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Space n)}

def fullLinearDerivativeWord : FullLinearCoefficientIndex n → List (Fin n)
  | .inl _ => []
  | .inr (.inl j) => [j]
  | .inr (.inr (i,j)) => [i,j]

theorem fullLinearDerivativeWord_length (t : FullLinearCoefficientIndex n) :
    (fullLinearDerivativeWord t).length ≤ 2 := by
  rcases t with u | (j | ij) <;> simp [fullLinearDerivativeWord]

def asNativeFullTest (φ : SmoothTest Ω) : NativeTest n :=
  ⟨(φ : Space n → ℝ), φ.contDiff, φ.hasCompactSupport, by simp⟩

theorem coordinateTestDerivative_eq_atlas (i : Fin n) (φ : SmoothTest Ω) :
    (coordinateTestDerivative i φ : Space n → ℝ) = PDE.partialDeriv i (φ : Space n → ℝ) := by
  funext x
  simp only [coordinateTestDerivative_apply, derivative_apply, PDE.partialDeriv, EuclideanSpace.basisFun_apply]

set_option maxHeartbeats 1000000 in
theorem secondOrderTestOperator_apply_atlas (h : ℝ)
    (f0 : Space n → ℝ) (hf0 : ContDiff ℝ ∞ f0)
    (f1 : Fin n → Space n → ℝ) (hf1 : ∀ i, ContDiff ℝ ∞ (f1 i))
    (f2 : Fin n → Fin n → Space n → ℝ) (hf2 : ∀ i j, ContDiff ℝ ∞ (f2 i j))
    (φ : SmoothTest Ω) (x : Space n) :
    secondOrderTestOperator h f0 hf0 f1 hf1 f2 hf2 φ x =
      f0 x * φ x + (∑ i : Fin n, h * f1 i x * PDE.partialDeriv i (φ : Space n → ℝ) x) +
        ∑ i : Fin n, ∑ j : Fin n,
          h ^ 2 * f2 i j x * PDE.partialDeriv i (PDE.partialDeriv j (φ : Space n → ℝ)) x := by
  classical
  have h1 (i) : coordinateTestDerivative i φ x = PDE.partialDeriv i (φ : Space n → ℝ) x :=
    congrFun (coordinateTestDerivative_eq_atlas i φ) x
  have h2 (i j) : coordinateTestDerivative i (coordinateTestDerivative j φ) x =
      PDE.partialDeriv i (PDE.partialDeriv j (φ : Space n → ℝ)) x := by
    rw [coordinateTestDerivative_eq_atlas]
    rw [coordinateTestDerivative_eq_atlas]
  simp only [secondOrderTestOperator_apply, FunLike.coe_add, FunLike.coe_sum,
    FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, multiplier_apply, smul_eq_mul]
  simp_rw [h1, h2]
  simp only [mul_assoc, mul_left_comm, mul_comm]

set_option maxHeartbeats 1000000 in
theorem secondOrderTestOperator_eq_nativeWord (h : ℝ)
    (F : FullLinearCoefficientIndex n → Space n → ℝ)
    (hF : ∀ t, ContDiff ℝ ∞ (F t)) (φ : SmoothTest Ω) (x : Space n) :
    secondOrderTestOperator h (F (.inl ())) (hF _)
      (fun i => F (.inr (.inl i))) (fun i => hF _)
      (fun i j => F (.inr (.inr (i,j)))) (fun i j => hF _) φ x =
        nativeWordOperatorLinear h F (fun t => (hF t).of_le (by exact_mod_cast le_top))
          fullLinearDerivativeWord (asNativeFullTest φ) x := by
  rw [secondOrderTestOperator_apply_atlas, nativeWordOperatorLinear_apply]
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_prod_type,
    fullLinearDerivativeWord, List.length_nil, List.length_cons, Nat.zero_add,
    Nat.reduceAdd, pow_zero, pow_one, one_mul, PDE.iteratedPartialDeriv, asNativeFullTest]
  ring

def extendedFullLinearNativeOperator (a b : Fin n) (p h : ℝ)
    (E : Fin n → Fin n → (Space n × ℝ) × ℝ → ℝ)
    (G : Fin n → (Space n × ℝ) × ℝ → ℝ)
    (hE : ∀ i j, ContDiff ℝ ∞ (E i j)) (hG : ∀ i, ContDiff ℝ ∞ (G i))
    (χ : Space n → ℝ) (hχ : ContDiff ℝ ∞ χ) : NativeTest n →ₗ[ℝ] NativeTest n :=
  nativeWordOperatorLinear h (extendedFullLinearCoefficient a b p E G χ h)
    (fun t => (extendedFullLinearCoefficient_contDiff a b p E G hE hG χ hχ h t).of_le
      (by exact_mod_cast le_top)) fullLinearDerivativeWord

theorem extendedFullLinearNativeOperator_eq (a b : Fin n) (p h : ℝ)
    (E : Fin n → Fin n → (Space n × ℝ) × ℝ → ℝ)
    (G : Fin n → (Space n × ℝ) × ℝ → ℝ)
    (hE : ∀ i j, ContDiff ℝ ∞ (E i j)) (hG : ∀ i, ContDiff ℝ ∞ (G i))
    (χ : Space n → ℝ) (hχ : ContDiff ℝ ∞ χ) (φ : SmoothTest Ω) (x : Space n) :
    extendedFullLinearTestOperator a b p h E G hE hG χ hχ φ x =
      extendedFullLinearNativeOperator a b p h E G hE hG χ hχ (asNativeFullTest φ) x :=
  secondOrderTestOperator_eq_nativeWord h _
    (fun t => extendedFullLinearCoefficient_contDiff a b p E G hE hG χ hχ h t) φ x


end WeightedCalderon.Profile
