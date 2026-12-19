module

public import NormalizedFluxTestIdentity

/-!
# Actual normalized linearized flux pairing for C¹ unknowns

The negative compact-test pairing with q A Z_h(g) and the true gradient of
φ/q is exactly the shifted weighted divergence weak action. The drift is
proved to be h(∂q)/q + (p-1)e_a by the genuine quotient rule. It then equals
integration against the true compact-test formal adjoint, even when g is
only C¹ and has no compact support.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CompactTest

open MeasureTheory Set
open WeightedCalderon.WeakProblem WeightedCalderon.Profile
open scoped ContDiff Distributions InnerProductSpace

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Space n)}

def matrixRelativeFluxField (h : ℝ) (a : Fin n)
    (A : Fin n → Fin n → Space n → ℝ) (g : Space n → ℝ) (x : Space n) : Space n :=
  WithLp.toLp 2 (fun i => ∑ j : Fin n, A i j x * relativeGradient a h g x j)

def normalizedMatrixFluxTestIntegrand (p h : ℝ) (a : Fin n)
    (q : Space n → ℝ) (A : Fin n → Fin n → Space n → ℝ)
    (g φ : Space n → ℝ) (x : Space n) : ℝ :=
  -⟪q x • matrixRelativeFluxField h a A g x,
    h • gradient (fun y => φ y / q y) x -
      ((p - 1) * (φ x / q x)) • EuclideanSpace.basisFun (Fin n) ℝ a⟫_ℝ

theorem normalizedMatrixFluxTestIntegrand_eq_sum (p h : ℝ) (a : Fin n)
    (q : Space n → ℝ) (hq : ContDiff ℝ ∞ q) (hqn : ∀ x, q x ≠ 0)
    (A : Fin n → Fin n → Space n → ℝ) (hA : ∀ i j, ContDiff ℝ ∞ (A i j))
    (g : Space n → ℝ) (φ : SmoothTest Ω) (x : Space n) :
    normalizedMatrixFluxTestIntegrand p h a q A g φ x =
      ∑ i : Fin n, ∑ j : Fin n, relativeGradient a h g x j *
        multiplier (A i j) (hA i j)
          ((-h) • coordinateTestDerivative i φ +
            multiplier (normalizedWeakDrift p h a q i) (normalizedWeakDrift_contDiff p h a q hq hqn i) φ) x := by
  unfold normalizedMatrixFluxTestIntegrand
  rw [normalizedFlux_quotient_test_identity p h a q (φ : Space n → ℝ) hq φ.contDiff x _ (hqn x)]
  change (∑ i : Fin n, (∑ j : Fin n, A i j x * relativeGradient a h g x j) *
      (-h * coordinateDerivative i (φ : Space n → ℝ) x + normalizedWeakDrift p h a q i x * φ x)) = _
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [multiplier_apply, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, coordinateTestDerivative_apply, derivative_apply]
  change A i j x * relativeGradient a h g x j *
      (-h * coordinateDerivative i (φ : Space n → ℝ) x + normalizedWeakDrift p h a q i x * φ x) =
    relativeGradient a h g x j * (A i j x *
      ((-h) * coordinateDerivative i (φ : Space n → ℝ) x + normalizedWeakDrift p h a q i x * φ x))
  ring

theorem normalizedMatrixFluxTestIntegrand_integrable (p h : ℝ) (a : Fin n)
    (q : Space n → ℝ) (hq : ContDiff ℝ ∞ q) (hqn : ∀ x, q x ≠ 0)
    (A : Fin n → Fin n → Space n → ℝ) (hA : ∀ i j, ContDiff ℝ ∞ (A i j))
    (g : Space n → ℝ) (hg : ContDiff ℝ 1 g) (φ : SmoothTest Ω) :
    Integrable (normalizedMatrixFluxTestIntegrand p h a q A g φ) volume := by
  have hterms (i j : Fin n) := shiftedWeightedFluxC1Action_terms_integrable h a
    (normalizedWeakDrift p h a q) (normalizedWeakDrift_contDiff p h a q hq hqn) A hA g hg φ i j
  have hsum := integrable_finset_sum Finset.univ (fun i _ =>
    integrable_finset_sum Finset.univ (fun j _ => hterms i j))
  exact hsum.congr (Filter.Eventually.of_forall fun x =>
    (normalizedMatrixFluxTestIntegrand_eq_sum p h a q hq hqn A hA g φ x).symm)

theorem integral_normalizedMatrixFluxTest_eq_C1Action (p h : ℝ) (a : Fin n)
    (q : Space n → ℝ) (hq : ContDiff ℝ ∞ q) (hqn : ∀ x, q x ≠ 0)
    (A : Fin n → Fin n → Space n → ℝ) (hA : ∀ i j, ContDiff ℝ ∞ (A i j))
    (g : Space n → ℝ) (hg : ContDiff ℝ 1 g) (φ : SmoothTest Ω) :
    (∫ x : Space n, normalizedMatrixFluxTestIntegrand p h a q A g φ x) =
      shiftedWeightedFluxC1Action h a (normalizedWeakDrift p h a q)
        (normalizedWeakDrift_contDiff p h a q hq hqn) A hA g φ := by
  let l := normalizedWeakDrift p h a q
  let hl := normalizedWeakDrift_contDiff p h a q hq hqn
  let term (i j : Fin n) (x : Space n) : ℝ := relativeGradient a h g x j *
    multiplier (A i j) (hA i j) ((-h) • coordinateTestDerivative i φ + multiplier (l i) (hl i) φ) x
  have hterms (i j : Fin n) : Integrable (term i j) volume :=
    shiftedWeightedFluxC1Action_terms_integrable h a l hl A hA g hg φ i j
  calc
    (∫ x : Space n, normalizedMatrixFluxTestIntegrand p h a q A g φ x) =
        ∫ x : Space n, ∑ i : Fin n, ∑ j : Fin n, term i j x := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => normalizedMatrixFluxTestIntegrand_eq_sum p h a q hq hqn A hA g φ x
    _ = ∑ i : Fin n, ∫ x : Space n, ∑ j : Fin n, term i j x :=
      integral_finsetSum _ (fun i _ => integrable_finset_sum _ (fun j _ => hterms i j))
    _ = ∑ i : Fin n, ∑ j : Fin n, ∫ x : Space n, term i j x := by
      apply Finset.sum_congr rfl
      intro i hi
      exact integral_finsetSum _ (fun j _ => hterms i j)
    _ = _ := rfl

/-- The actual normalized weak flux expression is integration against any
already-proved formal adjoint of the same literal shifted-divergence operator. -/
theorem normalizedMatrixFluxTest_eq_any_formalAdjoint (p h : ℝ) (a : Fin n)
    (q : Space n → ℝ) (hq : ContDiff ℝ ∞ q) (hqn : ∀ x, q x ≠ 0)
    (A : Fin n → Fin n → Space n → ℝ) (hA : ∀ i j, ContDiff ℝ ∞ (A i j))
    (Pstar : Module.End ℝ (SmoothTest Ω))
    (hPstar : ∀ ξ φ : SmoothTest Ω,
      pairing (shiftedWeightedDivergenceTest h a (normalizedWeakDrift p h a q)
        (normalizedWeakDrift_contDiff p h a q hq hqn) A hA ξ) φ = pairing ξ (Pstar φ))
    (g : Space n → ℝ) (hg : ContDiff ℝ 1 g) (φ : SmoothTest Ω) :
    (∫ x : Space n, normalizedMatrixFluxTestIntegrand p h a q A g φ x) =
      functionPairing g (Pstar φ) := by
  rw [integral_normalizedMatrixFluxTest_eq_C1Action p h a q hq hqn A hA g hg φ]
  exact shiftedWeightedFluxC1Action_eq_any_formalAdjoint h a (normalizedWeakDrift p h a q)
    (normalizedWeakDrift_contDiff p h a q hq hqn) A hA Pstar hPstar g hg φ

end WeightedCalderon.CompactTest
