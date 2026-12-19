module

public import ScalarLinearizedOperator
public import WeightedDivergencePerturbation

/-!
# The literal normalized source linearized expression

The matrix can be the actual nonlinear D_Z derivative. Local equality of
its entries transfers the genuine spatial derivatives on an open domain.
The constant κ and positive exponential weight are canceled by proved
chain/product rules, yielding the actual compact-test operator.
-/

@[expose] public section

namespace WeightedCalderon.CompactTest

open MeasureTheory Set Filter
open WeightedCalderon.WeakProblem WeightedCalderon.Profile
open scoped ContDiff Distributions InnerProductSpace

noncomputable section

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Space n)}

def normalizedSourceScalarOperator (κ p h : ℝ) (a : Fin n) (b : Space n → ℝ)
    (D : Fin n → Fin n → Space n → ℝ) (f : Space n → ℝ) (x : Space n) : ℝ :=
  (κ * Real.exp (b x))⁻¹ * ∑ i,
    (h * coordinateDerivative i (shiftedScalarRow h a D f i) x +
      modelLeftDrift p a i x * shiftedScalarRow h a D f i x)

theorem shiftedScalarRow_weighted (κ h : ℝ) (a : Fin n) (b : Space n → ℝ)
    (A : Fin n → Fin n → Space n → ℝ) (f : Space n → ℝ) (i : Fin n) :
    shiftedScalarRow h a (fun i j x => κ * Real.exp (b x) * A i j x) f i =
      fun x => κ * (Real.exp (b x) * shiftedScalarRow h a A f i x) := by
  classical
  funext x
  simp only [shiftedScalarRow, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem normalizedSourceScalarOperator_weighted (κ p h : ℝ) (hκ : κ ≠ 0)
    (a : Fin n) (b : Space n → ℝ) (hb : ContDiff ℝ ∞ b)
    (A : Fin n → Fin n → Space n → ℝ) (hA : ∀ i j, ContDiff ℝ ∞ (A i j))
    (f : Space n → ℝ) (hf : ContDiff ℝ ∞ f) (x : Space n) :
    normalizedSourceScalarOperator κ p h a b (fun i j x => κ * Real.exp (b x) * A i j x) f x =
      exponentialWeightedScalarDivergence p h a b A f x := by
  classical
  unfold normalizedSourceScalarOperator exponentialWeightedScalarDivergence
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [shiftedScalarRow_weighted κ h a b A f i]
  rw [coordinateDerivative_const_mul i κ _ x ((hb.exp.mul (shiftedScalarRow_contDiff h a A hA f hf i)).differentiable (by simp) x)]
  rw [Real.exp_neg]
  field_simp [hκ, Real.exp_ne_zero (b x)]
  <;> ring

theorem shiftedScalarRow_eventuallyEq (h : ℝ) (a : Fin n)
    (A B : Fin n → Fin n → Space n → ℝ) (f : Space n → ℝ)
    (hAB : ∀ i j, EqOn (A i j) (B i j) Ω) (x : Space n) (hx : x ∈ Ω) (i : Fin n) :
    shiftedScalarRow h a A f i =ᶠ[nhds x] shiftedScalarRow h a B f i := by
  classical
  filter_upwards [Ω.isOpen.mem_nhds hx] with y hy
  unfold shiftedScalarRow
  apply Finset.sum_congr rfl
  intro j hj
  rw [hAB i j hy]

theorem normalizedSourceScalarOperator_congr_on_open (κ p h : ℝ)
    (a : Fin n) (b : Space n → ℝ)
    (A B : Fin n → Fin n → Space n → ℝ) (f : Space n → ℝ)
    (hAB : ∀ i j, EqOn (A i j) (B i j) Ω) (x : Space n) (hx : x ∈ Ω) :
    normalizedSourceScalarOperator κ p h a b A f x =
      normalizedSourceScalarOperator κ p h a b B f x := by
  unfold normalizedSourceScalarOperator
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have heq := shiftedScalarRow_eventuallyEq h a A B f hAB x hx i
  unfold coordinateDerivative
  rw [heq.fderiv_eq, heq.eq_of_nhds]

theorem normalizedSourceScalarOperator_eq_test (κ p h : ℝ) (hκ : κ ≠ 0)
    (a : Fin n) (b : Space n → ℝ) (hb : ContDiff ℝ ∞ b)
    (D A : Fin n → Fin n → Space n → ℝ) (hA : ∀ i j, ContDiff ℝ ∞ (A i j))
    (hDA : ∀ i j, EqOn (D i j) (fun x => κ * Real.exp (b x) * A i j x) Ω)
    (g : Fin n → Space n → ℝ) (hg : ∀ i, ContDiff ℝ ∞ (g i))
    (hgrad : ∀ i, EqOn (coordinateDerivative i b) (g i) Ω)
    (φ : SmoothTest Ω) (x : Space n) (hx : x ∈ Ω) :
    normalizedSourceScalarOperator κ p h a b D (φ : Space n → ℝ) x =
      shiftedWeightedDivergenceTest h a
        (perturbedDriftCoefficient h (modelLeftDrift p a) g)
        (perturbedDriftCoefficient_contDiff h _ _ (modelLeftDrift_contDiff p a) hg) A hA φ x := by
  rw [normalizedSourceScalarOperator_congr_on_open κ p h a b D _ (φ : Space n → ℝ) hDA x hx,
    normalizedSourceScalarOperator_weighted κ p h hκ a b hb A hA (φ : Space n → ℝ) φ.contDiff x,
    exponentialWeightedScalarDivergence_eq p h a b hb A hA (φ : Space n → ℝ) φ.contDiff x,
    shiftedWeightedDivergenceTest_apply_scalar]
  unfold shiftedScalarDivergence logarithmicLeftDrift perturbedDriftCoefficient
  apply Finset.sum_congr rfl
  intro i hi
  rw [hgrad i hx]

end

end WeightedCalderon.CompactTest
