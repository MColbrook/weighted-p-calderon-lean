module

public import C1RelativeGradientAdjoint
public import WeightedDivergenceTest

/-!
# Actual C¹ weak action of shifted weighted divergence and its true test adjoint

The adjoint is built from literal compact-test derivatives and multipliers.
For C¹ unknowns the coordinate flux weak pairing equals integration against
that actual test adjoint. A separate nondegeneracy theorem identifies any
other already-proved formal adjoint of the same forward test operator.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CompactTest

open MeasureTheory Set
open WeightedCalderon.WeakProblem WeightedCalderon.Profile
open scoped ContDiff Distributions InnerProductSpace

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Space n)}

def shiftedWeightedDivergenceTestFormalAdjoint (h : ℝ) (a : Fin n)
    (l : Fin n → Space n → ℝ) (hl : ∀ i, ContDiff ℝ ∞ (l i))
    (A : Fin n → Fin n → Space n → ℝ) (hA : ∀ i j, ContDiff ℝ ∞ (A i j)) :
    Module.End ℝ (SmoothTest Ω) := by
  classical
  exact ∑ j, ((-h) • coordinateTestDerivative j + (if j = a then (1 : ℝ) else 0) • LinearMap.id).comp
    (∑ i, (multiplier (A i j) (hA i j)).comp
      ((-h) • coordinateTestDerivative i + multiplier (l i) (hl i)))

theorem shiftedWeightedDivergenceTest_formalAdjoint (h : ℝ) (a : Fin n)
    (l : Fin n → Space n → ℝ) (hl : ∀ i, ContDiff ℝ ∞ (l i))
    (A : Fin n → Fin n → Space n → ℝ) (hA : ∀ i j, ContDiff ℝ ∞ (A i j))
    (ξ φ : SmoothTest Ω) :
    pairing (shiftedWeightedDivergenceTest h a l hl A hA ξ) φ =
      pairing ξ (shiftedWeightedDivergenceTestFormalAdjoint h a l hl A hA φ) := by
  classical
  have houter (i : Fin n) (u w : SmoothTest Ω) :
      pairing (((h • coordinateTestDerivative i + multiplier (l i) (hl i)) : Module.End ℝ (SmoothTest Ω)) u) w =
        pairing u ((((-h) • coordinateTestDerivative i + multiplier (l i) (hl i)) : Module.End ℝ (SmoothTest Ω)) w) := by
    simp only [LinearMap.add_apply, LinearMap.smul_apply, pairing_add_left, pairing_add_right,
      pairing_smul_left, pairing_smul_right, coordinateTestDerivative_apply]
    rw [pairing_derivative, pairing_multiplier]
    ring
  have hinner (j : Fin n) (u w : SmoothTest Ω) :
      pairing (((h • coordinateTestDerivative j + (if j = a then (1 : ℝ) else 0) • LinearMap.id) :
          Module.End ℝ (SmoothTest Ω)) u) w =
        pairing u ((((-h) • coordinateTestDerivative j + (if j = a then (1 : ℝ) else 0) • LinearMap.id) :
          Module.End ℝ (SmoothTest Ω)) w) := by
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
      pairing_add_left, pairing_add_right, pairing_smul_left, pairing_smul_right,
      coordinateTestDerivative_apply]
    rw [pairing_derivative]
    ring
  simp only [shiftedWeightedDivergenceTest, shiftedWeightedDivergenceTestFormalAdjoint,
    LinearMap.sum_apply, LinearMap.comp_apply, map_sum, pairing_sum_left, pairing_sum_right]
  simp_rw [houter, pairing_multiplier, hinner]
  exact Finset.sum_comm

theorem relativeGradient_coordinate_continuous (h : ℝ) (a i : Fin n)
    (g : Space n → ℝ) (hg : ContDiff ℝ 1 g) :
    Continuous (fun x => relativeGradient a h g x i) := by
  have hDcont : Continuous (coordinateDerivative i g) :=
    C1_fderiv_apply_continuous g hg (EuclideanSpace.basisFun (Fin n) ℝ i)
  have heq : (fun x => relativeGradient a h g x i) =
      fun x => (if i = a then g x else 0) + h * coordinateDerivative i g x :=
    funext fun x => relativeGradient_coordinate_eq h a i g x
  rw [heq]
  have hbase : Continuous (fun x : Space n => if i = a then g x else 0) := by
    by_cases hi : i = a
    · simpa only [ite_eq_left hi] using hg.continuous
    · simp only [ite_eq_right hi]
      exact continuous_const
  exact hbase.add (continuous_const.mul hDcont)

def shiftedWeightedFluxC1Action (h : ℝ) (a : Fin n)
    (l : Fin n → Space n → ℝ) (hl : ∀ i, ContDiff ℝ ∞ (l i))
    (A : Fin n → Fin n → Space n → ℝ) (hA : ∀ i j, ContDiff ℝ ∞ (A i j))
    (g : Space n → ℝ) (φ : SmoothTest Ω) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, functionPairing (fun x => relativeGradient a h g x j)
    (multiplier (A i j) (hA i j) ((-h) • coordinateTestDerivative i φ + multiplier (l i) (hl i) φ))

theorem shiftedWeightedFluxC1Action_terms_integrable (h : ℝ) (a : Fin n)
    (l : Fin n → Space n → ℝ) (hl : ∀ i, ContDiff ℝ ∞ (l i))
    (A : Fin n → Fin n → Space n → ℝ) (hA : ∀ i j, ContDiff ℝ ∞ (A i j))
    (g : Space n → ℝ) (hg : ContDiff ℝ 1 g) (φ : SmoothTest Ω) (i j : Fin n) :
    Integrable (fun x : Space n => relativeGradient a h g x j *
      multiplier (A i j) (hA i j) ((-h) • coordinateTestDerivative i φ + multiplier (l i) (hl i) φ) x) volume :=
  functionPairing_integrable _ (relativeGradient_coordinate_continuous h a j g hg) _

theorem shiftedWeightedFluxC1Action_eq_formalAdjoint (h : ℝ) (a : Fin n)
    (l : Fin n → Space n → ℝ) (hl : ∀ i, ContDiff ℝ ∞ (l i))
    (A : Fin n → Fin n → Space n → ℝ) (hA : ∀ i j, ContDiff ℝ ∞ (A i j))
    (g : Space n → ℝ) (hg : ContDiff ℝ 1 g) (φ : SmoothTest Ω) :
    shiftedWeightedFluxC1Action h a l hl A hA g φ =
      functionPairing g (shiftedWeightedDivergenceTestFormalAdjoint h a l hl A hA φ) := by
  classical
  have hword (j : Fin n) (ψ : SmoothTest Ω) :
      functionPairing (fun x => relativeGradient a h g x j) ψ =
        functionPairing g ((((-h) • coordinateTestDerivative j +
          (if j = a then (1 : ℝ) else 0) • LinearMap.id) : Module.End ℝ (SmoothTest Ω)) ψ) := by
    rw [relativeGradient_coordinate_pairing h a j g hg]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
      functionPairing_add_right g hg.continuous, functionPairing_smul_right,
      coordinateTestDerivative_apply]
    by_cases hj : j = a <;> simp [hj] <;> ring
  simp only [shiftedWeightedFluxC1Action, shiftedWeightedDivergenceTestFormalAdjoint,
    LinearMap.sum_apply, LinearMap.comp_apply, map_sum, functionPairing_sum_right g hg.continuous]
  simp_rw [hword]
  exact Finset.sum_comm

theorem test_formalAdjoint_unique (T S R : Module.End ℝ (SmoothTest Ω))
    (hS : ∀ ξ φ : SmoothTest Ω, pairing (T ξ) φ = pairing ξ (S φ))
    (hR : ∀ ξ φ : SmoothTest Ω, pairing (T ξ) φ = pairing ξ (R φ)) : S = R := by
  apply LinearMap.ext
  intro φ
  apply test_pairing_nondegenerate
  intro ξ
  exact (hS ξ φ).symm.trans (hR ξ φ)

/-- A C¹ distributional solution tested with any independently proved formal
adjoint of this same actual operator has precisely the coordinate flux action. -/
theorem shiftedWeightedFluxC1Action_eq_any_formalAdjoint (h : ℝ) (a : Fin n)
    (l : Fin n → Space n → ℝ) (hl : ∀ i, ContDiff ℝ ∞ (l i))
    (A : Fin n → Fin n → Space n → ℝ) (hA : ∀ i j, ContDiff ℝ ∞ (A i j))
    (Pstar : Module.End ℝ (SmoothTest Ω))
    (hPstar : ∀ ξ φ : SmoothTest Ω,
      pairing (shiftedWeightedDivergenceTest h a l hl A hA ξ) φ = pairing ξ (Pstar φ))
    (g : Space n → ℝ) (hg : ContDiff ℝ 1 g) (φ : SmoothTest Ω) :
    shiftedWeightedFluxC1Action h a l hl A hA g φ = functionPairing g (Pstar φ) := by
  have heq := test_formalAdjoint_unique _ _ Pstar
    (shiftedWeightedDivergenceTest_formalAdjoint h a l hl A hA) hPstar
  rw [← heq]
  exact shiftedWeightedFluxC1Action_eq_formalAdjoint h a l hl A hA g hg φ

end WeightedCalderon.CompactTest
