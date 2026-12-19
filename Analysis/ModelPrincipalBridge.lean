module

public import PrincipalDerivativeEstimate

/-!
# Exact connection between the principal estimate and the model symmetric part

The source potential a^2-(p-2)^2/4 is retained with its exact constants.
-/

@[expose] public section

namespace WeightedCalderon.CompactTest

open MeasureTheory Set
open WeightedCalderon.WeakProblem
open scoped ContDiff Distributions InnerProductSpace

noncomputable section

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Space n)}

def modelPotential (p h K : ℝ) (a : Fin n) (x : Space n) : ℝ :=
  axialPotential p h K a x ^ 2 - (p - 2) ^ 2 / 4

theorem modelPotential_contDiff (p h K : ℝ) (a : Fin n) :
    ContDiff ℝ ∞ (modelPotential p h K a) := by
  unfold modelPotential
  exact ((axialPotential_contDiff p h K a).pow 2).sub contDiff_const

def modelPotentialBound (p : ℝ) : ℝ := (3 * p / 4) ^ 2 + (p - 2) ^ 2 / 4

theorem productPositive_eq_neg_transverseDiffusion (h : ℝ) (a b : Fin n)
    (k : ℝ → ℝ) (hk : ContDiff ℝ ∞ k) :
    productPositive (Ω := Ω) h b (transverseIndices a b) k hk =
      -transverseDiffusion k hk h a b := by
  apply LinearMap.ext
  intro φ
  simp only [productPositive_apply, positiveFlatLaplacian_apply, Finset.sum_singleton,
    map_smul, map_sum, transverseDiffusion, LinearMap.add_apply, LinearMap.neg_apply,
    LinearMap.smul_apply, LinearMap.sum_apply, weightedSecond, LinearMap.comp_apply]
  module

theorem modelSymmetric_principal_decomposition (p h K : ℝ) (a b : Fin n)
    (k : ℝ → ℝ) (hk : ContDiff ℝ ∞ k) (φ : SmoothTest Ω) :
    modelSymmetric p h K a b k hk φ =
      -principalPositive h a b k hk φ +
        multiplier (modelPotential p h K a) (modelPotential_contDiff p h K a) φ := by
  simp only [modelSymmetric, axialSymmetric, principalPositive,
    LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    positiveFlatLaplacian_apply, Finset.sum_singleton,
    productPositive_eq_neg_transverseDiffusion, LinearMap.neg_apply]
  change h ^ 2 • coordinateTestDerivative a (coordinateTestDerivative a φ) +
      multiplier (modelPotential p h K a) (modelPotential_contDiff p h K a) φ +
      transverseDiffusion k hk h a b φ =
    -((-h ^ 2) • coordinateTestDerivative a (coordinateTestDerivative a φ) +
      -transverseDiffusion k hk h a b φ) +
      multiplier (modelPotential p h K a) (modelPotential_contDiff p h K a) φ
  module

theorem modelPotential_abs_le (p h K : ℝ) (hp : 0 ≤ p) (a : Fin n)
    (x : Space n) (hupper : |axialPotential p h K a x| ≤ 3 * p / 4) :
    |modelPotential p h K a x| ≤ modelPotentialBound p := by
  have hs : axialPotential p h K a x ^ 2 ≤ (3 * p / 4) ^ 2 := by
    simpa only [sq_abs] using
      (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ 3 * p / 4)).mpr hupper
  calc
    _ ≤ |axialPotential p h K a x ^ 2| + |(p - 2) ^ 2 / 4| := abs_sub _ _
    _ = axialPotential p h K a x ^ 2 + (p - 2) ^ 2 / 4 := by
      rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (by positivity)]
    _ ≤ _ := add_le_add hs le_rfl

theorem model_principal_bound (p h K : ℝ) (hp : 0 ≤ p) (a b : Fin n)
    (k : ℝ → ℝ) (hk : ContDiff ℝ ∞ k)
    (hupper : ∀ x ∈ Ω, |axialPotential p h K a x| ≤ 3 * p / 4)
    (φ : SmoothTest Ω) :
    ‖toL2 (principalPositive h a b k hk φ)‖ ≤
      ‖toL2 (modelSymmetric p h K a b k hk φ)‖ + modelPotentialBound p * ‖toL2 φ‖ := by
  have heq : principalPositive h a b k hk φ =
      multiplier (modelPotential p h K a) (modelPotential_contDiff p h K a) φ -
        modelSymmetric p h K a b k hk φ := by
    rw [modelSymmetric_principal_decomposition]
    module
  have hm := toL2_multiplier_norm_le (modelPotential p h K a)
    (modelPotential_contDiff p h K a) (modelPotentialBound p)
    (by unfold modelPotentialBound; positivity)
    (fun x hx => modelPotential_abs_le p h K hp a x (hupper x hx)) φ
  rw [heq, map_sub]
  calc
    _ ≤ ‖toL2 (multiplier (modelPotential p h K a) (modelPotential_contDiff p h K a) φ)‖ +
        ‖toL2 (modelSymmetric p h K a b k hk φ)‖ := norm_sub_le _ _
    _ ≤ modelPotentialBound p * ‖toL2 φ‖ +
        ‖toL2 (modelSymmetric p h K a b k hk φ)‖ := add_le_add hm le_rfl
    _ = _ := add_comm _ _


end

end WeightedCalderon.CompactTest
