module

public import CompactCommutation

/-! The exact commutator of the actual product-model adjoint operators. -/

@[expose] public section

namespace WeightedCalderon.CompactTest

open WeightedCalderon.WeakProblem WeightedCalderon.Profile
open scoped ContDiff Distributions

noncomputable section

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Space n)}

def scaledAxialDerivative (h : ℝ) (i : Fin n) : SmoothTest Ω →ₗ[ℝ] SmoothTest Ω :=
  h • coordinateTestDerivative i

def constantOperator (c : ℝ) : SmoothTest Ω →ₗ[ℝ] SmoothTest Ω :=
  algebraMap ℝ (Module.End ℝ (SmoothTest Ω)) c

@[simp] theorem constantOperator_apply (c : ℝ) (φ : SmoothTest Ω) :
    constantOperator c φ = c • φ := rfl

theorem constantOperator_central (c : ℝ) (T : SmoothTest Ω →ₗ[ℝ] SmoothTest Ω) :
    Commute (constantOperator c) T := Algebra.commutes c T

theorem scaledAxial_product_relation (p h K : ℝ) (i : Fin n) :
    scaledAxialDerivative (Ω := Ω) h i * axialMultiplier p h K i =
      axialMultiplier p h K i * scaledAxialDerivative h i - constantOperator (h ^ 2 * K) := by
  ext φ x
  change h * coordinateTestDerivative i (axialMultiplier p h K i φ) x =
    axialPotential p h K i x * (h * coordinateTestDerivative i φ x) - h ^ 2 * K * φ x
  rw [axial_product_rule]
  change h * ((-h * K) * φ x + axialPotential p h K i x * coordinateTestDerivative i φ x) = _
  ring

theorem axialSkew_ring (p h K : ℝ) (i : Fin n) :
    axialSkew (Ω := Ω) p h K i =
      2 * axialMultiplier p h K i * scaledAxialDerivative h i - constantOperator (h ^ 2 * K) := by
  rw [mul_assoc, two_mul]
  ext φ x
  change (2 * h) * (axialPotential p h K i x * coordinateTestDerivative i φ x) -
      h ^ 2 * K * φ x = axialPotential p h K i x * (h * coordinateTestDerivative i φ x) +
      axialPotential p h K i x * (h * coordinateTestDerivative i φ x) -
      h ^ 2 * K * φ x
  ring

theorem scaledAxial_square_apply (h : ℝ) (i : Fin n) (φ : SmoothTest Ω) :
    (scaledAxialDerivative h i ^ 2) φ =
      h ^ 2 • coordinateTestDerivative i (coordinateTestDerivative i φ) := by
  rw [pow_two]
  change h • coordinateTestDerivative i (h • coordinateTestDerivative i φ) = _
  rw [map_smul, smul_smul, pow_two]

theorem axialMultiplier_square_apply (p h K : ℝ) (i : Fin n) (φ : SmoothTest Ω)
    (x : Space n) :
    (axialMultiplier p h K i ^ 2) φ x = axialPotential p h K i x ^ 2 * φ x := by
  rw [pow_two]
  change axialPotential p h K i x * (axialPotential p h K i x * φ x) = _
  ring

theorem modelSymmetric_ring (p h K : ℝ) (a b : Fin n)
    (k : ℝ → ℝ) (hk : ContDiff ℝ ∞ k) :
    modelSymmetric (Ω := Ω) p h K a b k hk =
      scaledAxialDerivative h a ^ 2 + axialMultiplier p h K a ^ 2 +
        transverseDiffusion k hk h a b - constantOperator ((p - 2) ^ 2 / 4) := by
  ext φ x
  change h ^ 2 * coordinateTestDerivative a (coordinateTestDerivative a φ) x +
      (axialPotential p h K a x ^ 2 - (p - 2) ^ 2 / 4) * φ x +
      transverseDiffusion k hk h a b φ x =
    (scaledAxialDerivative h a ^ 2) φ x + (axialMultiplier p h K a ^ 2) φ x +
      transverseDiffusion k hk h a b φ x - ((p - 2) ^ 2 / 4) * φ x
  rw [scaledAxial_square_apply, axialMultiplier_square_apply]
  change h ^ 2 * coordinateTestDerivative a (coordinateTestDerivative a φ) x +
      (axialPotential p h K a x ^ 2 - (p - 2) ^ 2 / 4) * φ x +
      transverseDiffusion k hk h a b φ x =
    h ^ 2 * coordinateTestDerivative a (coordinateTestDerivative a φ) x +
      axialPotential p h K a x ^ 2 * φ x + transverseDiffusion k hk h a b φ x -
      ((p - 2) ^ 2 / 4) * φ x
  ring

theorem actual_model_commutator (p h K : ℝ) (a b : Fin n) (hab : a ≠ b)
    (k : ℝ → ℝ) (hk : ContDiff ℝ ∞ k) :
    modelSymmetric (Ω := Ω) p h K a b k hk * axialSkew p h K a -
        axialSkew p h K a * modelSymmetric p h K a b k hk =
      -4 * constantOperator (h ^ 2 * K) * scaledAxialDerivative h a ^ 2 +
        4 * constantOperator (h ^ 2 * K) * axialMultiplier p h K a ^ 2 := by
  rw [modelSymmetric_ring, axialSkew_ring]
  have hc := transverseDiffusion_commute_coordinate (Ω := Ω) h a b hab k hk
  have hscaled : Commute (transverseDiffusion (Ω := Ω) k hk h a b)
      (scaledAxialDerivative h a) :=
    (operator_commute_smul_left h _ _ hc.symm).symm
  exact CommutatorEnergy.quadratic_commutator _ _ _ _ _
    (constantOperator_central _) (constantOperator_central _)
    (scaledAxial_product_relation p h K a)
    (transverseDiffusion_commute_axial p h K a b hab k hk) hscaled

end

end WeightedCalderon.CompactTest
