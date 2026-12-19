module

public import ModelCommutator

/-! Actual model commutator energy on the real compact-test L2 domain. -/

@[expose] public section

namespace WeightedCalderon.CompactTest

open MeasureTheory Set
open WeightedCalderon.WeakProblem WeightedCalderon.Profile
open scoped ContDiff Distributions InnerProductSpace

noncomputable section

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Space n)}

theorem actual_model_commutator_apply (p h K : ℝ) (a b : Fin n) (hab : a ≠ b)
    (k : ℝ → ℝ) (hk : ContDiff ℝ ∞ k) (φ : SmoothTest Ω) :
    ((modelSymmetric (Ω := Ω) p h K a b k hk * axialSkew p h K a -
        axialSkew p h K a * modelSymmetric p h K a b k hk) : Module.End ℝ (SmoothTest Ω)) φ =
      (-4 * (h ^ 2 * K)) • (scaledAxialDerivative h a ^ 2) φ +
        (4 * (h ^ 2 * K)) • (axialMultiplier p h K a ^ 2) φ := by
  rw [actual_model_commutator p h K a b hab k hk]
  have hp : (4 : Module.End ℝ (SmoothTest Ω)) = constantOperator 4 := by
    exact (map_ofNat (algebraMap ℝ (Module.End ℝ (SmoothTest Ω))) 4).symm
  have hn : (-4 : Module.End ℝ (SmoothTest Ω)) = constantOperator (-4) := by
    change -(4 : Module.End ℝ (SmoothTest Ω)) =
      (algebraMap ℝ (Module.End ℝ (SmoothTest Ω))) (-4)
    rw [map_neg]
    exact congrArg Neg.neg hp
  rw [hn, hp]
  simp only [LinearMap.add_apply, Module.End.mul_apply,
    constantOperator_apply, smul_smul]

theorem pairing_scaledAxial_twice (h : ℝ) (i : Fin n) (φ : SmoothTest Ω) :
    pairing ((scaledAxialDerivative h i ^ 2) φ) φ =
      -pairing (scaledAxialDerivative h i φ) (scaledAxialDerivative h i φ) := by
  rw [scaledAxial_square_apply, pairing_smul_left]
  change h ^ 2 * pairing (coordinateTestDerivative i (coordinateTestDerivative i φ)) φ =
    -pairing (h • coordinateTestDerivative i φ) (h • coordinateTestDerivative i φ)
  rw [pairing_smul_left, pairing_smul_right]
  have hi := pairing_derivative (EuclideanSpace.basisFun (Fin n) ℝ i)
    (coordinateTestDerivative i φ) φ
  change pairing (coordinateTestDerivative i φ) (coordinateTestDerivative i φ) =
    -pairing (coordinateTestDerivative i (coordinateTestDerivative i φ)) φ at hi
  have heq : pairing (coordinateTestDerivative i (coordinateTestDerivative i φ)) φ =
      -pairing (coordinateTestDerivative i φ) (coordinateTestDerivative i φ) := by linarith
  rw [heq]
  ring

theorem pairing_axialMultiplier_twice (p h K : ℝ) (i : Fin n) (φ : SmoothTest Ω) :
    pairing ((axialMultiplier p h K i ^ 2) φ) φ =
      pairing (axialMultiplier p h K i φ) (axialMultiplier p h K i φ) := by
  rw [pow_two]
  exact pairing_multiplier (axialPotential p h K i) (axialPotential_contDiff p h K i)
    (axialMultiplier p h K i φ) φ

theorem actual_commutator_energy (p h K : ℝ) (a b : Fin n) (hab : a ≠ b)
    (k : ℝ → ℝ) (hk : ContDiff ℝ ∞ k) (φ : SmoothTest Ω) :
    pairing (((modelSymmetric (Ω := Ω) p h K a b k hk * axialSkew p h K a -
        axialSkew p h K a * modelSymmetric p h K a b k hk) : Module.End ℝ (SmoothTest Ω)) φ) φ =
      4 * (h ^ 2 * K) * (pairing (scaledAxialDerivative h a φ) (scaledAxialDerivative h a φ) +
        pairing (axialMultiplier p h K a φ) (axialMultiplier p h K a φ)) := by
  rw [actual_model_commutator_apply p h K a b hab k hk,
    pairing_add_left, pairing_smul_left, pairing_smul_left,
    pairing_scaledAxial_twice, pairing_axialMultiplier_twice]
  ring

theorem modelDomainSymmetric (p h K : ℝ) (a b : Fin n)
    (k : ℝ → ℝ) (hk : ContDiff ℝ ∞ k) :
    CommutatorEnergy.IsFormSymmetric (domainOperator (modelSymmetric p h K a b k hk) :
      testSubspace Ω →ₗ[ℝ] testSubspace Ω) := by
  intro v w
  obtain ⟨φ, rfl⟩ := (testEquiv Ω).surjective v
  obtain ⟨ψ, rfl⟩ := (testEquiv Ω).surjective w
  rw [domainOperator_inner, real_inner_comm, domainOperator_inner,
    modelSymmetric_symmetric, pairing_symm]

theorem domain_commutator_apply (S A : SmoothTest Ω →ₗ[ℝ] SmoothTest Ω) (φ : SmoothTest Ω) :
    CommutatorEnergy.commutator (domainOperator S) (domainOperator A) (testEquiv Ω φ) =
      testEquiv Ω ((S * A - A * S) φ) := by
  simp only [CommutatorEnergy.commutator, LinearMap.sub_apply,
    LinearMap.comp_apply, domainOperator_apply]
  rw [← map_sub]
  rfl

theorem domain_commutator_inner (S A : SmoothTest Ω →ₗ[ℝ] SmoothTest Ω) (φ : SmoothTest Ω) :
    ⟪CommutatorEnergy.commutator (domainOperator S) (domainOperator A) (testEquiv Ω φ),
        testEquiv Ω φ⟫_ℝ = pairing ((S * A - A * S) φ) φ := by
  rw [domain_commutator_apply]
  change ⟪toL2 ((S * A - A * S) φ), toL2 φ⟫_ℝ = _
  exact toL2_inner _ _

end

end WeightedCalderon.CompactTest
