module

public import CompactTestL2
public import EuclideanWave
public import CommutatorEnergy

/-!
# Actual axial operators in the model adjoint

These are the literal compact-test operators in (7.2)–(7.3).
The Frechet product rule and actual Lebesgue integration by parts prove
the axial symmetric/skew decomposition. The transverse operator and the
quantitative commutator and H2 estimates are separate obligations.
-/

@[expose] public section

namespace WeightedCalderon.CompactTest

open MeasureTheory Set
open WeightedCalderon.WeakProblem WeightedCalderon.Profile
open scoped ContDiff Distributions InnerProductSpace

noncomputable section

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Space n)}

def axialPotential (p h K : ℝ) (i : Fin n) (x : Space n) : ℝ :=
  -p / 2 - h * K * waveCoordinate i x

theorem axialPotential_contDiff (p h K : ℝ) (i : Fin n) :
    ContDiff ℝ ∞ (axialPotential p h K i) := by
  have hi := (waveCoordinate i).contDiff (n := ∞)
  unfold axialPotential
  fun_prop

theorem axialPotential_hasFDerivAt (p h K : ℝ) (i : Fin n) (x : Space n) :
    HasFDerivAt (axialPotential p h K i) ((-h * K) • waveCoordinate i) x := by
  have hc := (hasFDerivAt_const (-p / 2) x).sub
    ((waveCoordinate i).hasFDerivAt.const_mul (h * K))
  convert! hc using 1
  ext v
  simp

theorem axialPotential_direction (p h K : ℝ) (i : Fin n) (x : Space n) :
    fderiv ℝ (axialPotential p h K i) x (EuclideanSpace.basisFun (Fin n) ℝ i) = -h * K := by
  rw [(axialPotential_hasFDerivAt p h K i x).fderiv]
  simp [waveCoordinate_apply, EuclideanSpace.basisFun_apply]

def axialMultiplier (p h K : ℝ) (i : Fin n) : SmoothTest Ω →ₗ[ℝ] SmoothTest Ω :=
  multiplier (axialPotential p h K i) (axialPotential_contDiff p h K i)

def coordinateTestDerivative (i : Fin n) : SmoothTest Ω →ₗ[ℝ] SmoothTest Ω :=
  (derivative (EuclideanSpace.basisFun (Fin n) ℝ i)).toLinearMap

@[simp] theorem coordinateTestDerivative_apply (i : Fin n) (φ : SmoothTest Ω) :
    coordinateTestDerivative i φ = derivative (EuclideanSpace.basisFun (Fin n) ℝ i) φ := rfl

theorem axial_product_rule (p h K : ℝ) (i : Fin n) (φ : SmoothTest Ω) :
    coordinateTestDerivative i (axialMultiplier p h K i φ) =
      (-h * K) • φ + axialMultiplier p h K i (coordinateTestDerivative i φ) := by
  change derivative _ (multiplier _ _ φ) = _
  rw [derivative_multiplier]
  ext x
  change (fderiv ℝ (axialPotential p h K i) x (EuclideanSpace.basisFun (Fin n) ℝ i)) * φ x +
      axialPotential p h K i x * coordinateTestDerivative i φ x = _
  rw [axialPotential_direction]
  rfl

def axialSymmetric (p h K : ℝ) (i : Fin n) : SmoothTest Ω →ₗ[ℝ] SmoothTest Ω :=
  h ^ 2 • (coordinateTestDerivative i).comp (coordinateTestDerivative i) +
    multiplier (fun x => axialPotential p h K i x ^ 2 - (p - 2) ^ 2 / 4)
      (by have ha := axialPotential_contDiff p h K i; fun_prop)

def axialSkew (p h K : ℝ) (i : Fin n) : SmoothTest Ω →ₗ[ℝ] SmoothTest Ω :=
  (2 * h) • (axialMultiplier p h K i).comp (coordinateTestDerivative i) -
    (h ^ 2 * K) • LinearMap.id

theorem axialSymmetric_symmetric (p h K : ℝ) (i : Fin n) (φ ψ : SmoothTest Ω) :
    pairing (axialSymmetric p h K i φ) ψ = pairing φ (axialSymmetric p h K i ψ) := by
  have hd := pairing_derivative_twice (EuclideanSpace.basisFun (Fin n) ℝ i) φ ψ
  have hm := pairing_multiplier
    (fun x => axialPotential p h K i x ^ 2 - (p - 2) ^ 2 / 4)
    (by have ha := axialPotential_contDiff p h K i; fun_prop) φ ψ
  simp only [axialSymmetric, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, pairing_add_left, pairing_smul_left,
    pairing_add_right, pairing_smul_right, coordinateTestDerivative_apply]
  rw [hd, hm]

theorem axialSkew_skew (p h K : ℝ) (i : Fin n) (φ ψ : SmoothTest Ω) :
    pairing (axialSkew p h K i φ) ψ = -pairing φ (axialSkew p h K i ψ) := by
  have hibp := pairing_derivative (EuclideanSpace.basisFun (Fin n) ℝ i) φ
    (axialMultiplier p h K i ψ)
  change pairing φ (coordinateTestDerivative i (axialMultiplier p h K i ψ)) =
    -pairing (coordinateTestDerivative i φ) (axialMultiplier p h K i ψ) at hibp
  rw [axial_product_rule, pairing_add_right, pairing_smul_right] at hibp
  have hm := pairing_multiplier (axialPotential p h K i) (axialPotential_contDiff p h K i)
    (coordinateTestDerivative i φ) ψ
  change pairing (axialMultiplier p h K i (coordinateTestDerivative i φ)) ψ =
    pairing (coordinateTestDerivative i φ) (axialMultiplier p h K i ψ) at hm
  rw [pairing_symm φ (axialSkew p h K i ψ)]
  simp only [axialSkew, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearMap.id_apply, pairing_sub_left, pairing_smul_left]
  have hs := pairing_symm φ (axialMultiplier p h K i (coordinateTestDerivative i ψ))
  have hφψ := pairing_symm φ ψ
  have hrel : pairing (coordinateTestDerivative i φ) (axialMultiplier p h K i ψ) =
      h * K * pairing φ ψ -
        pairing φ (axialMultiplier p h K i (coordinateTestDerivative i ψ)) := by
    linarith
  rw [hm, hrel, ← hs, ← hφψ]
  ring

theorem axialDomainSymmetric (p h K : ℝ) (i : Fin n) :
    CommutatorEnergy.IsFormSymmetric (domainOperator (axialSymmetric p h K i) :
      testSubspace Ω →ₗ[ℝ] testSubspace Ω) := by
  intro v w
  obtain ⟨φ, rfl⟩ := (testEquiv Ω).surjective v
  obtain ⟨ψ, rfl⟩ := (testEquiv Ω).surjective w
  rw [domainOperator_inner, real_inner_comm, domainOperator_inner,
    axialSymmetric_symmetric, pairing_symm]

theorem axialDomainSkew (p h K : ℝ) (i : Fin n) :
    CommutatorEnergy.IsFormSkew (domainOperator (axialSkew p h K i) :
      testSubspace Ω →ₗ[ℝ] testSubspace Ω) := by
  intro v w
  obtain ⟨φ, rfl⟩ := (testEquiv Ω).surjective v
  obtain ⟨ψ, rfl⟩ := (testEquiv Ω).surjective w
  rw [domainOperator_inner, real_inner_comm, domainOperator_inner,
    axialSkew_skew, pairing_symm]

end

end WeightedCalderon.CompactTest
