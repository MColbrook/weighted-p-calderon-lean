module

public import C1TestPairing
public import CompactTestL2
public import TransformedGradient

/-!
# The actual relative-gradient formal adjoint against a C¹ unknown

Every vector test component is an actual smooth compact test function.
Integration by parts transfers the one derivative of the C¹ unknown onto
those test functions. Pairing nondegeneracy is proved in the actual L²
embedding, allowing formal-adjoint test expressions to be identified.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CompactTest

open MeasureTheory Set
open WeightedCalderon.WeakProblem WeightedCalderon.Profile
open scoped ContDiff Distributions InnerProductSpace

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Space n)}

theorem gradient_coordinate_eq (g : Space n → ℝ) (x : Space n) (i : Fin n) :
    gradient g x i = coordinateDerivative i g x := by
  rw [← EuclideanSpace.inner_basisFun_real (Fin n) (gradient g x) i, inner_gradient_left]
  rfl

theorem relativeGradient_coordinate_eq (h : ℝ) (a i : Fin n) (g : Space n → ℝ) (x : Space n) :
    relativeGradient a h g x i = (if i = a then g x else 0) + h * coordinateDerivative i g x := by
  simp only [relativeGradient, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    EuclideanSpace.basisFun_apply, gradient_coordinate_eq]
  by_cases hi : i = a <;> simp [hi]

theorem relativeGradient_coordinate_pairing (h : ℝ) (a i : Fin n)
    (g : Space n → ℝ) (hg : ContDiff ℝ 1 g) (φ : SmoothTest Ω) :
    functionPairing (fun x => relativeGradient a h g x i) φ =
      (if i = a then functionPairing g φ else 0) -
        h * functionPairing g (derivative (EuclideanSpace.basisFun (Fin n) ℝ i) φ) := by
  have hDcont : Continuous (coordinateDerivative i g) :=
    C1_fderiv_apply_continuous g hg (EuclideanSpace.basisFun (Fin n) ℝ i)
  have hDint := functionPairing_integrable (coordinateDerivative i g) hDcont φ
  have hDpair : (∫ x : Space n, coordinateDerivative i g x * φ x) =
      -functionPairing g (derivative (EuclideanSpace.basisFun (Fin n) ℝ i) φ) := by
    have hb := functionPairing_derivative (EuclideanSpace.basisFun (Fin n) ℝ i) g hg φ
    change functionPairing g (derivative (EuclideanSpace.basisFun (Fin n) ℝ i) φ) =
      -(∫ x : Space n, coordinateDerivative i g x * φ x) at hb
    linarith
  have hbase : Integrable (fun x : Space n => (if i = a then g x else 0) * φ x) volume := by
    by_cases hi : i = a
    · simpa only [ite_eq_left hi] using functionPairing_integrable g hg.continuous φ
    · simp only [ite_eq_right hi, zero_mul]
      exact integrable_zero _ _ _
  calc
    functionPairing (fun x => relativeGradient a h g x i) φ =
        ∫ x : Space n, ((if i = a then g x else 0) * φ x +
          h * (coordinateDerivative i g x * φ x)) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by
        change relativeGradient a h g x i * φ x =
          (if i = a then g x else 0) * φ x + h * (coordinateDerivative i g x * φ x)
        rw [relativeGradient_coordinate_eq]
        ring
    _ = (∫ x : Space n, (if i = a then g x else 0) * φ x) +
        h * (∫ x : Space n, coordinateDerivative i g x * φ x) := by
      rw [integral_add hbase (hDint.const_mul h), integral_const_mul]
    _ = _ := by
      rw [hDpair]
      by_cases hi : i = a <;> simp [hi, functionPairing, mul_neg, sub_eq_add_neg]

def relativeGradientTestAdjoint (h : ℝ) (a : Fin n) (V : Fin n → SmoothTest Ω) : SmoothTest Ω :=
  V a - h • ∑ i : Fin n, derivative (EuclideanSpace.basisFun (Fin n) ℝ i) (V i)

theorem relativeGradient_test_adjoint (h : ℝ) (a : Fin n)
    (g : Space n → ℝ) (hg : ContDiff ℝ 1 g) (V : Fin n → SmoothTest Ω) :
    (∑ i : Fin n, functionPairing (fun x => relativeGradient a h g x i) (V i)) =
      functionPairing g (relativeGradientTestAdjoint h a V) := by
  simp_rw [relativeGradient_coordinate_pairing h a _ g hg]
  unfold relativeGradientTestAdjoint
  rw [functionPairing_sub_right g hg.continuous, functionPairing_smul_right,
    functionPairing_sum_right g hg.continuous]
  simp [Finset.sum_sub_distrib, Finset.mul_sum]

/-- Actual test-pairing nondegeneracy, through the faithful real L² embedding. -/
theorem test_pairing_nondegenerate (φ ψ : SmoothTest Ω)
    (h : ∀ ξ : SmoothTest Ω, pairing ξ φ = pairing ξ ψ) : φ = ψ := by
  have hzero : pairing (φ - ψ) (φ - ψ) = 0 := by
    have he := h (φ - ψ)
    have hs := pairing_sub_left φ ψ (φ - ψ)
    rw [pairing_symm φ (φ - ψ), pairing_symm ψ (φ - ψ)] at hs
    exact hs.trans (sub_eq_zero.mpr he)
  have hnorm : ‖toL2 (φ - ψ)‖ = 0 := by
    have hs := toL2_norm_sq (φ - ψ)
    rw [hzero] at hs
    nlinarith [norm_nonneg (toL2 (φ - ψ))]
  have hφψ : toL2 φ = toL2 ψ := by
    have hz := norm_eq_zero.mp hnorm
    simpa only [map_sub, sub_eq_zero] using hz
  exact toL2_injective hφψ

end WeightedCalderon.CompactTest
