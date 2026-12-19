module

public import CompactModel

/-! Actual transverse differential operators for the product model. -/

@[expose] public section

namespace WeightedCalderon.CompactTest

open MeasureTheory Set
open WeightedCalderon.WeakProblem WeightedCalderon.Profile
open scoped ContDiff Distributions InnerProductSpace

noncomputable section

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Space n)}

def scaledCoordinate (h : ℝ) (b : Fin n) : Space n →L[ℝ] ℝ :=
  h⁻¹ • waveCoordinate b

@[simp] theorem scaledCoordinate_apply (h : ℝ) (b : Fin n) (x : Space n) :
    scaledCoordinate h b x = x b / h := by
  simp [scaledCoordinate, div_eq_mul_inv, mul_comm]

def fastCoefficient (k : ℝ → ℝ) (h : ℝ) (b : Fin n) (x : Space n) : ℝ :=
  k (scaledCoordinate h b x)

theorem fastCoefficient_contDiff (k : ℝ → ℝ) (hk : ContDiff ℝ ∞ k)
    (h : ℝ) (b : Fin n) : ContDiff ℝ ∞ (fastCoefficient k h b) :=
  hk.comp (scaledCoordinate h b).contDiff

theorem fastCoefficient_direction_zero (k : ℝ → ℝ) (hk : ContDiff ℝ ∞ k)
    (h : ℝ) (b j : Fin n) (hjb : j ≠ b) (x : Space n) :
    fderiv ℝ (fastCoefficient k h b) x (EuclideanSpace.basisFun (Fin n) ℝ j) = 0 := by
  have hd := (hk.differentiable (by simp) (scaledCoordinate h b x)).hasFDerivAt.comp x
    (scaledCoordinate h b).hasFDerivAt
  change fderiv ℝ (k ∘ scaledCoordinate h b) x _ = _
  rw [hd.fderiv]
  simp [scaledCoordinate, waveCoordinate_apply, EuclideanSpace.basisFun_apply, hjb, hjb.symm]

def fastMultiplier (k : ℝ → ℝ) (hk : ContDiff ℝ ∞ k) (h : ℝ) (b : Fin n) :
    SmoothTest Ω →ₗ[ℝ] SmoothTest Ω :=
  multiplier (fastCoefficient k h b) (fastCoefficient_contDiff k hk h b)

def weightedSecond (k : ℝ → ℝ) (hk : ContDiff ℝ ∞ k) (h : ℝ) (b j : Fin n) :
    SmoothTest Ω →ₗ[ℝ] SmoothTest Ω :=
  (fastMultiplier k hk h b).comp
    ((coordinateTestDerivative j).comp (coordinateTestDerivative j))

theorem weightedSecond_symmetric (k : ℝ → ℝ) (hk : ContDiff ℝ ∞ k)
    (h : ℝ) (b j : Fin n) (hjb : j ≠ b) (φ ψ : SmoothTest Ω) :
    pairing (weightedSecond k hk h b j φ) ψ = pairing φ (weightedSecond k hk h b j ψ) := by
  exact pairing_weighted_twice_symmetric (EuclideanSpace.basisFun (Fin n) ℝ j)
    (fastCoefficient k h b) (fastCoefficient_contDiff k hk h b)
    (fastCoefficient_direction_zero k hk h b j hjb) φ ψ

def transverseIndices (a b : Fin n) : Finset (Fin n) := (Finset.univ.erase a).erase b

theorem transverseIndices_ne_fast (a b j : Fin n) (hj : j ∈ transverseIndices a b) : j ≠ b := by
  intro hjb
  subst j
  simpa [transverseIndices] using hj

/-- The literal D2² + k(y2/h) Σ_perp Dj² appearing in S. -/
def transverseDiffusion (k : ℝ → ℝ) (hk : ContDiff ℝ ∞ k)
    (h : ℝ) (a b : Fin n) : SmoothTest Ω →ₗ[ℝ] SmoothTest Ω :=
  h ^ 2 • (coordinateTestDerivative b).comp (coordinateTestDerivative b) +
    h ^ 2 • ∑ j ∈ transverseIndices a b, weightedSecond k hk h b j

theorem transverseDiffusion_symmetric (k : ℝ → ℝ) (hk : ContDiff ℝ ∞ k)
    (h : ℝ) (a b : Fin n) (φ ψ : SmoothTest Ω) :
    pairing (transverseDiffusion k hk h a b φ) ψ =
      pairing φ (transverseDiffusion k hk h a b ψ) := by
  have hb := pairing_derivative_twice (EuclideanSpace.basisFun (Fin n) ℝ b) φ ψ
  simp only [transverseDiffusion, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, LinearMap.sum_apply, pairing_add_left, pairing_add_right,
    pairing_smul_left, pairing_smul_right, pairing_sum_left, pairing_sum_right,
    coordinateTestDerivative_apply]
  rw [hb]
  congr 1
  apply congrArg (fun z : ℝ => h ^ 2 * z)
  apply Finset.sum_congr rfl
  intro j hj
  exact weightedSecond_symmetric k hk h b j (transverseIndices_ne_fast a b j hj) φ ψ

def modelSymmetric (p h K : ℝ) (a b : Fin n) (k : ℝ → ℝ) (hk : ContDiff ℝ ∞ k) :
    SmoothTest Ω →ₗ[ℝ] SmoothTest Ω :=
  axialSymmetric p h K a + transverseDiffusion k hk h a b

theorem modelSymmetric_symmetric (p h K : ℝ) (a b : Fin n)
    (k : ℝ → ℝ) (hk : ContDiff ℝ ∞ k) (φ ψ : SmoothTest Ω) :
    pairing (modelSymmetric p h K a b k hk φ) ψ =
      pairing φ (modelSymmetric p h K a b k hk ψ) := by
  simp only [modelSymmetric, LinearMap.add_apply, pairing_add_left, pairing_add_right,
    axialSymmetric_symmetric, transverseDiffusion_symmetric]

end

end WeightedCalderon.CompactTest
