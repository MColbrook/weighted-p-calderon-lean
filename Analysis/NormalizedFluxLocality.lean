module

public import C1ExponentialLinearFlux

/-!
# Locality of the actual normalized compact-test flux pairing

Two vector fields agreeing on the open test domain have identical normalized
weak pairings. The proof checks that both the quotient test and its actual
gradient vanish outside that domain. No smoothness of either vector field
is required for this locality identity.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CompactTest

open MeasureTheory Set
open WeightedCalderon.WeakProblem WeightedCalderon.Profile
open scoped ContDiff Distributions InnerProductSpace

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Space n)}

def normalizedVectorFluxTestIntegrand (p h : ℝ) (a : Fin n)
    (q : Space n → ℝ) (F : Space n → Space n) (φ : Space n → ℝ) (x : Space n) : ℝ :=
  -⟪F x, h • gradient (fun y => φ y / q y) x -
    ((p - 1) * (φ x / q x)) • EuclideanSpace.basisFun (Fin n) ℝ a⟫_ℝ

theorem quotient_test_gradient_zero_outside_domain
    (q : Space n → ℝ) (hq : ContDiff ℝ ∞ q) (hqn : ∀ x, q x ≠ 0)
    (φ : SmoothTest Ω) (x : Space n) (hx : x ∉ Ω) :
    gradient (fun y => φ y / q y) x = 0 := by
  have hqi : ContDiff ℝ ∞ (fun y => (q y)⁻¹) := hq.inv hqn
  let ψ : SmoothTest Ω := multiplier (fun y => (q y)⁻¹) hqi φ
  have hψfun : (ψ : Space n → ℝ) = fun y => φ y / q y := by
    funext y
    simp only [ψ, multiplier_apply, div_eq_mul_inv]
    ring
  rw [← hψfun]
  ext i
  rw [gradient_coordinate_eq]
  change fderiv ℝ (ψ : Space n → ℝ) x (EuclideanSpace.basisFun (Fin n) ℝ i) = 0
  rw [← derivative_apply]
  exact image_eq_zero_of_notMem_tsupport (fun hs => hx ((derivative (EuclideanSpace.basisFun (Fin n) ℝ i) ψ).tsupport_subset hs))

theorem normalizedVectorFluxTestIntegrand_congr_on_domain (p h : ℝ) (a : Fin n)
    (q : Space n → ℝ) (hq : ContDiff ℝ ∞ q) (hqn : ∀ x, q x ≠ 0)
    (F G : Space n → Space n) (hFG : EqOn F G (Ω : Set (Space n))) (φ : SmoothTest Ω) :
    normalizedVectorFluxTestIntegrand p h a q F φ =
      normalizedVectorFluxTestIntegrand p h a q G φ := by
  funext x
  by_cases hx : x ∈ Ω
  · unfold normalizedVectorFluxTestIntegrand
    rw [hFG hx]
  · have hφ : φ x = 0 := image_eq_zero_of_notMem_tsupport (fun hs => hx (φ.tsupport_subset hs))
    have hgrad := quotient_test_gradient_zero_outside_domain q hq hqn φ x hx
    simp only [normalizedVectorFluxTestIntegrand, hφ, hgrad, smul_zero, zero_div,
      mul_zero, zero_smul, sub_zero, inner_zero_right, neg_zero]

theorem normalizedVectorFluxTestIntegrand_integrable_of_matrix_eq (p h : ℝ) (a : Fin n)
    (q : Space n → ℝ) (hq : ContDiff ℝ ∞ q) (hqn : ∀ x, q x ≠ 0)
    (A : Fin n → Fin n → Space n → ℝ) (hA : ∀ i j, ContDiff ℝ ∞ (A i j))
    (g : Space n → ℝ) (hg : ContDiff ℝ 1 g) (F : Space n → Space n)
    (hF : EqOn F (fun x => q x • matrixRelativeFluxField h a A g x) (Ω : Set (Space n)))
    (φ : SmoothTest Ω) : Integrable (normalizedVectorFluxTestIntegrand p h a q F φ) volume := by
  rw [normalizedVectorFluxTestIntegrand_congr_on_domain p h a q hq hqn F _ hF φ]
  exact normalizedMatrixFluxTestIntegrand_integrable p h a q hq hqn A hA g hg φ

end WeightedCalderon.CompactTest
