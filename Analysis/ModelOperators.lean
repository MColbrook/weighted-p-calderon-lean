module

public import ModelCommutator

/-! Literal source P0,h and its actual compact-test formal adjoint. -/

@[expose] public section

namespace WeightedCalderon.CompactTest

open MeasureTheory Set
open WeightedCalderon.WeakProblem
open scoped ContDiff Distributions

noncomputable section

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Space n)}

def productModelForward (p h : ℝ) (a b : Fin n) (k : ℝ → ℝ)
    (hk : ContDiff ℝ ∞ k) : Module.End ℝ (SmoothTest Ω) :=
  h ^ 2 • (coordinateTestDerivative a).comp (coordinateTestDerivative a) +
    transverseDiffusion k hk h a b +
    (p * h) • coordinateTestDerivative a + (p - 1) • LinearMap.id

def productModelFormalAdjoint (p h : ℝ) (a b : Fin n) (k : ℝ → ℝ)
    (hk : ContDiff ℝ ∞ k) : Module.End ℝ (SmoothTest Ω) :=
  h ^ 2 • (coordinateTestDerivative a).comp (coordinateTestDerivative a) +
    transverseDiffusion k hk h a b +
    (-p * h) • coordinateTestDerivative a + (p - 1) • LinearMap.id

theorem productModelForward_apply (p h : ℝ) (a b : Fin n) (k : ℝ → ℝ)
    (hk : ContDiff ℝ ∞ k) (φ : SmoothTest Ω) :
    productModelForward p h a b k hk φ =
      h ^ 2 • coordinateTestDerivative a (coordinateTestDerivative a φ) +
        transverseDiffusion k hk h a b φ +
        (p * h) • coordinateTestDerivative a φ + (p - 1) • φ := rfl

theorem productModelFormalAdjoint_apply (p h : ℝ) (a b : Fin n) (k : ℝ → ℝ)
    (hk : ContDiff ℝ ∞ k) (φ : SmoothTest Ω) :
    productModelFormalAdjoint p h a b k hk φ =
      h ^ 2 • coordinateTestDerivative a (coordinateTestDerivative a φ) +
        transverseDiffusion k hk h a b φ +
        (-p * h) • coordinateTestDerivative a φ + (p - 1) • φ := rfl

theorem productModel_formalAdjoint (p h : ℝ) (a b : Fin n)
    (k : ℝ → ℝ) (hk : ContDiff ℝ ∞ k) (φ ψ : SmoothTest Ω) :
    pairing (productModelForward p h a b k hk φ) ψ =
      pairing φ (productModelFormalAdjoint p h a b k hk ψ) := by
  have hd := pairing_derivative_twice (EuclideanSpace.basisFun (Fin n) ℝ a) φ ψ
  have ht := transverseDiffusion_symmetric k hk h a b φ ψ
  have hs := pairing_derivative (EuclideanSpace.basisFun (Fin n) ℝ a) φ ψ
  simp only [productModelForward_apply, productModelFormalAdjoint_apply,
    pairing_add_left, pairing_add_right, pairing_smul_left, pairing_smul_right,
    coordinateTestDerivative_apply]
  rw [hd, ht, hs]
  ring


end

end WeightedCalderon.CompactTest
