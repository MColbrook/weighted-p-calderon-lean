module

public import ModelCommutator
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Actual exponential conjugation of compact-test differential operators

The conjugation is an algebra homomorphism because the literal smooth
multipliers exp(f) and exp(-f) are inverse. Derivative identities use
Mathlib's proved Frechet chain rule fderiv_exp.
-/

@[expose] public section

namespace WeightedCalderon.CompactTest

open MeasureTheory Set
open WeightedCalderon.WeakProblem
open scoped ContDiff Distributions

noncomputable section

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Space n)}

def exponentialMultiplier (f : Space n → ℝ) (hf : ContDiff ℝ ∞ f) :
    Module.End ℝ (SmoothTest Ω) :=
  multiplier (fun x => Real.exp (f x)) hf.exp

theorem exponentialMultiplier_neg_mul (f : Space n → ℝ) (hf : ContDiff ℝ ∞ f) :
    exponentialMultiplier (Ω := Ω) (-f) hf.neg * exponentialMultiplier f hf = 1 := by
  ext φ x
  change Real.exp (-f x) * (Real.exp (f x) * φ x) = φ x
  rw [← mul_assoc, ← Real.exp_add]
  simp

theorem exponentialMultiplier_mul_neg (f : Space n → ℝ) (hf : ContDiff ℝ ∞ f) :
    exponentialMultiplier (Ω := Ω) f hf * exponentialMultiplier (-f) hf.neg = 1 := by
  ext φ x
  change Real.exp (f x) * (Real.exp (-f x) * φ x) = φ x
  rw [← mul_assoc, ← Real.exp_add]
  simp

def exponentialConjugation (f : Space n → ℝ) (hf : ContDiff ℝ ∞ f) :
    Module.End ℝ (SmoothTest Ω) →ₐ[ℝ] Module.End ℝ (SmoothTest Ω) := by
  let M : Module.End ℝ (SmoothTest Ω) := exponentialMultiplier f hf
  let N : Module.End ℝ (SmoothTest Ω) := exponentialMultiplier (-f) hf.neg
  have hNM : N * M = 1 := exponentialMultiplier_neg_mul f hf
  have hMN : M * N = 1 := exponentialMultiplier_mul_neg f hf
  refine
    { toFun := fun T => N * T * M
      map_one' := by simpa only [mul_one] using hNM
      map_mul' := ?_
      map_zero' := by simp
      map_add' := by intro S T; simp only [mul_add, add_mul]
      commutes' := ?_ }
  · intro S T
    calc
      N * (S * T) * M = N * S * T * M := by noncomm_ring
      _ = N * S * (M * N) * T * M := by rw [hMN, mul_one]
      _ = (N * S * M) * (N * T * M) := by noncomm_ring
  · intro c
    change N * constantOperator c * M = constantOperator c
    rw [← (constantOperator_central c N).eq, mul_assoc, hNM, mul_one]

theorem exponentialConjugation_apply (f : Space n → ℝ) (hf : ContDiff ℝ ∞ f)
    (T : Module.End ℝ (SmoothTest Ω)) (φ : SmoothTest Ω) :
    exponentialConjugation f hf T φ =
      exponentialMultiplier (-f) hf.neg (T (exponentialMultiplier f hf φ)) := rfl

theorem exponentialConjugation_multiplier (f c : Space n → ℝ)
    (hf : ContDiff ℝ ∞ f) (hc : ContDiff ℝ ∞ c) :
    exponentialConjugation (Ω := Ω) f hf (multiplier c hc) = multiplier c hc := by
  ext φ x
  change Real.exp (-f x) * (c x * (Real.exp (f x) * φ x)) = c x * φ x
  have he : Real.exp (-f x) * Real.exp (f x) = 1 := by
    rw [← Real.exp_add]
    simp
  calc
    _ = (Real.exp (-f x) * Real.exp (f x)) * (c x * φ x) := by ring
    _ = _ := by rw [he, one_mul]

theorem exponentialConjugation_coordinate (f : Space n → ℝ) (hf : ContDiff ℝ ∞ f)
    (i : Fin n) :
    exponentialConjugation (Ω := Ω) f hf (coordinateTestDerivative i) =
      coordinateTestDerivative i +
        multiplier (fun x => fderiv ℝ f x (EuclideanSpace.basisFun (Fin n) ℝ i))
          (directionalDerivative_contDiff _ f hf) := by
  ext φ x
  have hprod := derivative_multiplier (EuclideanSpace.basisFun (Fin n) ℝ i)
    (fun x => Real.exp (f x)) hf.exp φ
  change coordinateTestDerivative i (exponentialMultiplier f hf φ) =
    multiplier (fun x => fderiv ℝ (fun y => Real.exp (f y)) x
        (EuclideanSpace.basisFun (Fin n) ℝ i))
      (directionalDerivative_contDiff _ _ hf.exp) φ +
        exponentialMultiplier f hf (coordinateTestDerivative i φ) at hprod
  rw [exponentialConjugation_apply]
  change Real.exp (-f x) * coordinateTestDerivative i (exponentialMultiplier f hf φ) x =
    coordinateTestDerivative i φ x + fderiv ℝ f x (EuclideanSpace.basisFun (Fin n) ℝ i) * φ x
  rw [hprod]
  change Real.exp (-f x) *
      (fderiv ℝ (fun y => Real.exp (f y)) x (EuclideanSpace.basisFun (Fin n) ℝ i) * φ x +
        Real.exp (f x) * coordinateTestDerivative i φ x) = _
  rw [fderiv_exp (hf.differentiable (by simp) x)]
  simp only [smul_apply, smul_eq_mul]
  have he : Real.exp (-f x) * Real.exp (f x) = 1 := by
    rw [← Real.exp_add]
    simp
  calc
    _ = (Real.exp (-f x) * Real.exp (f x)) *
        (coordinateTestDerivative i φ x +
          fderiv ℝ f x (EuclideanSpace.basisFun (Fin n) ℝ i) * φ x) := by ring
    _ = _ := by rw [he, one_mul]

theorem exponentialConjugation_constant (f : Space n → ℝ) (hf : ContDiff ℝ ∞ f)
    (c : ℝ) :
    exponentialConjugation (Ω := Ω) f hf (constantOperator c) = constantOperator c :=
  (exponentialConjugation f hf).commutes c

theorem exponentialConjugation_comp (f : Space n → ℝ) (hf : ContDiff ℝ ∞ f)
    (S T : Module.End ℝ (SmoothTest Ω)) :
    exponentialConjugation f hf (S.comp T) =
      (exponentialConjugation f hf S).comp (exponentialConjugation f hf T) :=
  map_mul (exponentialConjugation f hf) S T

theorem pairing_exponentialMultiplier (f : Space n → ℝ) (hf : ContDiff ℝ ∞ f)
    (φ ψ : SmoothTest Ω) :
    pairing (exponentialMultiplier f hf φ) ψ =
      pairing φ (exponentialMultiplier f hf ψ) :=
  pairing_multiplier (fun x => Real.exp (f x)) hf.exp φ ψ

theorem pairing_exponentialConjugation_adjoint
    (f : Space n → ℝ) (hf : ContDiff ℝ ∞ f)
    (T Tadj : Module.End ℝ (SmoothTest Ω))
    (hT : ∀ φ ψ, pairing (T φ) ψ = pairing φ (Tadj ψ)) (φ ψ : SmoothTest Ω) :
    pairing (exponentialConjugation f hf T φ) ψ =
      pairing φ (exponentialConjugation (-f) hf.neg Tadj ψ) := by
  rw [exponentialConjugation_apply, pairing_exponentialMultiplier, hT,
    pairing_exponentialMultiplier, exponentialConjugation_apply]
  simp only [neg_neg]


end

end WeightedCalderon.CompactTest
