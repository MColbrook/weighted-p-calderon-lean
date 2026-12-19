module

public import RelativeFluxRemainder
public import TransformedFlux
public import NonlinearFirstVariation

/-!
# Exact relative-square remainder for the genuine transformed nonlinear flux

The scalar power decomposition is transported by the actual Jacobian and its
adjoint. The derivative in the subtraction is the true Fréchet derivative
of the transformed flux. The amplitude identity only requires genuine
first differentiability, so it applies to the final C¹ Sobolev representative.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.Profile

open WeightedCalderon.WeakProblem
open scoped InnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

def factoredFluxRemainder (p : ℝ) (Q W : E) : E :=
  ‖Q‖ ^ (p - 2) •
    (RelativeFlux.powerTaylorRemainder p (RelativeFlux.squareIncrement Q W) • Q +
      RelativeFlux.powerReaction p (RelativeFlux.squareIncrement Q W) • W +
      (((p - 2) / 2) * ‖W‖ ^ 2 / ‖Q‖ ^ 2) • Q)

theorem transformedFlux_remainder_eq_trueFlux (p γ j : ℝ) (J : E →L[ℝ] E) (Z V : E)
    (hZ : J.adjoint Z ≠ 0) :
    transformedFlux p γ j J (Z + V) - transformedFlux p γ j J Z -
        fderiv ℝ (transformedFlux p γ j J) Z V =
      (γ / j) • J (flux p 1 (J.adjoint Z + J.adjoint V) - flux p 1 (J.adjoint Z) -
        fluxDerivative p 1 (J.adjoint Z) (J.adjoint V)) := by
  rw [transformedFlux_fderiv p γ j J Z hZ]
  simp only [transformedFlux, transformedFluxDerivative, smul_apply,
    ContinuousLinearMap.comp_apply, map_add, map_sub, smul_sub]

theorem transformedFlux_quadratic_remainder (p γ j : ℝ) (J : E →L[ℝ] E) (Z V : E)
    (hZ : J.adjoint Z ≠ 0) :
    transformedFlux p γ j J (Z + V) - transformedFlux p γ j J Z -
        fderiv ℝ (transformedFlux p γ j J) Z V =
      (γ / j) • J (factoredFluxRemainder p (J.adjoint Z) (J.adjoint V)) := by
  rw [transformedFlux_remainder_eq_trueFlux p γ j J Z V hZ,
    RelativeFlux.flux_quadratic_remainder p _ _ hZ]
  rfl

variable {n : ℕ}

theorem relativeGradient_add_const_mul_of_differentiableAt
    (h : ℝ) (a : Fin (n + 2)) (f g : Space (n + 2) → ℝ)
    (t : ℝ) (x : Space (n + 2)) (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    relativeGradient a h (fun y => f y + t * g y) x =
      relativeGradient a h f x + t • relativeGradient a h g x := by
  unfold relativeGradient
  rw [gradient_add_const_mul f g t x hf hg]
  simp only [add_smul, mul_smul, smul_add]
  module

theorem transformedFlux_amplitude_quadratic_remainder
    (p γ j h : ℝ) (a : Fin (n + 2)) (J : Space (n + 2) →L[ℝ] Space (n + 2))
    (f g : Space (n + 2) → ℝ) (x : Space (n + 2))
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (hne : J.adjoint (relativeGradient a h f x) ≠ 0) :
    transformedFlux p γ j J (relativeGradient a h (fun y => f y + g y) x) -
      transformedFlux p γ j J (relativeGradient a h f x) -
      fderiv ℝ (transformedFlux p γ j J) (relativeGradient a h f x) (relativeGradient a h g x) =
        (γ / j) • J (factoredFluxRemainder p
          (J.adjoint (relativeGradient a h f x)) (J.adjoint (relativeGradient a h g x))) := by
  have hsum := relativeGradient_add_const_mul_of_differentiableAt h a f g 1 x hf hg
  simp only [one_mul, one_smul] at hsum
  rw [hsum]
  exact transformedFlux_quadratic_remainder p γ j J _ _ hne

theorem hasDerivAt_transformedFlux_amplitude_of_differentiableAt
    (p γ j h : ℝ) (a : Fin (n + 2)) (J : Space (n + 2) →L[ℝ] Space (n + 2))
    (f g : Space (n + 2) → ℝ) (x : Space (n + 2))
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (hne : J.adjoint (relativeGradient a h f x) ≠ 0) :
    HasDerivAt (fun t : ℝ => transformedFlux p γ j J (relativeGradient a h (fun y => f y + t * g y) x))
      (fderiv ℝ (transformedFlux p γ j J) (relativeGradient a h f x) (relativeGradient a h g x)) 0 := by
  have heq : (fun t : ℝ => transformedFlux p γ j J (relativeGradient a h (fun y => f y + t * g y) x)) =
      fun t : ℝ => transformedFlux p γ j J (relativeGradient a h f x + t • relativeGradient a h g x) := by
    funext t
    rw [relativeGradient_add_const_mul_of_differentiableAt h a f g t x hf hg]
  rw [heq]
  exact hasDerivAt_transformedFlux_amplitude_variation p h a (fun _ => γ) (fun _ => j)
    (fun _ => J) f g x hne

end WeightedCalderon.Profile
