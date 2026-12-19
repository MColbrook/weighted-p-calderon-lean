module

public import NonlinearFirstVariation

/-! The true vector-flux first variation agrees with the literal matrix divergence. -/

@[expose] public section

namespace WeightedCalderon.Profile

open Set Filter
open WeightedCalderon.WeakProblem WeightedCalderon.CompactTest
open scoped ContDiff Distributions InnerProductSpace

noncomputable section

variable {n : ℕ}

theorem euclideanCLM_coordinate_formula (L : Space (n + 2) →L[ℝ] Space (n + 2))
    (v : Space (n + 2)) (i : Fin (n + 2)) :
    L v i = ∑ j, L (EuclideanSpace.basisFun (Fin (n + 2)) ℝ j) i * v j := by
  have hv : (∑ j, v j • EuclideanSpace.basisFun (Fin (n + 2)) ℝ j) = v := by
    simpa only [EuclideanSpace.basisFun_repr] using (EuclideanSpace.basisFun (Fin (n + 2)) ℝ).sum_repr v
  calc
    L v i = waveCoordinate i (L v) := (waveCoordinate_apply i (L v)).symm
    _ = _ := by
      conv_lhs => rw [← hv, map_sum, map_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [map_smul, map_smul]
      simp only [waveCoordinate_apply, smul_eq_mul]
      ring

theorem shiftedScalarRow_CLM (h : ℝ) (a : Fin (n + 2))
    (D : Space (n + 2) → Space (n + 2) →L[ℝ] Space (n + 2))
    (g : Space (n + 2) → ℝ) (i : Fin (n + 2)) :
    shiftedScalarRow h a (fun i j x => D x (EuclideanSpace.basisFun (Fin (n + 2)) ℝ j) i) g i =
      fun x => D x (relativeGradient a h g x) i := by
  classical
  funext x
  rw [euclideanCLM_coordinate_formula]
  unfold shiftedScalarRow
  apply Finset.sum_congr rfl
  intro j hj
  congr 1
  simp [relativeGradient, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    gradient_apply_eq_coordinateDerivative, EuclideanSpace.basisFun_apply]
  <;> ring

theorem normalizedSourceScalarOperator_CLM (κ p h : ℝ) (a : Fin (n + 2))
    (b : Space (n + 2) → ℝ)
    (D : Space (n + 2) → Space (n + 2) →L[ℝ] Space (n + 2))
    (g : Space (n + 2) → ℝ) (x : Space (n + 2)) :
    normalizedSourceScalarOperator κ p h a b
      (fun i j y => D y (EuclideanSpace.basisFun (Fin (n + 2)) ℝ j) i) g x =
      (κ * Real.exp (b x))⁻¹ * (h * euclideanDivergence (fun y => D y (relativeGradient a h g y)) x +
        (p - 1) * D x (relativeGradient a h g x) a) := by
  classical
  unfold normalizedSourceScalarOperator
  simp_rw [shiftedScalarRow_CLM]
  unfold euclideanDivergence coordinateDerivative
  simp [Finset.sum_add_distrib, Finset.mul_sum, modelLeftDrift, ite_mul]

theorem actualTransformedLinearizedScalar_eq_flux (p : ℝ) (hp : 1 < p)
    (ell theta : Space (n + 2) × ℝ → ℝ) (C : SlowCoordinateControl 0 1 ell theta)
    (v : ℕ → Space (n + 2) × ℝ → ℝ) (M : ℕ) (c : Space (n + 2) → ℝ)
    (h : ℝ) (hh : h ≠ 0) (hsmall : |h| < C.radius) (g : Space (n + 2) → ℝ) (y : Space (n + 2)) :
    let X := correctedFlattenInverse n p hp ell theta C h hh hsmall
    let A := fun z => fderiv ℝ (correctedFlatten n p hp h ell theta) (X z)
    let γ := fun z => Real.exp (c (X z))
    let j := fun z => (A z).det
    let f := actualRelativeAmplitude n p hp ell theta C v M h hh hsmall
    actualTransformedLinearizedScalar p hp ell theta C v M c h hh hsmall g y =
      (kappa p * γ y)⁻¹ *
        (h * euclideanDivergence (transformedLinearFluxField p h 0 γ j A f g) y +
          (p - 1) * transformedLinearFluxField p h 0 γ j A f g y 0) := by
  dsimp only
  exact normalizedSourceScalarOperator_CLM (kappa p) p h 0 _
    (fun z => fderiv ℝ (transformedFlux p
      (Real.exp (c (correctedFlattenInverse n p hp ell theta C h hh hsmall z)))
      ((fderiv ℝ (correctedFlatten n p hp h ell theta)
        (correctedFlattenInverse n p hp ell theta C h hh hsmall z)).det)
      (fderiv ℝ (correctedFlatten n p hp h ell theta)
        (correctedFlattenInverse n p hp ell theta C h hh hsmall z)))
      (relativeGradient 0 h (actualRelativeAmplitude n p hp ell theta C v M h hh hsmall) z)) g y

end

end WeightedCalderon.Profile
