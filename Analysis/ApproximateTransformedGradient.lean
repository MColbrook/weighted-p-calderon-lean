module

public import TransformedGradient
public import FiniteApproximationTheorem

/-!
# Actual corrected gradient identity and derivative at the finite ansatz

Source (6.1), (6.7): comparing two proved formulas for the actual gradient
of the same finite ansatz gives J^T Z_0 = Q/R. This identity is then used
in the genuine Frechet derivative of the transformed nonlinear flux.
-/

@[expose] public section

namespace WeightedCalderon.Profile

open scoped InnerProductSpace ContDiff

noncomputable section

theorem corrected_normalized_gradient_identity (n : ℕ) (p : ℝ) (hp : 1 < p)
    (ell theta : EuclideanSpace ℝ (Fin (n + 2)) × ℝ → ℝ)
    (C : SlowCoordinateControl 0 1 ell theta)
    (v : ℕ → EuclideanSpace ℝ (Fin (n + 2)) × ℝ → ℝ) (hv : ∀ j, ContDiff ℝ ∞ (v j)) (M : ℕ)
    (h : ℝ) (hh : h ≠ 0) (hsmall : |h| < C.radius)
    (x : EuclideanSpace ℝ (Fin (n + 2))) :
    (fderiv ℝ (correctedFlatten n p hp h ell theta) x).adjoint
      (relativeGradient 0 h (actualRelativeAmplitude n p hp ell theta C v M h hh hsmall)
        (correctedFlatten n p hp h ell theta x)) =
      (phaseRadius p hp (approximationPhase h 1 (amplitudeFamilyAt theta h) x))⁻¹ •
        normalizedGradientFamily 0 1 ell theta (finiteProfileFamily p hp v M)
          ((x, approximationPhase h 1 (amplitudeFamilyAt theta h) x), h) := by
  let W := finiteProfileFamily p hp v M
  let s := approximationPhase h 1 (amplitudeFamilyAt theta h) x
  let R := phaseRadius p hp s
  let Z := relativeGradient 0 h (actualRelativeAmplitude n p hp ell theta C v M h hh hsmall)
    (correctedFlatten n p hp h ell theta x)
  have heh : ContDiff ℝ ∞ (amplitudeFamilyAt ell h) := by
    convert! C.ell_smooth.comp (contDiff_id.prodMk contDiff_const) using 1
  have hth : ContDiff ℝ ∞ (amplitudeFamilyAt theta h) := by
    convert! C.theta_smooth.comp (contDiff_id.prodMk contDiff_const) using 1
  have hWh : ContDiff ℝ ∞ (profileFamilyAt W h) := by
    convert! (finiteProfileFamily_contDiff p hp v hv M).comp (contDiff_id.prodMk contDiff_const) using 1
  have hR : 0 < R := phaseRadius_pos p hp s
  have harg : correctedFlatten n p hp h ell theta x 0 / h =
      approximationExponent h 0 (amplitudeFamilyAt ell h) x + Real.log R := by
    rw [correctedFlatten_first n p hp h hh]
    simp only [approximationExponent, amplitudeFamilyAt, waveCoordinate_apply, flattenShift]
    change (x 0 + h * ell (x, h) + h * Real.log R) / h = x 0 / h + ell (x, h) + Real.log R
    field_simp [hh]
    <;> ring
  have hexpf : Real.exp (correctedFlatten n p hp h ell theta x 0 / h) =
      Real.exp (approximationExponent h 0 (amplitudeFamilyAt ell h) x) * R := by
    rw [harg, Real.exp_add, Real.exp_log hR]
  have hscale : (h * Real.exp (-approximationExponent h 0 (amplitudeFamilyAt ell h) x)) *
      (Real.exp (correctedFlatten n p hp h ell theta x 0 / h) / h) = R := by
    calc
      _ = Real.exp (-approximationExponent h 0 (amplitudeFamilyAt ell h) x) *
          Real.exp (correctedFlatten n p hp h ell theta x 0 / h) := by field_simp [hh]
      _ = _ := by
        rw [hexpf, ← mul_assoc, ← Real.exp_add]
        simp
  have hG := physicalNormalizedGradient_eq h hh 0 1 (amplitudeFamilyAt ell h)
    (amplitudeFamilyAt theta h) (profileFamilyAt W h) heh hth hWh x
  unfold physicalNormalizedGradient at hG
  dsimp only [W] at hG
  rw [gradient_approximationWave_corrected n p hp ell theta C v hv M h hh hsmall x,
    smul_smul, hscale] at hG
  change R • (fderiv ℝ (correctedFlatten n p hp h ell theta) x).adjoint Z =
    normalizedGradientFamily 0 1 ell theta W ((x, s), h) at hG
  change (fderiv ℝ (correctedFlatten n p hp h ell theta) x).adjoint Z =
    R⁻¹ • normalizedGradientFamily 0 1 ell theta W ((x, s), h)
  calc
    _ = R⁻¹ • (R • (fderiv ℝ (correctedFlatten n p hp h ell theta) x).adjoint Z) := by
      rw [smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
    _ = _ := congrArg (fun q : EuclideanSpace ℝ (Fin (n + 2)) => R⁻¹ • q) hG

theorem pulled_normalized_gradient_identity (n : ℕ) (p : ℝ) (hp : 1 < p)
    (ell theta : EuclideanSpace ℝ (Fin (n + 2)) × ℝ → ℝ)
    (C : SlowCoordinateControl 0 1 ell theta)
    (v : ℕ → EuclideanSpace ℝ (Fin (n + 2)) × ℝ → ℝ) (hv : ∀ j, ContDiff ℝ ∞ (v j)) (M : ℕ)
    (h : ℝ) (hh : h ≠ 0) (hsmall : |h| < C.radius)
    (y : EuclideanSpace ℝ (Fin (n + 2))) :
    (fderiv ℝ (correctedFlatten n p hp h ell theta)
      (correctedFlattenInverse n p hp ell theta C h hh hsmall y)).adjoint
      (relativeGradient 0 h (actualRelativeAmplitude n p hp ell theta C v M h hh hsmall) y) =
      (phaseRadius p hp (flattenInverse p (y 1 / h)))⁻¹ •
        normalizedGradientFamily 0 1 ell theta (finiteProfileFamily p hp v M)
          ((correctedFlattenInverse n p hp ell theta C h hh hsmall y, flattenInverse p (y 1 / h)), h) := by
  have hi := corrected_normalized_gradient_identity n p hp ell theta C v hv M h hh hsmall
    (correctedFlattenInverse n p hp ell theta C h hh hsmall y)
  rw [correctedFlatten_right_inverse n p hp ell theta C h hh hsmall y,
    correctedFlatten_inverse_phase n p hp ell theta C h hh hsmall y] at hi
  exact hi

theorem actual_transformedFlux_fderiv_at_approximation (n : ℕ) (p : ℝ) (hp : 1 < p)
    (ell theta : EuclideanSpace ℝ (Fin (n + 2)) × ℝ → ℝ)
    (C : SlowCoordinateControl 0 1 ell theta)
    (v : ℕ → EuclideanSpace ℝ (Fin (n + 2)) × ℝ → ℝ) (hv : ∀ j, ContDiff ℝ ∞ (v j)) (M : ℕ)
    (h : ℝ) (hh : h ≠ 0) (hsmall : |h| < C.radius)
    (γ : EuclideanSpace ℝ (Fin (n + 2)) → ℝ) (y : EuclideanSpace ℝ (Fin (n + 2)))
    (hQ : normalizedGradientFamily 0 1 ell theta (finiteProfileFamily p hp v M)
      ((correctedFlattenInverse n p hp ell theta C h hh hsmall y, flattenInverse p (y 1 / h)), h) ≠ 0) :
    let x := correctedFlattenInverse n p hp ell theta C h hh hsmall y
    let J := fderiv ℝ (correctedFlatten n p hp h ell theta) x
    let Q := normalizedGradientFamily 0 1 ell theta (finiteProfileFamily p hp v M)
      ((x, flattenInverse p (y 1 / h)), h)
    fderiv ℝ (transformedFlux p (γ x) J.det J)
      (relativeGradient 0 h (actualRelativeAmplitude n p hp ell theta C v M h hh hsmall) y) =
      (γ x / J.det * phaseRadius p hp (flattenInverse p (y 1 / h)) ^ (2 - p)) •
        J.comp ((fluxDerivative p 1 Q).comp J.adjoint) := by
  dsimp only
  have hi := pulled_normalized_gradient_identity n p hp ell theta C v hv M h hh hsmall y
  have hne : (fderiv ℝ (correctedFlatten n p hp h ell theta)
      (correctedFlattenInverse n p hp ell theta C h hh hsmall y)).adjoint
      (relativeGradient 0 h (actualRelativeAmplitude n p hp ell theta C v M h hh hsmall) y) ≠ 0 := by
    rw [hi]
    exact smul_ne_zero (inv_ne_zero (phaseRadius_pos p hp _).ne') hQ
  rw [transformedFlux_fderiv p _ _ _ _ hne]
  exact transformedFluxDerivative_at_rescaled_profile p _ _ _ (phaseRadius_pos p hp _) _ _ _ hQ hi

end

end WeightedCalderon.Profile
