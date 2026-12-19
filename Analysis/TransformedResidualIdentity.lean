module

public import NonlinearPiolaEquation

/-!
# Exact transformed residual of the actual finite approximation

This is source (6.4), with the true nonlinear residual and the actual
independent residual in its numerator. Every exponential, h power and
profile-radius factor is canceled by proved identities.
-/

@[expose] public section

namespace WeightedCalderon.Profile

open Set Filter
open WeightedCalderon.WeakProblem WeightedCalderon.CompactTest
open scoped ContDiff Distributions InnerProductSpace

noncomputable section

variable {n : ℕ}

theorem actual_transformedResidual_identity (p : ℝ) (hp : 1 < p)
    (ell theta : Space (n + 2) × ℝ → ℝ) (C : SlowCoordinateControl 0 1 ell theta)
    (v : ℕ → Space (n + 2) × ℝ → ℝ) (hv : ∀ j, ContDiff ℝ ∞ (v j)) (M : ℕ)
    (c : Space (n + 2) → ℝ) (hc : ContDiff ℝ ∞ c)
    (h : ℝ) (hh : 0 < h) (hsmall : |h| < C.radius) (y : Space (n + 2))
    (hQ : normalizedGradientFamily 0 1 ell theta (finiteProfileFamily p hp v M)
      ((correctedFlattenInverse n p hp ell theta C h hh.ne' hsmall y, flattenInverse p (y 1 / h)), h) ≠ 0) :
    let x := correctedFlattenInverse n p hp ell theta C h hh.ne' hsmall y
    let s := flattenInverse p (y 1 / h)
    actualTransformedNonlinearScalar p hp ell theta C c h hh.ne' hsmall
      (actualRelativeAmplitude n p hp ell theta C v M h hh.ne' hsmall) y =
      independentApproximationResidual p h 0 1 c (amplitudeFamilyAt ell h) (amplitudeFamilyAt theta h)
        (profileFamilyAt (finiteProfileFamily p hp v M) h) (x, s) /
        (kappa p * (fderiv ℝ (correctedFlatten n p hp h ell theta) x).det * phaseRadius p hp s ^ (p - 1)) := by
  dsimp only
  let x := correctedFlattenInverse n p hp ell theta C h hh.ne' hsmall y
  let s := flattenInverse p (y 1 / h)
  let R := phaseRadius p hp s
  let f := actualRelativeAmplitude n p hp ell theta C v M h hh.ne' hsmall
  let ellh := amplitudeFamilyAt ell h
  let thetah := amplitudeFamilyAt theta h
  let Wh := profileFamilyAt (finiteProfileFamily p hp v M) h
  have hR : 0 < R := phaseRadius_pos p hp s
  have hs : approximationPhase h 1 thetah x = s := correctedFlatten_inverse_phase n p hp ell theta C h hh.ne' hsmall y
  have hx : correctedFlatten n p hp h ell theta x = y := correctedFlatten_right_inverse n p hp ell theta C h hh.ne' hsmall y
  have hfirst := congrArg (fun z : Space (n + 2) => z 0) hx
  rw [correctedFlatten_first n p hp h hh.ne', hs] at hfirst
  have harg : y 0 / h = approximationExponent h 0 ellh x + Real.log R := by
    rw [← hfirst]
    simp only [flattenShift, approximationExponent, amplitudeFamilyAt, waveCoordinate_apply]
    change (x 0 + h * ell (x, h) + h * Real.log R) / h = x 0 / h + ell (x, h) + Real.log R
    field_simp [hh.ne']
    <;> ring
  have hAmp0 : waveAmplitudePower p h 0 y / h = Real.exp ((p - 1) * (y 0 / h)) * h ^ (-p) := by
    have ht := approximationFluxFactor_eq_source p h hh (0 : Fin (n + 2)) (fun _ => 0) (fun _ => 0) y
    simpa only [approximationFluxFactor, approximationExponent, waveAmplitudePower, waveAmplitude,
      waveCoordinate_apply, add_zero, Real.exp_zero, one_mul] using ht
  have hRexp : Real.exp ((p - 1) * Real.log R) = R ^ (p - 1) := by
    rw [mul_comm, Real.exp_mul, Real.exp_log hR]
  have hAmp : waveAmplitudePower p h 0 y / h =
      Real.exp ((p - 1) * approximationExponent h 0 ellh x) * R ^ (p - 1) * h ^ (-p) := by
    rw [hAmp0, harg, mul_add, Real.exp_add, hRexp]
  have hellh : ContDiff ℝ ∞ ellh := by
    convert! C.ell_smooth.comp (contDiff_id.prodMk contDiff_const) using 1
  have hthetah : ContDiff ℝ ∞ thetah := by
    convert! C.theta_smooth.comp (contDiff_id.prodMk contDiff_const) using 1
  have hWh : ContDiff ℝ ∞ Wh := by
    convert! (finiteProfileFamily_contDiff p hp v hv M).comp (contDiff_id.prodMk contDiff_const) using 1
  have hQ' : normalizedApproximationGradient h 0 1 ellh thetah Wh (x, approximationPhase h 1 thetah x) ≠ 0 := by
    rw [hs]
    exact hQ
  have hdiv := divergence_flux_approximationWave_source p h hh 0 1 c ellh thetah Wh hc hellh hthetah hWh x hQ'
  rw [hs] at hdiv
  have hw : actualComposedRelativeWave p hp ell theta h f = approximationWave h 0 1 ellh thetah Wh :=
    (approximationWave_eq_composedRelativeWave n p hp ell theta C v M h hh.ne' hsmall).symm
  have hFlux : actualOriginalRelativeFlux p hp ell theta c h f =
      fun z => flux p (Real.exp (c z)) (gradient (approximationWave h 0 1 ellh thetah Wh) z) := by
    unfold actualOriginalRelativeFlux
    rw [hw]
  have hf : ContDiff ℝ ∞ f := actualRelativeAmplitude_contDiff n p hp ell theta C v hv M h hh.ne' hsmall
  have hne : (fderiv ℝ (correctedFlatten n p hp h ell theta) x).adjoint (relativeGradient 0 h f y) ≠ 0 := by
    rw [pulled_normalized_gradient_identity n p hp ell theta C v hv M h hh.ne' hsmall y]
    exact smul_ne_zero (inv_ne_zero hR.ne') hQ
  have hpi := actual_nonlinear_Piola_divergence p hp ell theta C c hc h hh hsmall f hf y hne
  dsimp only at hpi
  rw [hFlux, hdiv, hAmp] at hpi
  let P0 := independentApproximationResidual p h 0 1 c ellh thetah Wh (x, s)
  let N := actualTransformedNonlinearScalar p hp ell theta C c h hh.ne' hsmall f y
  let B0 := Real.exp (c x) * Real.exp ((p - 1) * approximationExponent h 0 ellh x) * h ^ (-p)
  have hB0 : B0 ≠ 0 := mul_ne_zero (mul_ne_zero (Real.exp_ne_zero _) (Real.exp_ne_zero _))
    (Real.rpow_pos_of_pos hh _).ne'
  have hscaled : (fderiv ℝ (correctedFlatten n p hp h ell theta) x).det⁻¹ * P0 = kappa p * R ^ (p - 1) * N := by
    apply mul_left_cancel₀ hB0
    convert! hpi using 1 <;> dsimp only [B0, P0, N] <;> ring
  have hj : (fderiv ℝ (correctedFlatten n p hp h ell theta) x).det ≠ 0 :=
    (correctedFlatten_det_pos n p hp ell theta C h hh.ne' hsmall x).ne'
  have hden : kappa p * (fderiv ℝ (correctedFlatten n p hp h ell theta) x).det * R ^ (p - 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (kappa_pos p hp).ne' hj) (Real.rpow_pos_of_pos hR _).ne'
  apply (eq_div_iff hden).mpr
  change N * (kappa p * (fderiv ℝ (correctedFlatten n p hp h ell theta) x).det * R ^ (p - 1)) = P0
  calc
    _ = (fderiv ℝ (correctedFlatten n p hp h ell theta) x).det * (kappa p * R ^ (p - 1) * N) := by ring
    _ = (fderiv ℝ (correctedFlatten n p hp h ell theta) x).det *
        ((fderiv ℝ (correctedFlatten n p hp h ell theta) x).det⁻¹ * P0) := congrArg (fun t => _ * t) hscaled.symm
    _ = P0 := by rw [← mul_assoc, mul_inv_cancel₀ hj, one_mul]

end

end WeightedCalderon.Profile
