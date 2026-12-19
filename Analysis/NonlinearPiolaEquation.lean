module

public import RelativeFluxPushforward
public import ActualNonlinearVariation

/-!
# The actual nonlinear exponential wave equation and Piola transformation

The pushforward flux is computed from the actual gradient and genuine
positive homogeneity of the p-flux. Its actual divergence gives the
normalized transformed nonlinear equation wherever the gradient is
nonzero. No coordinate or divergence bridge is assumed.
-/

@[expose] public section

namespace WeightedCalderon.Profile

open Set Filter
open WeightedCalderon.WeakProblem WeightedCalderon.CompactTest
open scoped ContDiff Distributions InnerProductSpace

noncomputable section

variable {n : ℕ}

theorem actual_nonlinear_Piola_divergence (p : ℝ) (hp : 1 < p)
    (ell theta : Space (n + 2) × ℝ → ℝ) (C : SlowCoordinateControl 0 1 ell theta)
    (c : Space (n + 2) → ℝ) (hc : ContDiff ℝ ∞ c)
    (h : ℝ) (hh : 0 < h) (hsmall : |h| < C.radius)
    (f : Space (n + 2) → ℝ) (hf : ContDiff ℝ ∞ f) (y : Space (n + 2))
    (hne : (fderiv ℝ (correctedFlatten n p hp h ell theta)
      (correctedFlattenInverse n p hp ell theta C h hh.ne' hsmall y)).adjoint (relativeGradient 0 h f y) ≠ 0) :
    let x := correctedFlattenInverse n p hp ell theta C h hh.ne' hsmall y
    let A := fderiv ℝ (correctedFlatten n p hp h ell theta) x
    A.det⁻¹ * euclideanDivergence (actualOriginalRelativeFlux p hp ell theta c h f) x =
      (waveAmplitudePower p h 0 y / h) * (kappa p * Real.exp (c x)) *
        actualTransformedNonlinearScalar p hp ell theta C c h hh.ne' hsmall f y := by
  dsimp only
  let X := correctedFlattenInverse n p hp ell theta C h hh.ne' hsmall
  let A := fun z => fderiv ℝ (correctedFlatten n p hp h ell theta) (X z)
  let γ := fun z => Real.exp (c (X z))
  let j := fun z => (A z).det
  let V := fun z => transformedFlux p (γ z) (j z) (A z) (relativeGradient 0 h f z)
  have hX : ContDiff ℝ ∞ X := correctedFlattenInverse_contDiff n p hp ell theta C h hh.ne' hsmall
  have hF : ContDiff ℝ ∞ (correctedFlatten n p hp h ell theta) :=
    correctedFlatten_contDiff n p hp h ell theta C.ell_smooth C.theta_smooth
  have hA : ContDiff ℝ ∞ A := (hF.fderiv_right (by simp)).comp hX
  have hγ : ContDiff ℝ ∞ γ := (hc.comp hX).exp
  have hj : ContDiff ℝ ∞ j := contDiff_endomorphism_det n A hA
  have hjne : j y ≠ 0 := (correctedFlatten_det_pos n p hp ell theta C h hh.ne' hsmall (X y)).ne'
  have hZ : ContDiff ℝ ∞ (fun z : Space (n + 2) × ℝ => relativeGradient 0 h f z.1) :=
    (relativeGradient_contDiff h 0 f hf).comp contDiff_fst
  have hV : ContDiffAt ℝ ∞ V y := by
    have ht := parameterizedTransformedFlux_contDiffAt p γ j hγ hj A hA _ hZ (y, 0) hjne hne
    convert! ht.comp y (contDiffAt_id.prodMk contDiffAt_const) using 1
  have hu : ContDiff ℝ ∞ (actualComposedRelativeWave p hp ell theta h f) :=
    (relativeWave_contDiff h 0 f hf).comp hF
  have hgrad := gradient_composedRelativeWave h hh.ne' 0 (correctedFlatten n p hp h ell theta) f (X y)
    (hF.differentiable (by simp) _) (hf.differentiable (by simp) _)
  rw [correctedFlatten_right_inverse n p hp ell theta C h hh.ne' hsmall y] at hgrad
  change gradient (actualComposedRelativeWave p hp ell theta h f) (X y) = _ at hgrad
  have hgradne : gradient (actualComposedRelativeWave p hp ell theta h f) (X y) ≠ 0 := by
    rw [hgrad]
    exact smul_ne_zero (waveAmplitude_pos h hh 0 y).ne' hne
  have hflux : ContDiffAt ℝ ∞ (fun x => flux p 1 (gradient (actualComposedRelativeWave p hp ell theta h f) x)) (X y) := by
    convert! (contDiffAt_flux p 1 _ hgradne).comp (X y) (gradient_contDiff _ hu).contDiffAt using 1
  have hOrig : DifferentiableAt ℝ (actualOriginalRelativeFlux p hp ell theta c h f) (X y) := by
    convert! (hc.exp.contDiffAt.smul hflux).differentiableAt (by simp) using 1
    funext x
    exact flux_weight_smul_one p (Real.exp (c x)) _
  have hpi := correctedFluxPushforward_divergence n p hp ell theta C h hh.ne' hsmall
    (actualOriginalRelativeFlux p hp ell theta c h f) y hOrig
  have hpush : (fun z => ((A z).det)⁻¹ • A z (actualOriginalRelativeFlux p hp ell theta c h f (X z))) =
      fun z => waveAmplitudePower p h 0 z • V z := by
    funext z
    exact actual_relativeFlux_pushforward p hp ell theta C c h hh hsmall f hf z
  change euclideanDivergence (fun z => ((A z).det)⁻¹ • A z
    (actualOriginalRelativeFlux p hp ell theta c h f (X z))) y = _ at hpi
  rw [hpush, divergence_scalar_smul _ V y
    (waveAmplitudePower_hasFDerivAt p h hh 0 y).differentiableAt (hV.differentiableAt (by simp)),
    inner_gradient_left, (waveAmplitudePower_hasFDerivAt p h hh 0 y).fderiv] at hpi
  simp only [smul_apply, smul_eq_mul, waveCoordinate_apply] at hpi
  rw [← hpi]
  change ((p - 1) / h * waveAmplitudePower p h 0 y) * V y 0 +
      waveAmplitudePower p h 0 y * euclideanDivergence V y =
    (waveAmplitudePower p h 0 y / h) * (kappa p * γ y) *
      ((kappa p * γ y)⁻¹ * (h * euclideanDivergence V y + (p - 1) * V y 0))
  have hγne : γ y ≠ 0 := Real.exp_ne_zero _
  field_simp [hh.ne', (kappa_pos p hp).ne', hγne]
  <;> ring

end

end WeightedCalderon.Profile
