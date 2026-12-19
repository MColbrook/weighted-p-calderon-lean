module

public import NormalizedWeakNonlinearEquation

/-!
# The genuine weak nonlinear coordinate equation for C¹ amplitudes

The flux transformation and test equivalence need only differentiability
of the amplitude. C¹ regularity additionally proves continuity and local
integrability of the actual fluxes. Thus the statements apply directly to
the finite-Sobolev regularity representative used in the fixed point.
-/

@[expose] public section

namespace WeightedCalderon.Profile

open MeasureTheory Set Filter
open WeightedCalderon.WeakProblem
open scoped ContDiff Distributions InnerProductSpace

noncomputable section

variable {n : ℕ}

theorem actual_relativeFlux_pushforward_of_differentiable (p : ℝ) (hp : 1 < p)
    (ell theta : Space (n + 2) × ℝ → ℝ) (C : SlowCoordinateControl 0 1 ell theta)
    (c : Space (n + 2) → ℝ) (h : ℝ) (hh : 0 < h) (hsmall : |h| < C.radius)
    (f : Space (n + 2) → ℝ) (hf : Differentiable ℝ f) (y : Space (n + 2)) :
    let x := correctedFlattenInverse n p hp ell theta C h hh.ne' hsmall y
    let A := fderiv ℝ (correctedFlatten n p hp h ell theta) x
    A.det⁻¹ • A (actualOriginalRelativeFlux p hp ell theta c h f x) =
      waveAmplitudePower p h 0 y • transformedFlux p (Real.exp (c x)) A.det A (relativeGradient 0 h f y) := by
  dsimp only
  let x := correctedFlattenInverse n p hp ell theta C h hh.ne' hsmall y
  let A := fderiv ℝ (correctedFlatten n p hp h ell theta) x
  have hF := correctedFlatten_contDiff n p hp h ell theta C.ell_smooth C.theta_smooth
  have hgrad := gradient_composedRelativeWave h hh.ne' 0 (correctedFlatten n p hp h ell theta) f x
    (hF.differentiable (by simp) x) (hf _)
  rw [correctedFlatten_right_inverse n p hp ell theta C h hh.ne' hsmall y] at hgrad
  change gradient (actualComposedRelativeWave p hp ell theta h f) x = _ at hgrad
  change A.det⁻¹ • A (flux p (Real.exp (c x)) (gradient (actualComposedRelativeWave p hp ell theta h f) x)) = _
  rw [hgrad]
  change A.det⁻¹ • A (flux p (Real.exp (c x)) (waveAmplitude h 0 y • A.adjoint (relativeGradient 0 h f y))) = _
  rw [flux_smul_of_pos p _ _ _ (waveAmplitude_pos h hh 0 y), flux_weight_smul_one]
  simp only [transformedFlux, waveAmplitudePower, map_smul, smul_smul]
  congr 1
  ring

theorem actual_relativeFlux_pushforward_function_of_differentiable (p : ℝ) (hp : 1 < p)
    (ell theta : Space (n + 2) × ℝ → ℝ) (C : SlowCoordinateControl 0 1 ell theta)
    (c : Space (n + 2) → ℝ) (h : ℝ) (hh : 0 < h) (hsmall : |h| < C.radius)
    (f : Space (n + 2) → ℝ) (hf : Differentiable ℝ f) :
    diffeomorphFluxPushforward (correctedFlattenHomeomorph n p hp ell theta C h hh.ne' hsmall)
      (actualOriginalRelativeFlux p hp ell theta c h f) =
      fun y => waveAmplitudePower p h 0 y • actualTransformedRelativeFlux p hp ell theta C c h hh.ne' hsmall f y := by
  funext y
  exact actual_relativeFlux_pushforward_of_differentiable p hp ell theta C c h hh hsmall f hf y

theorem actual_relativeFlux_weak_zero_iff_of_differentiable (p : ℝ) (hp : 1 < p)
    (ell theta : Space (n + 2) × ℝ → ℝ) (C : SlowCoordinateControl 0 1 ell theta)
    (c : Space (n + 2) → ℝ) (h : ℝ) (hh : 0 < h) (hsmall : |h| < C.radius)
    (f : Space (n + 2) → ℝ) (hf : Differentiable ℝ f)
    (Ω : TopologicalSpace.Opens (Space (n + 2))) :
    (∀ φ : SmoothTest (homeomorphPreimageTestDomain
        (correctedFlattenHomeomorph n p hp ell theta C h hh.ne' hsmall) Ω),
      (∫ x : Space (n + 2), ⟪actualOriginalRelativeFlux p hp ell theta c h f x,
        gradient (φ : Space (n + 2) → ℝ) x⟫_ℝ) = 0) ↔
    (∀ φ : SmoothTest Ω,
      (∫ y : Space (n + 2),
        ⟪waveAmplitudePower p h 0 y • actualTransformedRelativeFlux p hp ell theta C c h hh.ne' hsmall f y,
          gradient (φ : Space (n + 2) → ℝ) y⟫_ℝ) = 0) := by
  have hz := smoothTest_Piola_zero_iff
    (correctedFlattenHomeomorph n p hp ell theta C h hh.ne' hsmall)
    (correctedFlatten_contDiff n p hp h ell theta C.ell_smooth C.theta_smooth)
    (correctedFlattenInverse_contDiff n p hp ell theta C h hh.ne' hsmall)
    (correctedFlatten_det_pos n p hp ell theta C h hh.ne' hsmall) Ω
    (actualOriginalRelativeFlux p hp ell theta c h f)
  rwa [actual_relativeFlux_pushforward_function_of_differentiable p hp ell theta C c h hh hsmall f hf] at hz

theorem gradient_continuous_of_contDiff_one (f : Space (n + 2) → ℝ) (hf : ContDiff ℝ 1 f) :
    Continuous (gradient f) :=
  (InnerProductSpace.toDual ℝ (Space (n + 2))).symm.continuous.comp
    (hf.fderiv_right (m := 0) (by norm_num)).continuous

theorem relativeGradient_continuous_of_contDiff_one (h : ℝ) (a : Fin (n + 2))
    (f : Space (n + 2) → ℝ) (hf : ContDiff ℝ 1 f) : Continuous (relativeGradient a h f) := by
  have he : Continuous (fun _ : Space (n + 2) => EuclideanSpace.basisFun (Fin (n + 2)) ℝ a) := continuous_const
  have hc : Continuous (fun _ : Space (n + 2) => h) := continuous_const
  simpa only [relativeGradient, Pi.add_def, Pi.smul_def] using!
    (hf.continuous.smul he).add (hc.smul (gradient_continuous_of_contDiff_one f hf))

theorem actual_relativeFlux_locallyIntegrable_of_contDiff_one (p : ℝ) (hp : 1 < p)
    (ell theta : Space (n + 2) × ℝ → ℝ) (C : SlowCoordinateControl 0 1 ell theta)
    (c : Space (n + 2) → ℝ) (hc : ContDiff ℝ ∞ c)
    (h : ℝ) (hh : 0 < h) (hsmall : |h| < C.radius)
    (f : Space (n + 2) → ℝ) (hf : ContDiff ℝ 1 f) :
    LocallyIntegrable (actualOriginalRelativeFlux p hp ell theta c h f) volume ∧
      LocallyIntegrable (actualTransformedRelativeFlux p hp ell theta C c h hh.ne' hsmall f) volume ∧
      LocallyIntegrable (fun y => waveAmplitudePower p h 0 y •
        actualTransformedRelativeFlux p hp ell theta C c h hh.ne' hsmall f y) volume := by
  let X := correctedFlattenInverse n p hp ell theta C h hh.ne' hsmall
  let A := fun y => fderiv ℝ (correctedFlatten n p hp h ell theta) (X y)
  have hX : ContDiff ℝ ∞ X := correctedFlattenInverse_contDiff n p hp ell theta C h hh.ne' hsmall
  have hF := correctedFlatten_contDiff n p hp h ell theta C.ell_smooth C.theta_smooth
  have hA : ContDiff ℝ ∞ A := (hF.fderiv_right (by simp)).comp hX
  have hExp : ContDiff ℝ 1 (fun y : Space (n + 2) => Real.exp (waveCoordinate 0 y / h)) :=
    ((waveCoordinate (0 : Fin (n + 2))).contDiff.div_const h).exp
  have hu : ContDiff ℝ 1 (actualComposedRelativeWave p hp ell theta h f) :=
    (hExp.mul hf).comp (hF.of_le (by simp))
  have hOrig : Continuous (actualOriginalRelativeFlux p hp ell theta c h f) :=
    continuous_weighted_flux p hp _ _ hc.exp.continuous (gradient_continuous_of_contDiff_one _ hu)
  have hTrans : Continuous (actualTransformedRelativeFlux p hp ell theta C c h hh.ne' hsmall f) :=
    continuous_transformedFlux_field p hp (fun y => Real.exp (c (X y))) (fun y => (A y).det)
      (hc.comp hX).exp.continuous (contDiff_endomorphism_det n A hA).continuous A hA.continuous
      (relativeGradient 0 h f) (relativeGradient_continuous_of_contDiff_one h 0 f hf)
      (fun y => (correctedFlatten_det_pos n p hp ell theta C h hh.ne' hsmall (X y)).ne')
  have hPow : Differentiable ℝ (waveAmplitudePower p h (0 : Fin (n + 2))) :=
    fun y => (waveAmplitudePower_hasFDerivAt p h hh 0 y).differentiableAt
  exact ⟨hOrig.locallyIntegrable, hTrans.locallyIntegrable, (hPow.continuous.smul hTrans).locallyIntegrable⟩

theorem actual_normalized_nonlinear_weak_equation_iff_of_differentiable (p : ℝ) (hp : 1 < p)
    (ell theta : Space (n + 2) × ℝ → ℝ) (C : SlowCoordinateControl 0 1 ell theta)
    (c : Space (n + 2) → ℝ) (hc : ContDiff ℝ ∞ c)
    (h : ℝ) (hh : 0 < h) (hsmall : |h| < C.radius)
    (f : Space (n + 2) → ℝ) (hf : Differentiable ℝ f)
    (Ω : TopologicalSpace.Opens (Space (n + 2))) :
    (∀ φ : SmoothTest (homeomorphPreimageTestDomain
        (correctedFlattenHomeomorph n p hp ell theta C h hh.ne' hsmall) Ω),
      (∫ x : Space (n + 2), ⟪actualOriginalRelativeFlux p hp ell theta c h f x,
        gradient (φ : Space (n + 2) → ℝ) x⟫_ℝ) = 0) ↔
    NormalizedShiftedFluxTestPairings p h 0 Ω
      (fun y => kappa p * Real.exp (c (correctedFlattenInverse n p hp ell theta C h hh.ne' hsmall y)))
      (actualTransformedRelativeFlux p hp ell theta C c h hh.ne' hsmall f) := by
  let F := actualTransformedRelativeFlux p hp ell theta C c h hh.ne' hsmall f
  let q : Space (n + 2) → ℝ := fun y => kappa p * Real.exp
    (c (correctedFlattenInverse n p hp ell theta C h hh.ne' hsmall y))
  have hX := correctedFlattenInverse_contDiff n p hp ell theta C h hh.ne' hsmall
  have hκ : ContDiff ℝ ∞ (fun _ : Space (n + 2) => kappa p) := contDiff_const
  have hq : ContDiff ℝ ∞ q := hκ.mul (hc.comp hX).exp
  have hqn (y) : q y ≠ 0 := mul_ne_zero (kappa_pos p hp).ne' (Real.exp_ne_zero _)
  have h1 := actual_relativeFlux_weak_zero_iff_of_differentiable p hp ell theta C c h hh hsmall f hf Ω
  have h2 := vanishingFluxTestPairings_iff_smoothTests Ω (fun y => waveAmplitudePower p h 0 y • F y)
  exact (h1.trans h2.symm).trans
    ((vanishing_waveWeightedFlux_iff_shifted p h hh 0 Ω F).trans
      (shiftedFluxTestPairings_iff_normalized p h 0 Ω q hq hqn F))

end

end WeightedCalderon.Profile
