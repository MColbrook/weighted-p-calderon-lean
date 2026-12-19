module

public import WeakPiolaZeroDivergence
public import RelativeFluxPushforward
public import FluxContinuity

/-!
# Nonlinear weak Piola equation, including critical points

Both actual fluxes are continuous and locally integrable for every p>1.
The true compact-test change of variables does not differentiate the flux
and therefore covers 1<p<2 at zero gradients. This gives the literal
original-divergence / weighted-transformed-divergence equivalence.
-/

@[expose] public section

namespace WeightedCalderon.Profile

open MeasureTheory Set Filter
open WeightedCalderon.WeakProblem
open scoped ContDiff Distributions InnerProductSpace

noncomputable section

variable {n : ℕ}

def actualTransformedRelativeFlux (p : ℝ) (hp : 1 < p)
    (ell theta : Space (n + 2) × ℝ → ℝ) (C : SlowCoordinateControl 0 1 ell theta)
    (c : Space (n + 2) → ℝ) (h : ℝ) (hh : h ≠ 0) (hsmall : |h| < C.radius)
    (f : Space (n + 2) → ℝ) (y : Space (n + 2)) : Space (n + 2) :=
  let x := correctedFlattenInverse n p hp ell theta C h hh hsmall y
  let A := fderiv ℝ (correctedFlatten n p hp h ell theta) x
  transformedFlux p (Real.exp (c x)) A.det A (relativeGradient 0 h f y)

theorem continuous_transformedFlux_field {D : Type} [TopologicalSpace D] (p : ℝ) (hp : 1 < p)
    (γ j : D → ℝ) (hγ : Continuous γ) (hj : Continuous j)
    (A : D → Space (n + 2) →L[ℝ] Space (n + 2)) (hA : Continuous A)
    (Z : D → Space (n + 2)) (hZ : Continuous Z) (hjne : ∀ x, j x ≠ 0) :
    Continuous (fun x => transformedFlux p (γ x) (j x) (A x) (Z x)) := by
  have hAdj : Continuous (fun x => (A x).adjoint) := by
    convert! (endomorphismAdjointRealCLM n).continuous.comp hA using 1
  have harg : Continuous (fun x => (A x).adjoint (Z x)) := hAdj.clm_apply hZ
  have hflux : Continuous (fun x => flux p 1 ((A x).adjoint (Z x))) :=
    (continuous_flux_unit p hp).comp harg
  have hscalar : Continuous (fun x => γ x / j x) := hγ.div hj hjne
  have hvalue : Continuous (fun x => A x (flux p 1 ((A x).adjoint (Z x)))) := hA.clm_apply hflux
  have hprod : Continuous (fun x => (γ x / j x) • A x (flux p 1 ((A x).adjoint (Z x)))) :=
    hscalar.smul hvalue
  exact hprod

theorem actualTransformedRelativeFlux_continuous (p : ℝ) (hp : 1 < p)
    (ell theta : Space (n + 2) × ℝ → ℝ) (C : SlowCoordinateControl 0 1 ell theta)
    (c : Space (n + 2) → ℝ) (hc : ContDiff ℝ ∞ c)
    (h : ℝ) (hh : h ≠ 0) (hsmall : |h| < C.radius)
    (f : Space (n + 2) → ℝ) (hf : ContDiff ℝ ∞ f) :
    Continuous (actualTransformedRelativeFlux p hp ell theta C c h hh hsmall f) := by
  let X := correctedFlattenInverse n p hp ell theta C h hh hsmall
  let A := fun y => fderiv ℝ (correctedFlatten n p hp h ell theta) (X y)
  have hX : ContDiff ℝ ∞ X := correctedFlattenInverse_contDiff n p hp ell theta C h hh hsmall
  have hF := correctedFlatten_contDiff n p hp h ell theta C.ell_smooth C.theta_smooth
  have hA : ContDiff ℝ ∞ A := (hF.fderiv_right (by simp)).comp hX
  exact continuous_transformedFlux_field p hp (fun y => Real.exp (c (X y))) (fun y => (A y).det)
    (hc.comp hX).exp.continuous (contDiff_endomorphism_det n A hA).continuous A hA.continuous
    (relativeGradient 0 h f) (relativeGradient_contDiff h 0 f hf).continuous
    (fun y => (correctedFlatten_det_pos n p hp ell theta C h hh hsmall (X y)).ne')

theorem actual_relativeFlux_pushforward_function (p : ℝ) (hp : 1 < p)
    (ell theta : Space (n + 2) × ℝ → ℝ) (C : SlowCoordinateControl 0 1 ell theta)
    (c : Space (n + 2) → ℝ) (h : ℝ) (hh : 0 < h) (hsmall : |h| < C.radius)
    (f : Space (n + 2) → ℝ) (hf : ContDiff ℝ ∞ f) :
    diffeomorphFluxPushforward (correctedFlattenHomeomorph n p hp ell theta C h hh.ne' hsmall)
      (actualOriginalRelativeFlux p hp ell theta c h f) =
      fun y => waveAmplitudePower p h 0 y • actualTransformedRelativeFlux p hp ell theta C c h hh.ne' hsmall f y := by
  funext y
  exact actual_relativeFlux_pushforward p hp ell theta C c h hh hsmall f hf y

theorem actual_relativeFlux_weak_Piola_pairing (p : ℝ) (hp : 1 < p)
    (ell theta : Space (n + 2) × ℝ → ℝ) (C : SlowCoordinateControl 0 1 ell theta)
    (c : Space (n + 2) → ℝ) (h : ℝ) (hh : 0 < h) (hsmall : |h| < C.radius)
    (f : Space (n + 2) → ℝ) (hf : ContDiff ℝ ∞ f)
    (φ : Space (n + 2) → ℝ) (hφ : ContDiff ℝ ∞ φ) :
    (∫ y : Space (n + 2),
      ⟪waveAmplitudePower p h 0 y • actualTransformedRelativeFlux p hp ell theta C c h hh.ne' hsmall f y,
        gradient φ y⟫_ℝ) =
      ∫ x : Space (n + 2), ⟪actualOriginalRelativeFlux p hp ell theta c h f x,
        gradient (fun z => φ (correctedFlatten n p hp h ell theta z)) x⟫_ℝ := by
  have hi := corrected_integral_Piola_pairing n p hp ell theta C h hh.ne' hsmall
    (actualOriginalRelativeFlux p hp ell theta c h f) φ hφ
  rwa [actual_relativeFlux_pushforward_function p hp ell theta C c h hh hsmall f hf] at hi

theorem actual_relativeFlux_weak_zero_iff (p : ℝ) (hp : 1 < p)
    (ell theta : Space (n + 2) × ℝ → ℝ) (C : SlowCoordinateControl 0 1 ell theta)
    (c : Space (n + 2) → ℝ) (h : ℝ) (hh : 0 < h) (hsmall : |h| < C.radius)
    (f : Space (n + 2) → ℝ) (hf : ContDiff ℝ ∞ f)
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
  rwa [actual_relativeFlux_pushforward_function p hp ell theta C c h hh hsmall f hf] at hz

theorem actual_relativeFlux_locallyIntegrable (p : ℝ) (hp : 1 < p)
    (ell theta : Space (n + 2) × ℝ → ℝ) (C : SlowCoordinateControl 0 1 ell theta)
    (c : Space (n + 2) → ℝ) (hc : ContDiff ℝ ∞ c)
    (h : ℝ) (hh : 0 < h) (hsmall : |h| < C.radius)
    (f : Space (n + 2) → ℝ) (hf : ContDiff ℝ ∞ f) :
    LocallyIntegrable (actualOriginalRelativeFlux p hp ell theta c h f) volume ∧
      LocallyIntegrable (actualTransformedRelativeFlux p hp ell theta C c h hh.ne' hsmall f) volume ∧
      LocallyIntegrable (fun y => waveAmplitudePower p h 0 y •
        actualTransformedRelativeFlux p hp ell theta C c h hh.ne' hsmall f y) volume := by
  have hu : ContDiff ℝ ∞ (actualComposedRelativeWave p hp ell theta h f) :=
    (relativeWave_contDiff h 0 f hf).comp
      (correctedFlatten_contDiff n p hp h ell theta C.ell_smooth C.theta_smooth)
  have ht := actualTransformedRelativeFlux_continuous p hp ell theta C c hc h hh.ne' hsmall f hf
  have hPow : Differentiable ℝ (waveAmplitudePower p h (0 : Fin (n + 2))) :=
    fun y => (waveAmplitudePower_hasFDerivAt p h hh 0 y).differentiableAt
  exact ⟨locallyIntegrable_weighted_gradient_flux p hp _ _ hc.exp.continuous hu,
    ht.locallyIntegrable, (hPow.continuous.smul ht).locallyIntegrable⟩

end

end WeightedCalderon.Profile
