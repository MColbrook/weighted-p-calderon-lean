module

public import Mathlib
public import NumeralContext

public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Asymptotics
public import Mathlib.Tactic

/-!
# Fourier construction for the inhomogeneous Cauchy--Riemann equation

The operator below is the actual real Frechet derivative in two fixed
directions. The frequency formula is differentiated using Mathlib's
Fourier-integral derivative theorem (David Loeffler, Jan Toelstede and
Mathlib contributors, Apache-2.0). Integrability estimates are explicit
proof obligations; no CR solution or local inverse is postulated.
-/

@[expose] public section

namespace WeightedCalderon.CR

open MeasureTheory
open scoped FourierTransform RealInnerProductSpace ContDiff

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

def dbar (e₁ e₂ : V) (u : V → ℂ) (x : V) : ℂ :=
  fderiv ℝ u x e₁ + Complex.I * fderiv ℝ u x e₂

def frequencySymbol (e₁ e₂ ξ : V) : ℂ :=
  -(2 * Real.pi * Complex.I) * ((inner ℝ ξ e₁ : ℂ) + Complex.I * (inner ℝ ξ e₂ : ℂ))

def inverseFrequency (e₁ e₂ : V) (f : V → ℂ) (ξ : V) : ℂ :=
  f ξ / frequencySymbol e₁ e₂ ξ

theorem fourier_add_integrable (f g : V → ℂ) (hf : Integrable f) (hg : Integrable g) (x : V) :
    𝓕 (fun ξ => f ξ + g ξ) x = 𝓕 f x + 𝓕 g x := by
  rw [Real.fourier_eq, Real.fourier_eq, Real.fourier_eq]
  simp_rw [smul_add]
  exact integral_add ((Real.fourierIntegral_convergent_iff x).2 hf)
    ((Real.fourierIntegral_convergent_iff x).2 hg)

theorem fourier_const_mul (f : V → ℂ) (c : ℂ) (x : V) :
    𝓕 (fun ξ => c * f ξ) x = c * 𝓕 f x := by
  rw [Real.fourier_eq, Real.fourier_eq]
  simp only [Circle.smul_def, smul_eq_mul]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with ξ
  ring

theorem integrable_fourier_derivative_field (g : V → ℂ) (hg : Integrable g)
    (hξg : Integrable (fun ξ => ‖ξ‖ * ‖g ξ‖)) :
    Integrable (VectorFourier.fourierSMulRight (innerSL ℝ) g) := by
  have hbound := hξg.const_mul (2 * Real.pi * ‖(innerSL ℝ : V →L[ℝ] V →L[ℝ] ℝ)‖)
  apply hbound.mono' hg.aestronglyMeasurable.fourierSMulRight
  filter_upwards with ξ
  simpa only [mul_assoc] using VectorFourier.norm_fourierSMulRight_le (innerSL ℝ) g ξ

/-- The literal Fourier integral solves the actual first-order equation
whenever its frequency product and necessary integrability are established. -/
theorem dbar_fourier (e₁ e₂ : V) (f g : V → ℂ) (hg : Integrable g)
    (hξg : Integrable (fun ξ => ‖ξ‖ * ‖g ξ‖))
    (hprod : (fun ξ => frequencySymbol e₁ e₂ ξ * g ξ) =ᵐ[volume] f) (x : V) :
    dbar e₁ e₂ (𝓕 g) x = 𝓕 f x := by
  let D := VectorFourier.fourierSMulRight (innerSL ℝ) g
  have hD : Integrable D := integrable_fourier_derivative_field g hg hξg
  have h₁ : Integrable (fun ξ => D ξ e₁) :=
    (ContinuousLinearMap.apply ℝ ℂ e₁).integrable_comp hD
  have h₂ : Integrable (fun ξ => D ξ e₂) :=
    (ContinuousLinearMap.apply ℝ ℂ e₂).integrable_comp hD
  have hs : (fun ξ => D ξ e₁ + Complex.I * D ξ e₂) =
      (fun ξ => frequencySymbol e₁ e₂ ξ * g ξ) := by
    funext ξ
    dsimp only [D, frequencySymbol]
    simp only [VectorFourier.fourierSMulRight_apply, innerSL_apply_apply ℝ,
      Complex.real_smul, smul_eq_mul]
    ring
  have hd := (Real.hasFDerivAt_fourier hg hξg x).fderiv
  unfold dbar
  rw [hd, Real.fourier_continuousLinearMap_apply hD, Real.fourier_continuousLinearMap_apply hD]
  calc
    _ = 𝓕 (fun ξ => D ξ e₁ + Complex.I * D ξ e₂) x := by
      rw [fourier_add_integrable _ _ h₁ (h₂.const_mul Complex.I), fourier_const_mul]
    _ = 𝓕 (fun ξ => frequencySymbol e₁ e₂ ξ * g ξ) x := by rw [hs]
    _ = _ := Real.fourier_congr_ae hprod x

/-- Every polynomial frequency moment is sufficient for genuine C-infinity
smoothness of the explicitly constructed Fourier integral. -/
theorem fourier_contDiff_of_moments (g : V → ℂ)
    (hm : ∀ n : ℕ, Integrable (fun ξ => ‖ξ‖ ^ n * ‖g ξ‖)) :
    ContDiff ℝ ∞ (𝓕 g) :=
  Real.contDiff_fourier (fun n _ => hm n)

end

end WeightedCalderon.CR
