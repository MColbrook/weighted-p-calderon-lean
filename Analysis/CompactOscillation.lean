module

public import CompactFourierDecay

/-!
# Rapid decay for the literal compact oscillatory integral

The exponential phase is exactly exp(-i <x,xi>/h). Its Fourier normalization
and the nonzero rescaled frequency are proved. The input is an actual smooth
compact function, so no decay certificate is assumed. This provides a true
smoothing-kernel ingredient; its identification with a particular physical
boundary form and the measured-wave normal-jet recursion are separate work.
Author: Codex AI. Reuses Mathlib's exact Fourier
integral formula and the attributed Schwartz Fourier decay proof.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace WeightedCalderon.BoundaryRapid

open MeasureTheory
open scoped ContDiff FourierTransform InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

set_option backward.isDefEq.respectTransparency false

def compactOscillatoryIntegral (f : E → ℂ) (ξ : E) (h : ℝ) : ℂ :=
  ∫ x, Complex.exp (((-(⟪x,ξ⟫_ℝ / h) : ℝ) : ℂ) * Complex.I) * f x

theorem compactOscillatoryIntegral_eq_fourier (f : E → ℂ) (ξ : E) (h : ℝ) (hh : h ≠ 0) :
    compactOscillatoryIntegral f ξ h = (𝓕 f) (h⁻¹ • ((2 * Real.pi)⁻¹ • ξ)) := by
  rw [Real.fourier_eq']
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  have hphase : -2 * Real.pi * ⟪x, h⁻¹ • ((2 * Real.pi)⁻¹ • ξ)⟫_ℝ =
      -(⟪x,ξ⟫_ℝ / h) := by
    simp only [real_inner_smul_right]
    field_simp [hh, Real.pi_ne_zero]
    <;> ring
  change Complex.exp (((-(⟪x,ξ⟫_ℝ / h) : ℝ) : ℂ) * Complex.I) * f x =
    Complex.exp (((-2 * Real.pi * ⟪x, h⁻¹ • ((2 * Real.pi)⁻¹ • ξ)⟫_ℝ : ℝ) : ℂ) * Complex.I) * f x
  rw [hphase]

theorem smooth_compact_oscillatory_rapid (f : E → ℂ) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (ξ : E) (hξ : ξ ≠ 0) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h →
      ‖compactOscillatoryIntegral f ξ h‖ ≤ C * h ^ N := by
  have hpi : (2 * Real.pi)⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  have hη : (2 * Real.pi)⁻¹ • ξ ≠ 0 := smul_ne_zero hpi hξ
  obtain ⟨C,hC,hbound⟩ := smooth_compact_fourier_scaled_rapid f hf hc ((2 * Real.pi)⁻¹ • ξ) hη N
  refine ⟨C,hC,fun h hh ↦ ?_⟩
  rw [compactOscillatoryIntegral_eq_fourier f ξ h hh.ne']
  exact hbound h hh

end WeightedCalderon.BoundaryRapid
