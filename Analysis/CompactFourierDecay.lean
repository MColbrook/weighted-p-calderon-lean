module

public import NumeralContext
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-!
# Actual rapid decay of compact smooth oscillatory integrals

This reuses Mathlib's kernel-checked Fourier transform on Schwartz space
(Sebastien Gouezel and Moritz Doll, Apache-2.0) and its rapid decay theorem.
The output is the actual Fourier integral evaluated on a nonzero frequency
ray divided by h. It is an ingredient for the source's smoothing comparison;
it does not identify a critical weighted boundary form with a native global
Dirichlet energy or assert that its remainder kernel is smooth.
Author: Codex AI.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace WeightedCalderon.BoundaryRapid

open MeasureTheory
open scoped ContDiff FourierTransform SchwartzMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

set_option backward.isDefEq.respectTransparency false

theorem schwartz_fourier_scaled_rapid (f : SchwartzMap E ℂ) (ξ : E) (hξ : ξ ≠ 0) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h →
      ‖(𝓕 (f : E → ℂ)) (h⁻¹ • ξ)‖ ≤ C * h ^ N := by
  let g : SchwartzMap E ℂ := 𝓕 f
  obtain ⟨A, hA, hDecay⟩ := g.decay N 0
  have hξN : 0 < ‖ξ‖ ^ N := pow_pos (norm_pos_iff.mpr hξ) N
  refine ⟨A / ‖ξ‖ ^ N, div_pos hA hξN, fun h hh ↦ ?_⟩
  change ‖g (h⁻¹ • ξ)‖ ≤ _
  have hhN : 0 < h ^ N := pow_pos hh N
  have hnorm : ‖h⁻¹ • ξ‖ ^ N = ‖ξ‖ ^ N / h ^ N := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hh), mul_pow, inv_pow]
    ring
  have hd := hDecay (h⁻¹ • ξ)
  rw [norm_iteratedFDeriv_zero, hnorm, div_mul_eq_mul_div] at hd
  have hd' := (div_le_iff₀ hhN).mp hd
  calc
    ‖g (h⁻¹ • ξ)‖ ≤ (A * h ^ N) / ‖ξ‖ ^ N := by
      apply (le_div_iff₀ hξN).mpr
      nlinarith only [hd']
    _ = (A / ‖ξ‖ ^ N) * h ^ N := by ring

theorem smooth_compact_fourier_scaled_rapid (f : E → ℂ) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (ξ : E) (hξ : ξ ≠ 0) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h →
      ‖(𝓕 f) (h⁻¹ • ξ)‖ ≤ C * h ^ N :=
  schwartz_fourier_scaled_rapid (hc.toSchwartzMap hf) ξ hξ N

end WeightedCalderon.BoundaryRapid
