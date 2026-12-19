module

public import C1RelativeGradientAdjoint
public import SmoothBoundedMultiplier

/-!
# Actual relative-gradient identity under semiclassical rescaling

For the true C¹ representative u in the rescaled variable Y, the physical
amplitude g(y)=u(y/h) satisfies Z_h(g)(hY)=Z_1(u)(Y). Both gradients are
Mathlib's actual gradients, not prescribed derivative data.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.Profile

open WeightedCalderon.WeakProblem WeightedCalderon.CompactTest
open scoped ContDiff

variable {n : ℕ}

def amplitudeRescale (h : ℝ) (u : Space n → ℝ) (y : Space n) : ℝ := u (h⁻¹ • y)

theorem amplitudeRescale_contDiff (h : ℝ) {r : WithTop ℕ∞}
    (u : Space n → ℝ) (hu : ContDiff ℝ r u) : ContDiff ℝ r (amplitudeRescale h u) := by
  have hconst : ContDiff ℝ r (fun _ : Space n => h⁻¹) := contDiff_const
  exact hu.comp (hconst.smul contDiff_id)

theorem relativeGradient_amplitudeRescale_at_smul (h : ℝ) (hh : h ≠ 0)
    (a : Fin n) (u : Space n → ℝ) (hu : ContDiff ℝ 1 u) (Y : Space n) :
    relativeGradient a h (amplitudeRescale h u) (h • Y) = relativeGradient a 1 u Y := by
  have hcancel : h⁻¹ • (h • Y) = Y := by rw [smul_smul, inv_mul_cancel₀ hh, one_smul]
  ext i
  have hD : coordinateDerivative i (amplitudeRescale h u) (h • Y) =
      h⁻¹ * coordinateDerivative i u Y := by
    unfold amplitudeRescale
    rw [coordinateDerivative_smul_argument i h⁻¹ u (hu.differentiable (by norm_num)) (h • Y), hcancel]
  rw [relativeGradient_coordinate_eq, relativeGradient_coordinate_eq, hD]
  simp only [amplitudeRescale, hcancel, one_mul]
  field_simp [hh]
  <;> ring

theorem relativeGradient_amplitudeRescale (h : ℝ) (hh : h ≠ 0)
    (a : Fin n) (u : Space n → ℝ) (hu : ContDiff ℝ 1 u) (y : Space n) :
    relativeGradient a h (amplitudeRescale h u) y = relativeGradient a 1 u (h⁻¹ • y) := by
  have heq := relativeGradient_amplitudeRescale_at_smul h hh a u hu (h⁻¹ • y)
  simpa only [smul_smul, mul_inv_cancel₀ hh, one_smul] using heq

end WeightedCalderon.Profile
