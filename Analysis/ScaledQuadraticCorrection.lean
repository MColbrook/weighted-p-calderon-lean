module

public import QuadraticCorrectionBound
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# An explicit uniform small-parameter correction bound

The threshold is a displayed positive expression in the proved inverse,
residual and nonlinear constants. A quadratic invariant ball suffices when
the rescaled residual has exponent at least three. The sharper fixed-point
bound preserves the exact residual exponent after the inverse loses one
power of the parameter. Analytic operator estimates remain explicit inputs.
-/

@[expose] public section

namespace WeightedCalderon.Nonlinear

noncomputable section

def correctionScaleThreshold (C D L δ : ℝ) : ℝ :=
  min 1 (min (δ / ((2 * C * D + 1) + 1))
    (1 / (2 * C * L * (2 * C * D + 1) + 1)))

theorem correctionScaleThreshold_pos (C D L δ : ℝ)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hL : 0 ≤ L) (hδ : 0 < δ) :
    0 < correctionScaleThreshold C D L δ := by
  unfold correctionScaleThreshold
  apply lt_min zero_lt_one
  apply lt_min
  · exact div_pos hδ (by positivity)
  · exact div_pos zero_lt_one (by positivity)

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

set_option maxHeartbeats 600000 in
theorem exists_scaled_quadratic_correction
    (C D L δ q h : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D) (hL : 0 ≤ L)
    (hδ : 0 < δ) (hq : 3 ≤ q) (hh : 0 < h)
    (hh0 : h ≤ correctionScaleThreshold C D L δ)
    (R : Y →L[ℝ] X) (N : X → Y) (f : Y)
    (hR : ‖R‖ ≤ C / h) (hf : ‖f‖ ≤ D * h ^ q) (hN0 : N 0 = 0)
    (hN : ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ δ → ∀ u v : X,
      ‖u‖ ≤ ρ → ‖v‖ ≤ ρ → ‖N u - N v‖ ≤ L * ρ * ‖u - v‖) :
    ∃ u : X, ‖u‖ ≤ (2 * C * D + 1) * h ^ 2 ∧
      ‖u‖ ≤ 2 * C * D * h ^ (q - 1) ∧ u = -R (f + N u) ∧
      ∀ v : X, ‖v‖ ≤ (2 * C * D + 1) * h ^ 2 →
        v = -R (f + N v) → v = u := by
  let A := 2 * C * D + 1
  let ρ := A * h ^ 2
  have hA : 0 < A := by dsimp [A]; positivity
  have hρ : 0 ≤ ρ := by dsimp [ρ]; positivity
  have hh1 : h ≤ 1 := hh0.trans (min_le_left _ _)
  have hhδ : h ≤ δ / (A + 1) :=
    hh0.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hhK : h ≤ 1 / (2 * C * L * A + 1) :=
    hh0.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hh2 : h ^ 2 ≤ h := by nlinarith
  have hρδ : ρ ≤ δ := by
    have hc : h * (A + 1) ≤ δ :=
      (le_div_iff₀ (by linarith : 0 < A + 1)).mp hhδ
    calc
      ρ = A * h ^ 2 := rfl
      _ ≤ A * h := mul_le_mul_of_nonneg_left hh2 hA.le
      _ ≤ δ := by nlinarith
  have hRf : ‖R f‖ ≤ C * D * h ^ (q - 1) := by
    calc
      ‖R f‖ ≤ ‖R‖ * ‖f‖ := R.le_opNorm _
      _ ≤ (C / h) * (D * h ^ q) := by
        exact mul_le_mul hR hf (norm_nonneg f) (div_nonneg hC hh.le)
      _ = C * D * h ^ (q - 1) := by
        rw [Real.rpow_sub_one hh.ne' q]
        ring
  have hpow : h ^ (q - 1) ≤ h ^ 2 := by
    have hhpow := Real.rpow_le_rpow_of_exponent_ge hh hh1
      (show (2 : ℝ) ≤ q - 1 by linarith)
    simpa only [Real.rpow_ofNat] using hhpow
  have hdata : ‖R f‖ ≤ ρ / 2 := by
    have hb := hRf.trans (mul_le_mul_of_nonneg_left hpow (mul_nonneg hC hD))
    dsimp [ρ, A]
    nlinarith [sq_nonneg h]
  have hhalf : C * L * A * h ≤ 1 / 2 := by
    have hK : 0 < 2 * C * L * A + 1 := by positivity
    have hc := (le_div_iff₀ hK).mp hhK
    nlinarith
  have hsmall : ‖R‖ * L * ρ ≤ 1 / 2 := by
    calc
      ‖R‖ * L * ρ ≤ (C / h) * L * ρ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hR hL) hρ
      _ = C * L * A * h := by
        dsimp [ρ]
        field_simp
        <;> ring
      _ ≤ 1 / 2 := hhalf
  obtain ⟨u, hu, hub, heq, huniq⟩ :=
    exists_unique_quadratic_correction_with_norm R N f ρ L hρ hN0 hdata hsmall
      (hN ρ hρ hρδ)
  refine ⟨u, hu, ?_, heq, huniq⟩
  exact (hub.trans (mul_le_mul_of_nonneg_left hRf (by norm_num))).trans_eq (by ring)


end

end WeightedCalderon.Nonlinear
