module

public import QuadraticCorrection

/-!
# The constructed correction obeys the sharp data-size bound

This strengthens the already checked Banach-ball conclusion:
the solution norm is at most twice the norm of the linear correction.
Consequently a larger invariant ball does not lose the exact asymptotic
order supplied by the actual residual and right inverse.
-/

@[expose] public section

namespace WeightedCalderon.Nonlinear

noncomputable section

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem exists_unique_quadratic_correction_with_norm
    (R : Y →L[ℝ] X) (N : X → Y) (f : Y) (ρ L : ℝ)
    (hρ : 0 ≤ ρ) (hN0 : N 0 = 0)
    (hdata : ‖R f‖ ≤ ρ / 2)
    (hsmall : ‖R‖ * L * ρ ≤ 1 / 2)
    (hN : ∀ u v : X, ‖u‖ ≤ ρ → ‖v‖ ≤ ρ →
      ‖N u - N v‖ ≤ L * ρ * ‖u - v‖) :
    ∃ u : X, ‖u‖ ≤ ρ ∧ ‖u‖ ≤ 2 * ‖R f‖ ∧
      u = -R (f + N u) ∧
      ∀ v : X, ‖v‖ ≤ ρ → v = -R (f + N v) → v = u := by
  obtain ⟨u, hu, heq, huniq⟩ :=
    exists_unique_quadratic_correction R N f ρ L hρ hN0 hdata hsmall hN
  have hn : ‖N u‖ ≤ L * ρ * ‖u‖ := by
    simpa only [hN0, sub_zero, norm_zero] using hN u 0 hu (by simpa using hρ)
  have hRn : ‖R (N u)‖ ≤ (1 / 2 : ℝ) * ‖u‖ := by
    calc
      _ ≤ ‖R‖ * ‖N u‖ := R.le_opNorm _
      _ ≤ ‖R‖ * (L * ρ * ‖u‖) :=
        mul_le_mul_of_nonneg_left hn (norm_nonneg R)
      _ = (‖R‖ * L * ρ) * ‖u‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsmall (norm_nonneg u)
  have hbound : ‖u‖ ≤ 2 * ‖R f‖ := by
    have hh : ‖u‖ ≤ ‖R f‖ + ‖R (N u)‖ := by
      calc
        ‖u‖ = ‖R f + R (N u)‖ := by simpa only [map_add, norm_neg] using congrArg norm heq
        _ ≤ _ := norm_add_le _ _
    linarith
  exact ⟨u, hu, hbound, heq, huniq⟩


end

end WeightedCalderon.Nonlinear
