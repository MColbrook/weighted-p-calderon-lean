module

public import FluxDerivative

/-!
# Strict monotonicity of the actual weighted nonlinear flux

The forward-problem uniqueness argument in the manuscript uses strict
monotonicity for every `p > 1`, including critical gradient vectors. The proof
below uses Cauchy--Schwarz, strict monotonicity of positive real powers, and
the actual flux definition already differentiated in `FluxDerivative`.
It does not assume convexity or monotonicity of the flux.
-/

@[expose] public section

namespace WeightedCalderon

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E]

/-- The radial power identity holds also at zero when `p > 1`. -/
theorem norm_rpow_sub_two_mul_norm (p : ℝ) (hp : 1 < p) (a : E) :
    ‖a‖ ^ (p - 2) * ‖a‖ = ‖a‖ ^ (p - 1) := by
  have hne : p - 2 + 1 ≠ 0 := by linarith
  have hq : p - 2 + 1 = p - 1 := by ring
  simpa only [hq] using (Real.rpow_add_one' (norm_nonneg a) hne).symm

variable [InnerProductSpace ℝ E]

/-- Exact radial/angular decomposition of the flux monotonicity expression. -/
theorem flux_monotonicity_decomposition (p γ : ℝ) (hp : 1 < p) (a b : E) :
    ⟪a - b, flux p γ a - flux p γ b⟫_ℝ =
      γ * ((‖a‖ - ‖b‖) * (‖a‖ ^ (p - 1) - ‖b‖ ^ (p - 1)) +
        (‖a‖ ^ (p - 2) + ‖b‖ ^ (p - 2)) * (‖a‖ * ‖b‖ - ⟪a, b⟫_ℝ)) := by
  have hcomm : ⟪b, a⟫_ℝ = ⟪a, b⟫_ℝ := real_inner_comm _ _
  simp only [flux, inner_sub_left, inner_sub_right, inner_smul_right,
    real_inner_self_eq_norm_sq, hcomm]
  rw [← norm_rpow_sub_two_mul_norm p hp a,
    ← norm_rpow_sub_two_mul_norm p hp b]
  ring

/-- Strict monotonicity of the weighted flux, with either vector allowed to
be zero. This supplies the pointwise step in weak Dirichlet uniqueness. -/
theorem flux_strict_monotone (p γ : ℝ) (hp : 1 < p) (hγ : 0 < γ)
    (a b : E) (hab : a ≠ b) :
    0 < ⟪a - b, flux p γ a - flux p γ b⟫_ℝ := by
  by_cases hn : ‖a‖ = ‖b‖
  · have ha : a ≠ 0 := by
      intro ha0
      have hb0 : b = 0 := norm_eq_zero.mp (by simpa only [ha0, norm_zero] using hn.symm)
      exact hab (ha0.trans hb0.symm)
    have hc : 0 < γ * ‖a‖ ^ (p - 2) :=
      mul_pos hγ (Real.rpow_pos_of_pos (norm_pos_iff.mpr ha) _)
    have hdiff : flux p γ a - flux p γ b = (γ * ‖a‖ ^ (p - 2)) • (a - b) := by
      simp only [flux, ← hn, smul_sub]
    rw [hdiff, inner_smul_right, real_inner_self_eq_norm_sq]
    exact mul_pos hc (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hab)))
  · have hrad : 0 < (‖a‖ - ‖b‖) * (‖a‖ ^ (p - 1) - ‖b‖ ^ (p - 1)) := by
      rcases lt_or_gt_of_ne hn with hlt | hgt
      · exact mul_pos_of_neg_of_neg (sub_neg.mpr hlt)
          (sub_neg.mpr (Real.rpow_lt_rpow (norm_nonneg a) hlt (sub_pos.mpr hp)))
      · exact mul_pos (sub_pos.mpr hgt)
          (sub_pos.mpr (Real.rpow_lt_rpow (norm_nonneg b) hgt (sub_pos.mpr hp)))
    have hang : 0 ≤
        (‖a‖ ^ (p - 2) + ‖b‖ ^ (p - 2)) * (‖a‖ * ‖b‖ - ⟪a, b⟫_ℝ) :=
      mul_nonneg (add_nonneg (Real.rpow_nonneg (norm_nonneg a) _)
        (Real.rpow_nonneg (norm_nonneg b) _)) (sub_nonneg.mpr (real_inner_le_norm a b))
    rw [flux_monotonicity_decomposition p γ hp]
    exact mul_pos hγ (add_pos_of_pos_of_nonneg hrad hang)

/-- Nonnegative monotonicity without a distinct-vector hypothesis. -/
theorem flux_monotone (p γ : ℝ) (hp : 1 < p) (hγ : 0 < γ) (a b : E) :
    0 ≤ ⟪a - b, flux p γ a - flux p γ b⟫_ℝ := by
  by_cases hab : a = b
  · simp only [hab, sub_self, inner_zero_left, le_refl]
  · exact (flux_strict_monotone p γ hp hγ a b hab).le

/-- Vanishing of the monotonicity integrand forces equal gradients. -/
theorem flux_monotonicity_eq_zero_iff (p γ : ℝ) (hp : 1 < p) (hγ : 0 < γ)
    (a b : E) :
    ⟪a - b, flux p γ a - flux p γ b⟫_ℝ = 0 ↔ a = b := by
  constructor
  · intro hzero
    by_contra hab
    exact (ne_of_gt (flux_strict_monotone p γ hp hγ a b hab)) hzero
  · rintro rfl
    simp only [sub_self, inner_zero_left]

/-- Injectivity of the actual constitutive flux law for each positive weight. -/
theorem flux_injective (p γ : ℝ) (hp : 1 < p) (hγ : 0 < γ) :
    Function.Injective (flux p γ : E → E) := by
  intro a b hab
  apply (flux_monotonicity_eq_zero_iff p γ hp hγ a b).mp
  simp only [hab, sub_self, inner_zero_right]

end WeightedCalderon
