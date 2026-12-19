module

public import WeightedGradientSpace

/-!
# Actual L2 convergence and weak/strong Hilbert pairings

These are kernel-checked measure/Hilbert lemmas used below for the actual
localised supporting-plane coefficients. The L2 conclusion follows from
Bochner dominated convergence and the actual L2 inner-product integral.
-/

@[expose] public section

namespace WeightedCalderon

open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal

variable {X E : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem l2_norm_sq_sub_eq_integral (F G : Lp E 2 μ) :
    ‖F - G‖ ^ 2 = ∫ x, ‖F x - G x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub F G] with x hx
  simp only [Pi.sub_apply] at hx
  rw [hx, real_inner_self_eq_norm_sq]

/-- Actual dominated L2 convergence with a genuinely integrable square
majorant, without boundedness or a finite-measure assumption. -/
theorem tendsto_L2_of_ae_tendsto_dominated
    (F : ℕ → Lp E 2 μ) (G : Lp E 2 μ) (B : X → ℝ)
    (hB : ∀ᵐ x ∂μ, 0 ≤ B x) (hBi : Integrable (fun x => B x ^ 2) μ)
    (hF : ∀ᶠ n in atTop, ∀ᵐ x ∂μ, ‖F n x‖ ≤ B x) (hG : ∀ᵐ x ∂μ, ‖G x‖ ≤ B x)
    (hpoint : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (G x))) :
    Tendsto F atTop (𝓝 G) := by
  have hlim : Tendsto (fun n => ∫ x, ‖F n x - G x‖ ^ 2 ∂μ) atTop (𝓝 0) := by
    have hlim' : Tendsto (fun n => ∫ x, ‖F n x - G x‖ ^ 2 ∂μ) atTop
        (𝓝 (∫ _ : X, (0 : ℝ) ∂μ)) := by
      apply tendsto_integral_filter_of_dominated_convergence (fun x => (2 * B x) ^ 2)
      · exact Filter.Eventually.of_forall fun n =>
          (((Lp.memLp (F n)).aestronglyMeasurable.sub (Lp.memLp G).aestronglyMeasurable).norm.pow 2)
      · filter_upwards [hF] with n hn
        filter_upwards [hn, hG, hB] with x hFx hGx hBx
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have hnorm := (norm_sub_le (F n x) (G x)).trans (show ‖F n x‖ + ‖G x‖ ≤ 2 * B x by linarith)
        nlinarith [norm_nonneg (F n x - G x)]
      · apply (hBi.const_mul 4).congr
        exact Eventually.of_forall fun x => by ring
      · filter_upwards [hpoint] with x hx
        simpa only [sub_self, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] using
          (hx.sub_const (G x)).norm.pow 2
    simpa only [integral_zero] using hlim'
  have hsq : Tendsto (fun n => ‖F n - G‖ ^ 2) atTop (𝓝 0) := by
    simpa only [l2_norm_sq_sub_eq_integral] using hlim
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hroot := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  simpa only [Function.comp_def, Real.sqrt_sq_eq_abs,
    abs_of_nonneg (norm_nonneg _), Real.sqrt_zero] using hroot

/-- Actual L2 convergence of bounded a.e. convergent L2 representatives
on a finite measure space. -/
theorem tendsto_L2_of_ae_tendsto_eventually_bounded [IsFiniteMeasure μ]
    (F : ℕ → Lp E 2 μ) (G : Lp E 2 μ) (B : ℝ) (hB : 0 ≤ B)
    (hF : ∀ᶠ n in atTop, ∀ᵐ x ∂μ, ‖F n x‖ ≤ B) (hG : ∀ᵐ x ∂μ, ‖G x‖ ≤ B)
    (hpoint : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (G x))) :
    Tendsto F atTop (𝓝 G) := by
  have hlim : Tendsto (fun n => ∫ x, ‖F n x - G x‖ ^ 2 ∂μ) atTop (𝓝 0) := by
    have hlim' : Tendsto (fun n => ∫ x, ‖F n x - G x‖ ^ 2 ∂μ) atTop
        (𝓝 (∫ _ : X, (0 : ℝ) ∂μ)) := by
      apply tendsto_integral_filter_of_dominated_convergence (fun _ : X => (2 * B) ^ 2)
      · exact Filter.Eventually.of_forall fun n =>
          (((Lp.memLp (F n)).aestronglyMeasurable.sub (Lp.memLp G).aestronglyMeasurable).norm.pow 2)
      · filter_upwards [hF] with n hn
        filter_upwards [hn, hG] with x hFx hGx
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have hnorm := (norm_sub_le (F n x) (G x)).trans (show ‖F n x‖ + ‖G x‖ ≤ 2 * B by linarith)
        nlinarith [norm_nonneg (F n x - G x)]
      · exact integrable_const _
      · filter_upwards [hpoint] with x hx
        simpa only [sub_self, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] using
          (hx.sub_const (G x)).norm.pow 2
    simpa only [integral_zero] using hlim'
  have hsq : Tendsto (fun n => ‖F n - G‖ ^ 2) atTop (𝓝 0) := by
    simpa only [l2_norm_sq_sub_eq_integral] using hlim
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hroot := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  simpa only [Function.comp_def, Real.sqrt_sq_eq_abs,
    abs_of_nonneg (norm_nonneg _), Real.sqrt_zero] using hroot

theorem tendsto_L2_of_ae_tendsto_bounded [IsFiniteMeasure μ]
    (F : ℕ → Lp E 2 μ) (G : Lp E 2 μ) (B : ℝ) (hB : 0 ≤ B)
    (hF : ∀ n, ∀ᵐ x ∂μ, ‖F n x‖ ≤ B) (hG : ∀ᵐ x ∂μ, ‖G x‖ ≤ B)
    (hpoint : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (G x))) :
    Tendsto F atTop (𝓝 G) :=
  tendsto_L2_of_ae_tendsto_eventually_bounded F G B hB (Eventually.of_forall hF) hG hpoint

namespace HilbertWeak

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- An actual weakly convergent norm-bounded sequence paired with an
actual strongly convergent test sequence has the expected scalar limit. -/
theorem tendsto_inner_weak_strong (u v : ℕ → H) (u₀ v₀ : H) (B : ℝ)
    (hB : ∀ n, ‖u n‖ ≤ B)
    (hu : ∀ z : H, Tendsto (fun n => ⟪u n, z⟫_ℝ) atTop (𝓝 ⟪u₀, z⟫_ℝ))
    (hv : Tendsto v atTop (𝓝 v₀)) :
    Tendsto (fun n => ⟪u n, v n⟫_ℝ) atTop (𝓝 ⟪u₀, v₀⟫_ℝ) := by
  have hvnorm := tendsto_iff_norm_sub_tendsto_zero.mp hv
  have hbound (n : ℕ) : ‖⟪u n, v n - v₀⟫_ℝ‖ ≤ B * ‖v n - v₀‖ :=
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hB n) (norm_nonneg _))
  have herrnorm : Tendsto (fun n => ‖⟪u n, v n - v₀⟫_ℝ‖) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => norm_nonneg _) hbound
    simpa only [mul_zero] using (tendsto_const_nhds (x := B)).mul hvnorm
  have herr : Tendsto (fun n => ⟪u n, v n - v₀⟫_ℝ) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr herrnorm
  have hsum := herr.add (hu v₀)
  have hfun : (fun n => ⟪u n, v n - v₀⟫_ℝ + ⟪u n, v₀⟫_ℝ) =
      (fun n => ⟪u n, v n⟫_ℝ) := by
    funext n
    rw [inner_sub_right, sub_add_cancel]
  simpa only [hfun, zero_add] using hsum

end HilbertWeak

end WeightedCalderon
