module

public import AffineLpMinimization
public import IntegralSecondVariation

/-!
# Actual dominated Lp convergence along countably generated filters

The actual norm/integral identity is reused from pinned EllipticPDE.
Bochner dominated convergence proves convergence of the norm powers, and
the positive real root gives actual Lp convergence. Parameter filters can
then be composed with arbitrary ultrafilter refinements without imposing
countable generation on the ultrafilter itself.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon

open EllipticPdes Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal

variable {X E ι : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup E]
  {q : ℝ} [Fact (1 ≤ ENNReal.ofReal q)] {l : Filter ι} [l.IsCountablyGenerated]

omit [Fact (1 ≤ ENNReal.ofReal q)] in
theorem Lp_norm_rpow_sub_eq_integral (hq : 1 < q)
    (F G : Lp E (ENNReal.ofReal q) μ) :
    ‖F - G‖ ^ q = ∫ x, ‖F x - G x‖ ^ q ∂μ := by
  rw [← PLap.integral_norm_rpow_eq hq (F - G)]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub F G] with x hx
  simp only [Pi.sub_apply] at hx
  rw [hx]

theorem tendsto_Lp_dominated_filter (hq : 1 < q)
    (F : ι → Lp E (ENNReal.ofReal q) μ) (G : Lp E (ENNReal.ofReal q) μ) (B : X → ℝ)
    (hB : ∀ᵐ x ∂μ, 0 ≤ B x) (hBi : Integrable (fun x => B x ^ q) μ)
    (hF : ∀ᶠ i in l, ∀ᵐ x ∂μ, ‖F i x‖ ≤ B x) (hG : ∀ᵐ x ∂μ, ‖G x‖ ≤ B x)
    (hpoint : ∀ᵐ x ∂μ, Tendsto (fun i => F i x) l (𝓝 (G x))) :
    Tendsto F l (𝓝 G) := by
  have hq0 : 0 < q := by linarith
  have hlim : Tendsto (fun i => ∫ x, ‖F i x - G x‖ ^ q ∂μ) l (𝓝 0) := by
    have hlim' : Tendsto (fun i => ∫ x, ‖F i x - G x‖ ^ q ∂μ) l
        (𝓝 (∫ _ : X, (0 : ℝ) ∂μ)) := by
      apply tendsto_integral_filter_of_dominated_convergence (fun x => (2 * B x) ^ q)
      · exact Eventually.of_forall fun i =>
          ((((Lp.memLp (F i)).aestronglyMeasurable.sub (Lp.memLp G).aestronglyMeasurable).norm).aemeasurable.pow_const q).aestronglyMeasurable
      · filter_upwards [hF] with i hi
        filter_upwards [hi, hG, hB] with x hFx hGx hBx
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        have hnorm := (norm_sub_le (F i x) (G x)).trans (show ‖F i x‖ + ‖G x‖ ≤ 2 * B x by linarith)
        exact Real.rpow_le_rpow (norm_nonneg _) hnorm hq0.le
      · apply (hBi.const_mul ((2 : ℝ) ^ q)).congr
        filter_upwards [hB] with x hx
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hx]
      · filter_upwards [hpoint] with x hx
        have hn : Tendsto (fun i => ‖F i x - G x‖) l (𝓝 0) := by
          simpa only [sub_self, norm_zero] using (hx.sub_const (G x)).norm
        exact hn.rpow_const_nhds_zero hq0
    simpa only [integral_zero] using hlim'
  have hnormpow : Tendsto (fun i => ‖F i - G‖ ^ q) l (𝓝 0) := by
    simpa only [Lp_norm_rpow_sub_eq_integral hq] using hlim
  have hroot := hnormpow.rpow_const_nhds_zero (one_div_pos.mpr hq0)
  have hvalue (i : ι) : (‖F i - G‖ ^ q) ^ (1 / q) = ‖F i - G‖ := by
    rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hq0.ne', Real.rpow_one]
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [hvalue] using hroot

end WeightedCalderon

end
