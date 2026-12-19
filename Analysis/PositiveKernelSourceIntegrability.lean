module

public import NumeralContext
public import Mathlib.MeasureTheory.Integral.Prod

/-! A genuine Tonelli/Fubini domination lemma for nonnegative kernels.
An actual integrable source supported in K and an actual nonnegative
column majorant with a uniform integral bound give true joint
integrability against a dominated test. This is a pure measure lemma;
the actual weighted inverse must supply and prove every kernel/column
premise separately. No PDE or operator representation is assumed.
Codex AI; reuses pinned Mathlib product integration. -/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace WeightedCalderon.GreenSource
open MeasureTheory Set Filter

 theorem positive_kernel_source_test_integrable
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [SFinite μ]
    (G : α × α → ℝ) (hG : AEStronglyMeasurable G (μ.prod μ))
    (hGpos : ∀ z, 0 ≤ G z) (K : Set α)
    (F φ χ : α → ℝ) (hF : Integrable F μ)
    (hFK : ∀ᵐ y ∂μ, y ∉ K → F y = 0)
    (hφ : AEStronglyMeasurable φ μ) (hχ : AEStronglyMeasurable χ μ)
    (hdom : ∀ x, |φ x| ≤ χ x) (B : ℝ)
    (hcol : ∀ y ∈ K,
      Integrable (fun x => G (x,y) * χ x) μ ∧
        (∫ x, G (x,y) * χ x ∂μ) ≤ B) :
    Integrable (fun z => G z * φ z.1 * F z.2) (μ.prod μ) := by
  classical
  let dom : α × α → ℝ := fun z => G z * χ z.1 * |F z.2|
  have hχpos (x : α) : 0 ≤ χ x := (abs_nonneg _).trans (hdom x)
  have hDomPos (z : α × α) : 0 ≤ dom z :=
    mul_nonneg (mul_nonneg (hGpos z) (hχpos z.1)) (abs_nonneg _)
  have hDm : AEStronglyMeasurable dom (μ.prod μ) :=
    (hG.mul hχ.comp_fst).mul hF.abs.aestronglyMeasurable.comp_snd
  have hFib : ∀ᵐ y ∂μ, Integrable (fun x => dom (x,y)) μ := by
    filter_upwards [hFK] with y hy
    by_cases hyK : y ∈ K
    · exact (hcol y hyK).1.mul_const |F y|
    · apply (integrable_zero α ℝ μ).congr
      filter_upwards with x
      change (0 : ℝ) = G (x,y) * χ x * |F y|
      rw [hy hyK,abs_zero,mul_zero]
  have hBound : ∀ᵐ y ∂μ, (∫ x, ‖dom (x,y)‖ ∂μ) ≤ B * |F y| := by
    filter_upwards [hFK] with y hy
    by_cases hyK : y ∈ K
    · calc
        (∫ x, ‖dom (x,y)‖ ∂μ) = ∫ x, dom (x,y) ∂μ :=
          integral_congr_ae (Eventually.of_forall fun x => Real.norm_of_nonneg (hDomPos (x,y)))
        _ = (∫ x, G (x,y) * χ x ∂μ) * |F y| := by
          simpa only [dom] using (integral_mul_const |F y| (fun x => G (x,y) * χ x) (μ := μ))
        _ ≤ B * |F y| := mul_le_mul_of_nonneg_right (hcol y hyK).2 (abs_nonneg _)
    · simp only [dom,hy hyK,abs_zero,mul_zero,norm_zero,integral_zero]
      exact le_rfl
  have hOuter : Integrable (fun y => ∫ x, ‖dom (x,y)‖ ∂μ) μ := by
    apply (hF.abs.const_mul B).mono' hDm.norm.prod_swap.integral_prod_right'
    filter_upwards [hBound] with y hy
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun x => norm_nonneg _))]
    exact hy
  have hDI : Integrable dom (μ.prod μ) :=
    (integrable_prod_iff' hDm).mpr ⟨hFib,hOuter⟩
  apply hDI.mono' ((hG.mul hφ.comp_fst).mul hF.aestronglyMeasurable.comp_snd)
  filter_upwards with z
  change ‖G z * φ z.1 * F z.2‖ ≤ G z * χ z.1 * |F z.2|
  simp only [norm_mul,Real.norm_eq_abs,abs_of_nonneg (hGpos z)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hdom z.1) (hGpos z)) (abs_nonneg (F z.2))

end WeightedCalderon.GreenSource
end
