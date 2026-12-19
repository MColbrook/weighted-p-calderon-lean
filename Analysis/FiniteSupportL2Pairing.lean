module

public import FiniteSetL2Load

/-! Actual L2 pairings localized to a genuine finite-measure support set.
The ambient measure may be infinite. True indicator/toLp constructs the
restricted field; the proved norm-square integral estimate retains the
exact square-root measure factor. The product-only version retains the
true measure even when neither field alone vanishes off the finite set.
Codex AI; attributed Mathlib Lp/integral calculus
and Statement AI's genuine finite-set L2 norm theorem.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option backward.isDefEq.respectTransparency false

theorem real_L2_abs_inner_le_finite_support {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f g : Lp ℝ 2 μ) (E : Set X) (hE : MeasurableSet E) (hμE : μ E ≠ ∞)
    (C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ᵐ x ∂μ,x ∈ E → ‖f x‖ ≤ C)
    (hg : ∀ᵐ x ∂μ,x ∉ E → g x=0) :
    |⟪f,g⟫_ℝ| ≤ C*Real.sqrt (μ.real E)*‖g‖ := by
  classical
  have hMem := (Lp.memLp f).indicator hE.nullMeasurableSet
  let R : Lp ℝ 2 μ := hMem.toLp _
  have hR : (R : X → ℝ)=ᵐ[μ] E.indicator f := hMem.coeFn_toLp
  have hRcap : ∀ᵐ x ∂μ,‖R x‖ ≤ C := by
    filter_upwards [hR,hf] with x hr hfx
    by_cases hx : x ∈ E
    · rw [hr,indicator_of_mem hx]
      exact hfx hx
    · rw [hr,indicator_of_notMem hx,norm_zero]
      exact hC
  have hRsup : (R : X → ℝ)=ᵐ[μ] E.indicator R := by
    filter_upwards [hR] with x hr
    by_cases hx : x ∈ E
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx,hr,indicator_of_notMem hx]
  have hNormSq := WeightedCalderon.Extension.L2_supported_norm_sq_le_of_finite
    μ R E hE hμE C hC hRcap hRsup
  have hSqrt : 0 ≤ Real.sqrt (μ.real E) := Real.sqrt_nonneg _
  have hNorm : ‖R‖ ≤ C*Real.sqrt (μ.real E) := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC hSqrt)).mp
    rw [mul_pow,Real.sq_sqrt (show 0 ≤ μ.real E from measureReal_nonneg)]
    exact hNormSq
  have hPair : ⟪f,g⟫_ℝ=⟪R,g⟫_ℝ := by
    rw [L2.inner_def,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hR,hg] with x hr hgx
    by_cases hx : x ∈ E
    · rw [hr,indicator_of_mem hx]
    · rw [hr,indicator_of_notMem hx,hgx hx]
      simp only [inner_zero_right,inner_zero_left]
  rw [hPair]
  exact (abs_real_inner_le_norm R g).trans
    (mul_le_mul_of_nonneg_right hNorm (norm_nonneg _))

theorem real_L2_abs_inner_le_finite_product_support {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f g : Lp ℝ 2 μ) (E : Set X) (hE : MeasurableSet E) (hμE : μ E ≠ ∞)
    (C D : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hf : ∀ᵐ x ∂μ,x ∈ E → ‖f x‖ ≤ C)
    (hg : ∀ᵐ x ∂μ,x ∈ E → ‖g x‖ ≤ D)
    (hzero : ∀ᵐ x ∂μ,x ∉ E → f x*g x=0) :
    |⟪f,g⟫_ℝ| ≤ C*D*μ.real E := by
  have hfg : Integrable (fun x => f x*g x) μ := by
    have hh := (Lp.memLp f).integrable_mul (Lp.memLp g)
    change Integrable (fun x => f x*g x) μ at hh
    exact hh
  have hConst : Integrable (E.indicator (fun _ : X => C*D)) μ :=
    (integrable_indicator_iff hE).2 (integrableOn_const hμE)
  have hPair : ⟪f,g⟫_ℝ=∫ x,f x*g x ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by
      simp only [RCLike.inner_apply,conj_trivial]
      ring
  rw [hPair]
  calc
    _ ≤ ∫ x,|f x*g x| ∂μ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun x => f x*g x)
    _ ≤ ∫ x,E.indicator (fun _ : X => C*D) x ∂μ := by
      apply integral_mono_ae hfg.norm hConst
      filter_upwards [hf,hg,hzero] with x hfx hgx hz
      by_cases hx : x ∈ E
      · rw [indicator_of_mem hx]
        simpa only [Real.norm_eq_abs,abs_mul] using
          mul_le_mul (hfx hx) (hgx hx) (norm_nonneg _) hC
      · rw [indicator_of_notMem hx,hz hx,norm_zero]
    _ = _ := by
      rw [integral_indicator hE,setIntegral_const,smul_eq_mul,mul_comm]

end WeightedCalderon.CriticalRegularity
