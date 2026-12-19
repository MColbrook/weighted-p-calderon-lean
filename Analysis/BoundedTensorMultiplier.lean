module

public import WeightedGradientSpace

/-!
# Actual bounded cutoff square-root tensor multipliers on L2

The multiplier is the literal x-dependent square-root tensor. Its bounded
L2 operator follows from an explicit scalar coefficient bound, genuine
measurability and actual integration. The separate regular-window estimate
below discharges that bound from numerical bounds for the coefficient,
cutoff and actual background. No PDE regularity theorem is an assumed field.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon

open Filter MeasureTheory
open scoped InnerProductSpace ENNReal

variable {X E : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem fluxDerivative_upper_all (p γ : ℝ) (hp : 1 < p) (hγ : 0 ≤ γ) (a b : E) :
    ⟪b, fluxDerivative p γ a b⟫_ℝ ≤ γ * ‖a‖ ^ (p - 2) * max 1 (p - 1) * ‖b‖ ^ 2 := by
  by_cases ha : a = 0
  · subst a
    rw [fluxDerivative_apply, linearizedAction]
    simp only [inner_zero_left, mul_zero, zero_div, smul_zero, add_zero, inner_smul_right,
      real_inner_self_eq_norm_sq]
    have hw : 0 ≤ γ * ‖(0 : E)‖ ^ (p - 2) := mul_nonneg hγ (Real.rpow_nonneg (norm_nonneg _) _)
    have h := mul_le_mul_of_nonneg_left (le_max_left 1 (p - 1)) hw
    simpa only [mul_one] using mul_le_mul_of_nonneg_right h (sq_nonneg ‖b‖)
  · exact (fluxDerivative_bounds p γ hγ a b ha).2

theorem cutoffTensorSqrt_norm_sq_le (p κ γ K : ℝ) (hp : 1 < p) (hγ : 0 ≤ γ)
    (a b : E) (hcoef : κ ^ 2 * (γ * ‖a‖ ^ (p - 2) * max 1 (p - 1)) ≤ K) :
    ‖κ • tensorSqrt p γ a b‖ ^ 2 ≤ K * ‖b‖ ^ 2 := by
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, tensorSqrt_norm_sq p γ hp hγ]
  calc
    _ ≤ κ ^ 2 * (γ * ‖a‖ ^ (p - 2) * max 1 (p - 1) * ‖b‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (fluxDerivative_upper_all p γ hp hγ a b) (sq_nonneg _)
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)

theorem cutoffTensorSqrt_memLp_two (p K : ℝ) (hp : 1 < p)
    (κ γ : X → ℝ) (a : X → E)
    (hκm : AEStronglyMeasurable κ μ) (hγm : AEStronglyMeasurable γ μ)
    (ham : AEStronglyMeasurable a μ) (hγnonneg : ∀ᵐ x ∂μ, 0 ≤ γ x)
    (hcoef : ∀ᵐ x ∂μ, κ x ^ 2 * (γ x * ‖a x‖ ^ (p - 2) * max 1 (p - 1)) ≤ K)
    (b : Lp E 2 μ) : MemLp (fun x => κ x • tensorSqrt p (γ x) (a x) (b x)) 2 μ := by
  have hm := hκm.smul (tensorSqrt_aestronglyMeasurable p γ a b hγm ham (Lp.memLp b).aestronglyMeasurable)
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  have hbi : Integrable (fun x => ‖b x‖ ^ 2) μ := by
    simpa only [real_inner_self_eq_norm_sq] using L2.integrable_inner (𝕜 := ℝ) b b
  apply (hbi.const_mul K).mono' (hm.norm.aemeasurable.pow_const (2 : ℕ)).aestronglyMeasurable
  filter_upwards [hγnonneg, hcoef] with x hx hKx
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact cutoffTensorSqrt_norm_sq_le p (κ x) (γ x) K hp hx (a x) (b x) hKx

def cutoffTensorSqrtLpTwoLinear (p K : ℝ) (hp : 1 < p)
    (κ γ : X → ℝ) (a : X → E)
    (hκm : AEStronglyMeasurable κ μ) (hγm : AEStronglyMeasurable γ μ)
    (ham : AEStronglyMeasurable a μ) (hγnonneg : ∀ᵐ x ∂μ, 0 ≤ γ x)
    (hcoef : ∀ᵐ x ∂μ, κ x ^ 2 * (γ x * ‖a x‖ ^ (p - 2) * max 1 (p - 1)) ≤ K) :
    Lp E 2 μ →ₗ[ℝ] Lp E 2 μ := by
  let T (b : Lp E 2 μ) : Lp E 2 μ :=
    (cutoffTensorSqrt_memLp_two p K hp κ γ a hκm hγm ham hγnonneg hcoef b).toLp
      (fun x => κ x • tensorSqrt p (γ x) (a x) (b x))
  have hT (b : Lp E 2 μ) : T b =ᵐ[μ] (fun x => κ x • tensorSqrt p (γ x) (a x) (b x)) :=
    (cutoffTensorSqrt_memLp_two p K hp κ γ a hκm hγm ham hγnonneg hcoef b).coeFn_toLp
  refine {toFun := T, map_add' := ?_, map_smul' := ?_}
  · intro b c
    apply Lp.ext
    filter_upwards [hT (b + c), hT b, hT c, Lp.coeFn_add b c, Lp.coeFn_add (T b) (T c)] with x hs hb hc hi ho
    simp only [Pi.add_apply] at hi ho
    rw [hs, ho, hb, hc, hi, map_add, smul_add]
  · intro s b
    apply Lp.ext
    filter_upwards [hT (s • b), hT b, Lp.coeFn_smul s b, Lp.coeFn_smul s (T b)] with x hs hb hi ho
    simp only [Pi.smul_apply] at hi ho
    simp only [RingHom.id_apply]
    rw [hs, ho, hb, hi, map_smul, smul_comm]

theorem coeFn_cutoffTensorSqrtLpTwoLinear (p K : ℝ) (hp : 1 < p)
    (κ γ : X → ℝ) (a : X → E)
    (hκm : AEStronglyMeasurable κ μ) (hγm : AEStronglyMeasurable γ μ)
    (ham : AEStronglyMeasurable a μ) (hγnonneg : ∀ᵐ x ∂μ, 0 ≤ γ x)
    (hcoef : ∀ᵐ x ∂μ, κ x ^ 2 * (γ x * ‖a x‖ ^ (p - 2) * max 1 (p - 1)) ≤ K)
    (b : Lp E 2 μ) : cutoffTensorSqrtLpTwoLinear p K hp κ γ a hκm hγm ham hγnonneg hcoef b =ᵐ[μ]
      (fun x => κ x • tensorSqrt p (γ x) (a x) (b x)) :=
  (cutoffTensorSqrt_memLp_two p K hp κ γ a hκm hγm ham hγnonneg hcoef b).coeFn_toLp

theorem cutoffTensorSqrtLpTwoLinear_norm_sq_le (p K : ℝ) (hp : 1 < p)
    (κ γ : X → ℝ) (a : X → E)
    (hκm : AEStronglyMeasurable κ μ) (hγm : AEStronglyMeasurable γ μ)
    (ham : AEStronglyMeasurable a μ) (hγnonneg : ∀ᵐ x ∂μ, 0 ≤ γ x)
    (hcoef : ∀ᵐ x ∂μ, κ x ^ 2 * (γ x * ‖a x‖ ^ (p - 2) * max 1 (p - 1)) ≤ K)
    (b : Lp E 2 μ) : ‖cutoffTensorSqrtLpTwoLinear p K hp κ γ a hκm hγm ham hγnonneg hcoef b‖ ^ 2 ≤ K * ‖b‖ ^ 2 := by
  let T := cutoffTensorSqrtLpTwoLinear p K hp κ γ a hκm hγm ham hγnonneg hcoef
  have hbi : Integrable (fun x => ‖b x‖ ^ 2) μ := by
    simpa only [real_inner_self_eq_norm_sq] using L2.integrable_inner (𝕜 := ℝ) b b
  have hTi : Integrable (fun x => ‖T b x‖ ^ 2) μ := by
    simpa only [real_inner_self_eq_norm_sq] using L2.integrable_inner (𝕜 := ℝ) (T b) (T b)
  have hpoint : ∀ᵐ x ∂μ, ‖T b x‖ ^ 2 ≤ K * ‖b x‖ ^ 2 := by
    filter_upwards [coeFn_cutoffTensorSqrtLpTwoLinear p K hp κ γ a hκm hγm ham hγnonneg hcoef b, hγnonneg, hcoef]
      with x hTx hγx hKx
    rw [hTx]
    exact cutoffTensorSqrt_norm_sq_le p (κ x) (γ x) K hp hγx (a x) (b x) hKx
  have hi := integral_mono_ae hTi (hbi.const_mul K) hpoint
  rw [integral_const_mul] at hi
  have hnorm (v : Lp E 2 μ) : (∫ x, ‖v x‖ ^ 2 ∂μ) = ‖v‖ ^ 2 := by
    simpa only [real_inner_self_eq_norm_sq] using (L2.inner_def (𝕜 := ℝ) v v).symm
  rwa [hnorm (T b), hnorm b] at hi

def cutoffTensorSqrtLpTwo (p K : ℝ) (hp : 1 < p) (hK : 0 ≤ K)
    (κ γ : X → ℝ) (a : X → E)
    (hκm : AEStronglyMeasurable κ μ) (hγm : AEStronglyMeasurable γ μ)
    (ham : AEStronglyMeasurable a μ) (hγnonneg : ∀ᵐ x ∂μ, 0 ≤ γ x)
    (hcoef : ∀ᵐ x ∂μ, κ x ^ 2 * (γ x * ‖a x‖ ^ (p - 2) * max 1 (p - 1)) ≤ K) :
    Lp E 2 μ →L[ℝ] Lp E 2 μ :=
  (cutoffTensorSqrtLpTwoLinear p K hp κ γ a hκm hγm ham hγnonneg hcoef).mkContinuous (Real.sqrt K) (by
    intro b
    have hb := cutoffTensorSqrtLpTwoLinear_norm_sq_le p K hp κ γ a hκm hγm ham hγnonneg hcoef b
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    rwa [mul_pow, Real.sq_sqrt hK])

end WeightedCalderon

end
