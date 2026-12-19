module

public import TensorSquareRoot
public import IntegralSecondVariation
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Actual square-root weighted gradients in L2

This constructs the measurable vector field `A^(1/2)b` and proves its
actual L2 membership from actual Lp gradients in the superquadratic range.
The operator and its norm identity are proved in `TensorSquareRoot`; no
weighted-Hilbert membership is an assumed analytic bridge.
-/

@[expose] public section

namespace WeightedCalderon

open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal

variable {X E : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem tensorSqrt_aestronglyMeasurable (p : ℝ) (γ : X → ℝ) (a b : X → E)
    (hγ : AEStronglyMeasurable γ μ) (ha : AEStronglyMeasurable a μ)
    (hb : AEStronglyMeasurable b μ) :
    AEStronglyMeasurable (fun x => tensorSqrt p (γ x) (a x) (b x)) μ := by
  have hroot : AEStronglyMeasurable (fun x => Real.sqrt (γ x * ‖a x‖ ^ (p - 2))) μ :=
    (Real.continuous_sqrt.measurable.comp_aemeasurable
      (hγ.aemeasurable.mul (ha.norm.aemeasurable.pow_const (p - 2)))).aestronglyMeasurable
  have hcoeff : AEStronglyMeasurable
      (fun x => ((Real.sqrt (p - 1) - 1) * ⟪a x, b x⟫_ℝ) / ‖a x‖ ^ 2) μ :=
    ((aemeasurable_const.mul (ha.inner hb).aemeasurable).div
      (ha.norm.aemeasurable.pow_const (2 : ℕ))).aestronglyMeasurable
  apply (hroot.smul (hb.add (hcoeff.smul ha))).congr
  exact Filter.Eventually.of_forall fun x => by
    simp only [tensorSqrt_apply, tensorSqrtAction, Pi.smul_apply', Pi.add_apply]

theorem tensorSqrt_bound_superquadratic (p γ C : ℝ) (hp : 2 < p) (hγ : 0 ≤ γ)
    (hγC : γ ≤ C) (hC : 0 ≤ C) (a b : E) :
    ‖tensorSqrt p γ a b‖ ^ 2 ≤ C * max 1 (p - 1) * (‖a‖ ^ p + ‖b‖ ^ p) := by
  have hp1 : 1 < p := by linarith
  have hK : 0 ≤ max 1 (p - 1) := le_trans (by norm_num : (0 : ℝ) ≤ 1) (le_max_left _ _)
  have hupper : ‖tensorSqrt p γ a b‖ ^ 2 ≤
      (γ * ‖a‖ ^ (p - 2)) * max 1 (p - 1) * ‖b‖ ^ 2 := by
    rw [tensorSqrt_norm_sq p γ hp1 hγ]
    by_cases ha : a = 0
    · subst a
      rw [fluxDerivative_at_zero p γ hp, inner_zero_right]
      positivity
    · exact (fluxDerivative_bounds p γ hγ a b ha).2
  have hcoef := mul_le_mul_of_nonneg_right hγC hK
  have hprod : 0 ≤ ‖a‖ ^ (p - 2) * ‖b‖ ^ 2 :=
    mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (sq_nonneg _)
  calc
    _ ≤ (γ * ‖a‖ ^ (p - 2)) * max 1 (p - 1) * ‖b‖ ^ 2 := hupper
    _ = (γ * max 1 (p - 1)) * (‖a‖ ^ (p - 2) * ‖b‖ ^ 2) := by ring
    _ ≤ (C * max 1 (p - 1)) * (‖a‖ ^ (p - 2) * ‖b‖ ^ 2) :=
      mul_le_mul_of_nonneg_right hcoef hprod
    _ ≤ _ := mul_le_mul_of_nonneg_left (mixed_power_le_sum p hp.le a b) (mul_nonneg hC hK)

/-- Genuine L2 membership of the weighted vector field, with every
measurability and integrability fact derived from the given Lp gradients. -/
theorem tensorSqrt_memLp_two (p C : ℝ) (hp : 2 < p) (hC : 0 ≤ C)
    (γ : X → ℝ) (a b : X → E) (hγm : AEStronglyMeasurable γ μ)
    (hγnonneg : ∀ᵐ x ∂μ, 0 ≤ γ x) (hγC : ∀ᵐ x ∂μ, γ x ≤ C)
    (ha : MemLp a (ENNReal.ofReal p) μ) (hb : MemLp b (ENNReal.ofReal p) μ) :
    MemLp (fun x => tensorSqrt p (γ x) (a x) (b x)) 2 μ := by
  have hp0 : 0 < p := by linarith
  have hpenn : ENNReal.ofReal p ≠ 0 := by positivity
  have hai : Integrable (fun x => ‖a x‖ ^ p) μ := by
    simpa only [ENNReal.toReal_ofReal hp0.le] using
      ha.integrable_norm_rpow hpenn ENNReal.ofReal_ne_top
  have hbi : Integrable (fun x => ‖b x‖ ^ p) μ := by
    simpa only [ENNReal.toReal_ofReal hp0.le] using
      hb.integrable_norm_rpow hpenn ENNReal.ofReal_ne_top
  have hm := tensorSqrt_aestronglyMeasurable p γ a b hγm ha.aestronglyMeasurable hb.aestronglyMeasurable
  have hsquare : Integrable (fun x => ‖tensorSqrt p (γ x) (a x) (b x)‖ ^ 2) μ := by
    apply ((hai.add hbi).const_mul (C * max 1 (p - 1))).mono'
      (hm.norm.aemeasurable.pow_const (2 : ℕ)).aestronglyMeasurable
    filter_upwards [hγnonneg, hγC] with x hx hxC
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    simp only [Pi.add_apply]
    exact tensorSqrt_bound_superquadratic p (γ x) C hp hx hxC hC (a x) (b x)
  exact (memLp_two_iff_integrable_sq_norm hm).2 hsquare

section LpMap

variable {p : ℝ}

/-- The actual square-root multiplier on Lp equivalence classes. Its
well-definedness and linearity are proved using the actual a.e. formulas. -/
noncomputable def tensorSqrtLp (C : ℝ) (hp : 2 < p) (hC : 0 ≤ C)
    (γ : X → ℝ) (a : X → E) (hγm : AEStronglyMeasurable γ μ)
    (hγnonneg : ∀ᵐ x ∂μ, 0 ≤ γ x) (hγC : ∀ᵐ x ∂μ, γ x ≤ C)
    (ha : MemLp a (ENNReal.ofReal p) μ) :
    Lp E (ENNReal.ofReal p) μ →ₗ[ℝ] Lp E 2 μ := by
  let T (G : Lp E (ENNReal.ofReal p) μ) : Lp E 2 μ :=
    (tensorSqrt_memLp_two p C hp hC γ a G hγm hγnonneg hγC ha (Lp.memLp G)).toLp
      (fun x => tensorSqrt p (γ x) (a x) (G x))
  have hT (G : Lp E (ENNReal.ofReal p) μ) : T G =ᵐ[μ]
      (fun x => tensorSqrt p (γ x) (a x) (G x)) :=
    (tensorSqrt_memLp_two p C hp hC γ a G hγm hγnonneg hγC ha (Lp.memLp G)).coeFn_toLp
  refine { toFun := T, map_add' := ?_, map_smul' := ?_ }
  · intro G H
    apply Lp.ext
    filter_upwards [hT (G + H), hT G, hT H, Lp.coeFn_add G H,
      Lp.coeFn_add (T G) (T H)] with x hsum hG hH hGH hAdd
    simp only [Pi.add_apply] at hGH hAdd
    rw [hsum, hAdd, hG, hH, hGH, map_add]
  · intro c G
    apply Lp.ext
    filter_upwards [hT (c • G), hT G, Lp.coeFn_smul c G,
      Lp.coeFn_smul c (T G)] with x hscaled hG hscale hOut
    simp only [Pi.smul_apply] at hscale hOut
    simp only [RingHom.id_apply]
    rw [hscaled, hOut, hG, hscale, map_smul]

theorem coeFn_tensorSqrtLp (C : ℝ) (hp : 2 < p) (hC : 0 ≤ C)
    (γ : X → ℝ) (a : X → E) (hγm : AEStronglyMeasurable γ μ)
    (hγnonneg : ∀ᵐ x ∂μ, 0 ≤ γ x) (hγC : ∀ᵐ x ∂μ, γ x ≤ C)
    (ha : MemLp a (ENNReal.ofReal p) μ) (G : Lp E (ENNReal.ofReal p) μ) :
    tensorSqrtLp C hp hC γ a hγm hγnonneg hγC ha G =ᵐ[μ]
      (fun x => tensorSqrt p (γ x) (a x) (G x)) :=
  (tensorSqrt_memLp_two p C hp hC γ a G hγm hγnonneg hγC ha (Lp.memLp G)).coeFn_toLp

end LpMap

end WeightedCalderon
