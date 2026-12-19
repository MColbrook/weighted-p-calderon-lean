module

public import WeightedGradientSpace
public import AffineLpMinimization

/-!
# Actual quadratic norm and continuity of the weighted-gradient map

The square-root multiplier is bounded on the actual Lp quotient space.
The proof uses the proved Young domination on the unit ball and actual
linearity, not an assumed multiplier bound. Norm/integral identities reuse
Mathlib's L2 construction and the attributed pinned EllipticPDE real-power
Lp identity. This also identifies the weighted-vector norm with the actual
manuscript quadratic integral.
-/

@[expose] public section

namespace WeightedCalderon

open EllipticPdes Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal

variable {X E : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {p : ℝ}

theorem norm_tensorSqrtLp_sq (C : ℝ) (hp : 2 < p) (hC : 0 ≤ C)
    (γ : X → ℝ) (a : X → E) (hγm : AEStronglyMeasurable γ μ)
    (hγnonneg : ∀ᵐ x ∂μ, 0 ≤ γ x) (hγC : ∀ᵐ x ∂μ, γ x ≤ C)
    (ha : MemLp a (ENNReal.ofReal p) μ) (G : Lp E (ENNReal.ofReal p) μ) :
    ‖tensorSqrtLp C hp hC γ a hγm hγnonneg hγC ha G‖ ^ 2 =
      ∫ x, ⟪G x, fluxDerivative p (γ x) (a x) (G x)⟫_ℝ ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [coeFn_tensorSqrtLp C hp hC γ a hγm hγnonneg hγC ha G, hγnonneg] with x hx hγx
  rw [hx]
  exact tensorSqrt_inner p (γ x) (by linarith) hγx (a x) (G x) (G x)

theorem quadraticDensity_integrable_from_memLp (C : ℝ) (hp : 2 < p) (hC : 0 ≤ C)
    (γ : X → ℝ) (a : X → E) (hγm : AEStronglyMeasurable γ μ)
    (hγnonneg : ∀ᵐ x ∂μ, 0 ≤ γ x) (hγC : ∀ᵐ x ∂μ, γ x ≤ C)
    (ha : MemLp a (ENNReal.ofReal p) μ) (G : Lp E (ENNReal.ofReal p) μ) :
    Integrable (fun x => ⟪G x, fluxDerivative p (γ x) (a x) (G x)⟫_ℝ) μ := by
  have hi := L2.integrable_inner (𝕜 := ℝ)
    (tensorSqrtLp C hp hC γ a hγm hγnonneg hγC ha G)
    (tensorSqrtLp C hp hC γ a hγm hγnonneg hγC ha G)
  apply hi.congr
  filter_upwards [coeFn_tensorSqrtLp C hp hC γ a hγm hγnonneg hγC ha G, hγnonneg] with x hx hγx
  rw [hx]
  exact tensorSqrt_inner p (γ x) (by linarith) hγx (a x) (G x) (G x)

theorem norm_tensorSqrtLp_sq_le (C : ℝ) (hp : 2 < p) (hC : 0 ≤ C)
    (γ : X → ℝ) (a : X → E) (hγm : AEStronglyMeasurable γ μ)
    (hγnonneg : ∀ᵐ x ∂μ, 0 ≤ γ x) (hγC : ∀ᵐ x ∂μ, γ x ≤ C)
    (ha : MemLp a (ENNReal.ofReal p) μ) (G : Lp E (ENNReal.ofReal p) μ) :
    ‖tensorSqrtLp C hp hC γ a hγm hγnonneg hγC ha G‖ ^ 2 ≤
      C * max 1 (p - 1) * ((∫ x, ‖a x‖ ^ p ∂μ) + ‖G‖ ^ p) := by
  have hp0 : 0 < p := by linarith
  have hpenn : ENNReal.ofReal p ≠ 0 := by positivity
  have hai : Integrable (fun x => ‖a x‖ ^ p) μ := by
    simpa only [ENNReal.toReal_ofReal hp0.le] using
      ha.integrable_norm_rpow hpenn ENNReal.ofReal_ne_top
  have hGi : Integrable (fun x => ‖G x‖ ^ p) μ := by
    simpa only [ENNReal.toReal_ofReal hp0.le] using
      (Lp.memLp G).integrable_norm_rpow hpenn ENNReal.ofReal_ne_top
  have hQi := quadraticDensity_integrable_from_memLp C hp hC γ a hγm hγnonneg hγC ha G
  have hmajor : Integrable (fun x => C * max 1 (p - 1) * (‖a x‖ ^ p + ‖G x‖ ^ p)) μ := by
    apply ((hai.add hGi).const_mul (C * max 1 (p - 1))).congr
    exact Filter.Eventually.of_forall fun x => by simp only [Pi.add_apply]
  have hpoint : ∀ᵐ x ∂μ, ⟪G x, fluxDerivative p (γ x) (a x) (G x)⟫_ℝ ≤
      C * max 1 (p - 1) * (‖a x‖ ^ p + ‖G x‖ ^ p) := by
    filter_upwards [hγnonneg, hγC] with x hx hxC
    rw [← tensorSqrt_norm_sq p (γ x) (by linarith) hx]
    exact tensorSqrt_bound_superquadratic p (γ x) C hp hx hxC hC (a x) (G x)
  have hi := integral_mono_ae hQi hmajor hpoint
  rw [integral_const_mul, integral_add hai hGi, PLap.integral_norm_rpow_eq (by linarith : 1 < p) G] at hi
  rw [norm_tensorSqrtLp_sq C hp hC γ a hγm hγnonneg hγC ha G]
  exact hi

variable [Fact (1 ≤ ENNReal.ofReal p)]

/-- A finite explicit bound for the actual linear multiplier. -/
theorem tensorSqrtLp_norm_bound (C : ℝ) (hp : 2 < p) (hC : 0 ≤ C)
    (γ : X → ℝ) (a : X → E) (hγm : AEStronglyMeasurable γ μ)
    (hγnonneg : ∀ᵐ x ∂μ, 0 ≤ γ x) (hγC : ∀ᵐ x ∂μ, γ x ≤ C)
    (ha : MemLp a (ENNReal.ofReal p) μ) :
    ∀ G : Lp E (ENNReal.ofReal p) μ,
      ‖tensorSqrtLp C hp hC γ a hγm hγnonneg hγC ha G‖ ≤
        Real.sqrt (C * max 1 (p - 1) * ((∫ x, ‖a x‖ ^ p ∂μ) + 1)) * ‖G‖ := by
  let T := tensorSqrtLp C hp hC γ a hγm hγnonneg hγC ha
  let M := Real.sqrt (C * max 1 (p - 1) * ((∫ x, ‖a x‖ ^ p ∂μ) + 1))
  have hK : 0 ≤ C * max 1 (p - 1) :=
    mul_nonneg hC (le_trans (by norm_num : (0 : ℝ) ≤ 1) (le_max_left _ _))
  have hM : 0 ≤ M := Real.sqrt_nonneg _
  have hcoef : 0 ≤ C * max 1 (p - 1) * ((∫ x, ‖a x‖ ^ p ∂μ) + 1) :=
    mul_nonneg hK (add_nonneg (integral_nonneg (fun _ => Real.rpow_nonneg (norm_nonneg _) _)) (by norm_num))
  have hMsq : M ^ 2 = C * max 1 (p - 1) * ((∫ x, ‖a x‖ ^ p ∂μ) + 1) := Real.sq_sqrt hcoef
  have hunit (G : Lp E (ENNReal.ofReal p) μ) (hG : ‖G‖ ≤ 1) : ‖T G‖ ≤ M := by
    apply (sq_le_sq₀ (norm_nonneg _) hM).mp
    have hpow : ‖G‖ ^ p ≤ 1 := Real.rpow_le_one (norm_nonneg _) hG (by linarith)
    have hb := norm_tensorSqrtLp_sq_le C hp hC γ a hγm hγnonneg hγC ha G
    rw [hMsq]
    have hsum : (∫ x, ‖a x‖ ^ p ∂μ) + ‖G‖ ^ p ≤ (∫ x, ‖a x‖ ^ p ∂μ) + 1 := by linarith
    exact hb.trans (mul_le_mul_of_nonneg_left hsum hK)
  intro G
  by_cases hG : ‖G‖ = 0
  · have hG0 : G = 0 := norm_eq_zero.mp hG
    simp only [hG0, map_zero, norm_zero, mul_zero, le_refl]
  · have hGpos : 0 < ‖G‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hG)
    have hnorm : ‖‖G‖⁻¹ • G‖ ≤ 1 := by
      simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg G)),
        inv_mul_cancel₀ hG, le_refl]
    have hu := hunit (‖G‖⁻¹ • G) hnorm
    rw [map_smul, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg G))] at hu
    have hm := mul_le_mul_of_nonneg_left hu hGpos.le
    simpa only [← mul_assoc, mul_inv_cancel₀ hG, one_mul, mul_comm] using hm

/-- The actual weighted-gradient map as a bounded linear operator. -/
noncomputable def tensorSqrtLpL (C : ℝ) (hp : 2 < p) (hC : 0 ≤ C)
    (γ : X → ℝ) (a : X → E) (hγm : AEStronglyMeasurable γ μ)
    (hγnonneg : ∀ᵐ x ∂μ, 0 ≤ γ x) (hγC : ∀ᵐ x ∂μ, γ x ≤ C)
    (ha : MemLp a (ENNReal.ofReal p) μ) : Lp E (ENNReal.ofReal p) μ →L[ℝ] Lp E 2 μ :=
  (tensorSqrtLp C hp hC γ a hγm hγnonneg hγC ha).mkContinuous
    (Real.sqrt (C * max 1 (p - 1) * ((∫ x, ‖a x‖ ^ p ∂μ) + 1)))
    (tensorSqrtLp_norm_bound C hp hC γ a hγm hγnonneg hγC ha)

end WeightedCalderon
