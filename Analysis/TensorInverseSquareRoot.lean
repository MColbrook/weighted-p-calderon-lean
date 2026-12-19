module

public import TensorSquareRoot

/-!
# Actual inverse square root on the regular set

The inverse is an explicit radial rank-one continuous linear map. Both
inverse identities and its norm bound are proved from the displayed
formula and the actual derivative's ellipticity. The formula is totalised
at zero only to permit measurable fields; inverse conclusions explicitly
require a nonzero reference vector and a positive weight.
-/

@[expose] public section

namespace WeightedCalderon

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable section

def radialAdjust (c : ℝ) (a : E) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E + ((c / ‖a‖ ^ 2) • innerSL ℝ a).smulRight a

theorem radialAdjust_apply (c : ℝ) (a v : E) :
    radialAdjust c a v = v + (c * ⟪a, v⟫_ℝ / ‖a‖ ^ 2) • a := by
  simp only [radialAdjust, add_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, smul_apply, innerSL_apply_apply, smul_eq_mul]
  congr 1
  congr 1
  ring

theorem inner_radialAdjust (c : ℝ) (a v : E) (ha : a ≠ 0) :
    ⟪a, radialAdjust c a v⟫_ℝ = (1 + c) * ⟪a, v⟫_ℝ := by
  rw [radialAdjust_apply, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
  field_simp [norm_ne_zero_iff.mpr ha]

theorem radialAdjust_comp_regular (c d : ℝ) (a v : E) (ha : a ≠ 0) :
    radialAdjust c a (radialAdjust d a v) = radialAdjust (c + d + c * d) a v := by
  rw [radialAdjust_apply, inner_radialAdjust d a v ha, radialAdjust_apply, radialAdjust_apply]
  rw [add_assoc, ← add_smul]
  congr 1
  congr 1
  ring

def tensorInverseSqrt (p γ : ℝ) (a : E) : E →L[ℝ] E :=
  (Real.sqrt (γ * ‖a‖ ^ (p - 2)))⁻¹ •
    radialAdjust ((Real.sqrt (p - 1))⁻¹ - 1) a

theorem tensorSqrt_eq_radialAdjust (p γ : ℝ) (a : E) :
    tensorSqrt p γ a = Real.sqrt (γ * ‖a‖ ^ (p - 2)) •
      radialAdjust (Real.sqrt (p - 1) - 1) a := rfl

theorem tensorInverseSqrt_sqrt (p γ : ℝ) (hp : 1 < p) (hγ : 0 < γ)
    (a v : E) (ha : a ≠ 0) :
    tensorInverseSqrt p γ a (tensorSqrt p γ a v) = v := by
  have hr : 0 < Real.sqrt (p - 1) := Real.sqrt_pos.2 (sub_pos.mpr hp)
  have hw : 0 < Real.sqrt (γ * ‖a‖ ^ (p - 2)) :=
    Real.sqrt_pos.2 (mul_pos hγ (Real.rpow_pos_of_pos (norm_pos_iff.mpr ha) _))
  have hc : ((Real.sqrt (p - 1))⁻¹ - 1) + (Real.sqrt (p - 1) - 1) +
      ((Real.sqrt (p - 1))⁻¹ - 1) * (Real.sqrt (p - 1) - 1) = 0 := by
    field_simp [hr.ne']
    ring
  rw [tensorInverseSqrt, tensorSqrt_eq_radialAdjust]
  simp only [smul_apply, map_smul, smul_smul]
  rw [radialAdjust_comp_regular _ _ a v ha, hc, radialAdjust_apply]
  simp [hw.ne']

theorem tensorSqrt_inverseSqrt (p γ : ℝ) (hp : 1 < p) (hγ : 0 < γ)
    (a v : E) (ha : a ≠ 0) :
    tensorSqrt p γ a (tensorInverseSqrt p γ a v) = v := by
  have hr : 0 < Real.sqrt (p - 1) := Real.sqrt_pos.2 (sub_pos.mpr hp)
  have hw : 0 < Real.sqrt (γ * ‖a‖ ^ (p - 2)) :=
    Real.sqrt_pos.2 (mul_pos hγ (Real.rpow_pos_of_pos (norm_pos_iff.mpr ha) _))
  have hc : (Real.sqrt (p - 1) - 1) + ((Real.sqrt (p - 1))⁻¹ - 1) +
      (Real.sqrt (p - 1) - 1) * ((Real.sqrt (p - 1))⁻¹ - 1) = 0 := by
    field_simp [hr.ne']
    ring
  rw [tensorSqrt_eq_radialAdjust, tensorInverseSqrt]
  simp only [smul_apply, map_smul, smul_smul]
  rw [radialAdjust_comp_regular _ _ a v ha, hc, radialAdjust_apply]
  simp [hw.ne']

theorem tensorInverseSqrt_norm_le (p γ : ℝ) (hp : 2 ≤ p) (hγ : 0 < γ)
    (a v : E) (ha : a ≠ 0) :
    ‖tensorInverseSqrt p γ a v‖ ≤
      (Real.sqrt (γ * ‖a‖ ^ (p - 2)))⁻¹ * ‖v‖ := by
  have hp1 : 1 < p := by linarith
  have hw : 0 < γ * ‖a‖ ^ (p - 2) := mul_pos hγ (Real.rpow_pos_of_pos (norm_pos_iff.mpr ha) _)
  have hr : 0 < Real.sqrt (γ * ‖a‖ ^ (p - 2)) := Real.sqrt_pos.2 hw
  have hlo := (fluxDerivative_bounds p γ hγ.le a (tensorInverseSqrt p γ a v) ha).1
  rw [← tensorSqrt_norm_sq p γ hp1 hγ.le,
    tensorSqrt_inverseSqrt p γ hp1 hγ a v ha,
    min_eq_left (show (1 : ℝ) ≤ p - 1 by linarith), mul_one] at hlo
  have hprod : Real.sqrt (γ * ‖a‖ ^ (p - 2)) * ‖tensorInverseSqrt p γ a v‖ ≤ ‖v‖ := by
    apply (sq_le_sq₀ (mul_nonneg hr.le (norm_nonneg _)) (norm_nonneg _)).mp
    nlinarith [Real.sq_sqrt hw.le]
  have hdiv : ‖tensorInverseSqrt p γ a v‖ ≤ ‖v‖ / Real.sqrt (γ * ‖a‖ ^ (p - 2)) :=
    (le_div_iff₀ hr).2 (by simpa only [mul_comm] using hprod)
  simpa only [div_eq_mul_inv, mul_comm] using hdiv

end

end WeightedCalderon
