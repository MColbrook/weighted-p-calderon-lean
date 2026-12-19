module

public import FluxMonotonicity

/-!
# Actual regularized p-flux at critical as well as noncritical vectors

These are the constitutive derivatives and structural inequalities for
A_epsilon(a) = gamma (epsilon + |a|^2)^((p-2)/2) a, epsilon>0.
All derivatives are actual Frechet derivatives. The relative eigenvalue
constants min(1,p-1), max(1,p-1) are independent of epsilon and valid at
zero gradient throughout the full range p>1. This is a foundation for the
critical-background regularity argument, not a C1 regularity theorem.
Reuse: Mathlib norm-square/real-power calculus and Cauchy-Schwarz, Apache-2.0;
scalar quadratic interpolation from the existing attributed TensorProof.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open scoped InnerProductSpace ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

set_option backward.isDefEq.respectTransparency false

def regularizedFlux (p γ ε : ℝ) (a : E) : E :=
  (γ * (ε + ‖a‖ ^ 2) ^ ((p - 2) / 2)) • a

def regularizedTensor (p γ ε : ℝ) (a : E) : E →L[ℝ] E :=
  (γ * (ε + ‖a‖ ^ 2) ^ ((p - 2) / 2)) • ContinuousLinearMap.id ℝ E +
    ((γ * (ε + ‖a‖ ^ 2) ^ ((p - 2) / 2) * (p - 2) / (ε + ‖a‖ ^ 2)) • innerSL ℝ a).smulRight a

theorem regularizedBase_pos (ε : ℝ) (hε : 0 < ε) (a : E) :
    0 < ε + ‖a‖ ^ 2 := add_pos_of_pos_of_nonneg hε (sq_nonneg _)

set_option maxHeartbeats 1500000 in
theorem hasFDerivAt_regularizedFlux (p γ ε : ℝ) (hε : 0 < ε) (a : E) :
    HasFDerivAt (regularizedFlux p γ ε) (regularizedTensor p γ ε a) a := by
  have hB := (hasStrictFDerivAt_norm_sq a).hasFDerivAt.const_add ε
  have hr := hB.rpow_const (p := (p - 2) / 2) (Or.inl (regularizedBase_pos ε hε a).ne')
  have hf := (hr.const_mul γ).smul (hasFDerivAt_id a)
  have hpow : (ε + ‖a‖ ^ 2) ^ ((p - 2) / 2 - 1) =
      (ε + ‖a‖ ^ 2) ^ ((p - 2) / 2) / (ε + ‖a‖ ^ 2) :=
    Real.rpow_sub_one (regularizedBase_pos ε hε a).ne' _
  convert! hf using 1
  ext v
  simp only [regularizedTensor, add_apply,
    smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_eq_mul, smul_smul, id_eq]
  rw [hpow]
  congr 1
  congr 1
  field_simp [(regularizedBase_pos ε hε a).ne']
  <;> ring

theorem fderiv_regularizedFlux (p γ ε : ℝ) (hε : 0 < ε) (a : E) :
    fderiv ℝ (regularizedFlux p γ ε) a = regularizedTensor p γ ε a :=
  (hasFDerivAt_regularizedFlux p γ ε hε a).fderiv

set_option maxHeartbeats 1000000 in
theorem regularizedFlux_contDiff (p γ ε : ℝ) (hε : 0 < ε) :
    ContDiff ℝ ∞ (regularizedFlux p γ ε : E → E) := by
  have hB : ContDiff ℝ ∞ (fun a : E => ε + ‖a‖ ^ 2) :=
    contDiff_const.add (contDiff_norm_sq ℝ)
  have hpow : ContDiff ℝ ∞ (fun a : E => (ε + ‖a‖ ^ 2) ^ ((p - 2) / 2)) :=
    hB.rpow_const_of_ne (fun a => (regularizedBase_pos ε hε a).ne')
  exact (contDiff_const.mul hpow).smul contDiff_id

set_option maxHeartbeats 1000000 in
theorem regularizedTensor_quadratic (p γ ε : ℝ) (a v : E) :
    ⟪v, regularizedTensor p γ ε a v⟫_ℝ =
      (γ * (ε + ‖a‖ ^ 2) ^ ((p - 2) / 2)) *
        (‖v‖ ^ 2 + (p - 2) * (⟪a, v⟫_ℝ ^ 2 / (ε + ‖a‖ ^ 2))) := by
  simp only [regularizedTensor, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq,
    real_inner_comm v a, smul_eq_mul]
  ring

theorem regularized_longitudinal_bounds (ε : ℝ) (hε : 0 < ε) (a v : E) :
    0 ≤ ⟪a, v⟫_ℝ ^ 2 / (ε + ‖a‖ ^ 2) ∧
      ⟪a, v⟫_ℝ ^ 2 / (ε + ‖a‖ ^ 2) ≤ ‖v‖ ^ 2 := by
  constructor
  · exact div_nonneg (sq_nonneg _) (regularizedBase_pos ε hε a).le
  · apply (div_le_iff₀ (regularizedBase_pos ε hε a)).mpr
    have hc := real_inner_mul_inner_self_le a v
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hc
    nlinarith [mul_nonneg hε.le (sq_nonneg ‖v‖)]

set_option maxHeartbeats 1000000 in
theorem regularizedTensor_bounds (p γ ε : ℝ) (hγ : 0 ≤ γ) (hε : 0 < ε) (a v : E) :
    (γ * (ε + ‖a‖ ^ 2) ^ ((p - 2) / 2)) * min 1 (p - 1) * ‖v‖ ^ 2 ≤
      ⟪v, regularizedTensor p γ ε a v⟫_ℝ ∧
    ⟪v, regularizedTensor p γ ε a v⟫_ℝ ≤
      (γ * (ε + ‖a‖ ^ 2) ^ ((p - 2) / 2)) * max 1 (p - 1) * ‖v‖ ^ 2 := by
  have hcoef : 0 ≤ γ * (ε + ‖a‖ ^ 2) ^ ((p - 2) / 2) :=
    mul_nonneg hγ (Real.rpow_nonneg (regularizedBase_pos ε hε a).le _)
  obtain ⟨hl, hu⟩ := regularized_longitudinal_bounds ε hε a v
  obtain ⟨hlo, hup⟩ := scalar_quadratic_bounds p (‖v‖ ^ 2)
    (⟪a, v⟫_ℝ ^ 2 / (ε + ‖a‖ ^ 2)) (sq_nonneg _) hl hu
  rw [regularizedTensor_quadratic]
  constructor
  · simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hlo hcoef
  · simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hup hcoef

theorem regularizedTensor_positive (p γ ε : ℝ) (hp : 1 < p) (hγ : 0 < γ)
    (hε : 0 < ε) (a v : E) (hv : v ≠ 0) :
    0 < ⟪v, regularizedTensor p γ ε a v⟫_ℝ := by
  have hcoef : 0 < γ * (ε + ‖a‖ ^ 2) ^ ((p - 2) / 2) :=
    mul_pos hγ (Real.rpow_pos_of_pos (regularizedBase_pos ε hε a) _)
  have hm : 0 < min 1 (p - 1) := lt_min (by norm_num) (sub_pos.mpr hp)
  exact lt_of_lt_of_le
    (mul_pos (mul_pos hcoef hm) (sq_pos_of_pos (norm_pos_iff.mpr hv)))
    (regularizedTensor_bounds p γ ε hγ.le hε a v).1


end WeightedCalderon.CriticalRegularity
