module

public import CappedScaleNormalizedFlux

/-!
# Actual normalized capped tensors: symmetry, positivity and a global upper bound

For every p>1 the true normalized capped tensor is symmetric and positive
semidefinite. For p>=2, the actual gradient cap |q|<=mu additionally gives
an operator upper bound independent of mu,epsilon,L. No global positive
lower constant is inferred from this upper bound. These are the literal
structural inputs for a negative-part metric Caccioppoli argument.
Author: Codex AI; reuse the previously checked
capped tensor relative estimates and actual constitutive normalization.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set PDE.Analysis
open scoped InnerProductSpace ContDiff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem normalized_capped_tensor_symmetric (p μ ε L : ℝ) (a u v : E) :
    ⟪(((ε+μ^2)^((p-2)/2))⁻¹ • cappedRegularizedTensor p 1 ε L a) u,v⟫_ℝ =
      ⟪(((ε+μ^2)^((p-2)/2))⁻¹ • cappedRegularizedTensor p 1 ε L a) v,u⟫_ℝ := by
  simp only [ContinuousLinearMap.smul_apply,inner_smul_left,smul_eq_mul]
  rw [cappedRegularizedTensor_symmetric]
  exact congrArg (fun z : ℝ => ((ε+μ^2)^((p-2)/2))⁻¹*z) (real_inner_comm _ _)

theorem normalized_capped_tensor_nonnegative (p μ ε L : ℝ) (hp : 1 < p)
    (hε : 0 < ε) (hL : 0 < L) (a v : E) :
    0 ≤ ⟪(((ε+μ^2)^((p-2)/2))⁻¹ • cappedRegularizedTensor p 1 ε L a) v,v⟫_ℝ := by
  have hl := (cappedRegularizedTensor_relative_bounds p 1 ε L (by norm_num) hε hL a v).1
  have hmin : 0 ≤ min 1 (p-1) := le_min (by norm_num) (by linarith)
  have hbase : 0 ≤ cappedGradientBase ε L a^((p-2)/2) := Real.rpow_nonneg
    (cappedGradientBase_pos ε L hε hL a).le _
  have hT : 0 ≤ ⟪cappedRegularizedTensor p 1 ε L a v,v⟫_ℝ := by
    rw [real_inner_comm]
    exact (mul_nonneg (mul_nonneg (by simpa only [one_mul] using hbase) hmin) (sq_nonneg _)).trans hl
  simp only [ContinuousLinearMap.smul_apply,inner_smul_left,smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr (Real.rpow_nonneg (by positivity) _)) hT

theorem normalized_capped_tensor_global_upper_of_two_le (p μ ε L : ℝ) (hp : 2 ≤ p)
    (hε : 0 < ε) (hL : 0 < L) (a : E) (ha : ‖a‖ ≤ μ) :
    ‖(((ε+μ^2)^((p-2)/2))⁻¹ • cappedRegularizedTensor p 1 ε L a)‖ ≤ max 1 (p-1) := by
  have hp1 : 1 < p := lt_of_lt_of_le (by norm_num) hp
  have hμ : 0 ≤ μ := (norm_nonneg a).trans ha
  have hr : 0 ≤ (p-2)/2 := by linarith
  have hσ : 0 < (ε+μ^2)^((p-2)/2) := Real.rpow_pos_of_pos (by positivity) _
  have hb : cappedGradientBase ε L a ≤ ε+μ^2 :=
    (cappedGradientBase_le_epsilon_norm_sq ε L hL a).trans
      (add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg a) ha 2))
  have hρ : cappedGradientBase ε L a^((p-2)/2) ≤ (ε+μ^2)^((p-2)/2) :=
    Real.rpow_le_rpow (cappedGradientBase_pos ε L hε hL a).le hb hr
  have hratio : cappedGradientBase ε L a^((p-2)/2)/(ε+μ^2)^((p-2)/2) ≤ 1 :=
    (div_le_one hσ).mpr hρ
  have hm : 0 ≤ max 1 (p-1) := zero_le_one.trans (le_max_left _ _)
  apply ContinuousLinearMap.opNorm_le_bound _ hm
  intro v
  have hn := capped_tensor_apply_relative_norm_le p 1 ε L hp1 (by norm_num) hε hL a v
  simp only [one_mul] at hn
  calc
    _ = ((ε+μ^2)^((p-2)/2))⁻¹*‖cappedRegularizedTensor p 1 ε L a v‖ := by
      rw [ContinuousLinearMap.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hσ)]
    _ ≤ ((ε+μ^2)^((p-2)/2))⁻¹*(cappedGradientBase ε L a^((p-2)/2)*max 1 (p-1)*‖v‖) :=
      mul_le_mul_of_nonneg_left hn (inv_nonneg.mpr hσ.le)
    _ = (cappedGradientBase ε L a^((p-2)/2)/(ε+μ^2)^((p-2)/2))*(max 1 (p-1)*‖v‖) := by ring
    _ ≤ 1*(max 1 (p-1)*‖v‖) := mul_le_mul_of_nonneg_right hratio (mul_nonneg hm (norm_nonneg _))
    _ = _ := one_mul _


end WeightedCalderon.CriticalRegularity
