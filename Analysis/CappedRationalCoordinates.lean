module

public import CappedUniformStructure
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Actual bounded rational coordinates for the fixed capped constitutive law

The canonical cap has a rational tail, not an exactly linear tail.  Its
normalized vector a/(L+norm(a)^2) is bounded and globally Lipschitz.  These
are proved from its actual Frechet derivative.  All constants here may
depend on the fixed positive cap L.  No regularization-uniform bound is
asserted.

Author: Codex AI.  Reuse: Mathlib norm-square,
reciprocal and product calculus and the proved mean-value theorem
(Apache-2.0); the preceding actual capped-flux definition and smoothness.
-/

@[expose] public section
noncomputable section

namespace WeightedCalderon.CriticalRegularity

open scoped InnerProductSpace ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

def cappedRationalVector (L : ℝ) (a : E) : E :=
  (L + ‖a‖ ^ 2)⁻¹ • a

def cappedRationalVectorDerivative (L : ℝ) (a : E) : E →L[ℝ] E :=
  (L + ‖a‖ ^ 2)⁻¹ • ContinuousLinearMap.id ℝ E +
    ((-2 / (L + ‖a‖ ^ 2) ^ 2) • innerSL ℝ a).smulRight a

theorem cappedRationalVector_norm_le (L : ℝ) (hL : 0 < L) (a : E) :
    ‖cappedRationalVector L a‖ ≤ 1 + L⁻¹ := by
  have hd : 0 < L + ‖a‖ ^ 2 := add_pos_of_pos_of_nonneg hL (sq_nonneg _)
  have hi : L⁻¹ * L = 1 := inv_mul_cancel₀ hL.ne'
  have hn : ‖a‖ ≤ 1 + ‖a‖ ^ 2 := by nlinarith [sq_nonneg (‖a‖ - 1),norm_nonneg a]
  rw [cappedRationalVector,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hd)]
  rw [← div_eq_inv_mul]
  apply (div_le_iff₀ hd).mpr
  refine hn.trans ?_
  nlinarith [mul_nonneg (inv_nonneg.mpr hL.le) (sq_nonneg ‖a‖)]

theorem hasFDerivAt_cappedRationalVector (L : ℝ) (hL : 0 < L) (a : E) :
    HasFDerivAt (cappedRationalVector L) (cappedRationalVectorDerivative L a) a := by
  have hd : L + ‖a‖ ^ 2 ≠ 0 := (add_pos_of_pos_of_nonneg hL (sq_nonneg _)).ne'
  have hs := (hasStrictFDerivAt_norm_sq a).hasFDerivAt
  have hh := ((hasDerivAt_inv hd).comp_hasFDerivAt a (hs.const_add L)).smul (hasFDerivAt_id a)
  convert! hh using 1
  ext v
  simp only [cappedRationalVectorDerivative,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply,innerSL_apply_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.toSpanSingleton_apply,
    smul_smul,smul_eq_mul,id_eq]
  congr 1
  field_simp [hd]
  <;> ring

theorem cappedRationalVectorDerivative_apply_norm_le (L : ℝ) (hL : 0 < L) (a v : E) :
    ‖cappedRationalVectorDerivative L a v‖ ≤ (3 / L) * ‖v‖ := by
  let d := L + ‖a‖ ^ 2
  have hd : 0 < d := add_pos_of_pos_of_nonneg hL (sq_nonneg _)
  have hLd : L ≤ d := le_add_of_nonneg_right (sq_nonneg _)
  have hi : d⁻¹ ≤ L⁻¹ := (inv_le_inv₀ hd hL).mpr hLd
  have hr : ‖a‖ ^ 2 / d ^ 2 ≤ L⁻¹ := by
    apply (div_le_iff₀ (sq_pos_of_pos hd)).mpr
    have hiL : L⁻¹ * L = 1 := inv_mul_cancel₀ hL.ne'
    have he : ‖a‖ ^ 2 ≤ d := le_add_of_nonneg_left hL.le
    have hn : L * ‖a‖ ^ 2 ≤ d ^ 2 := by nlinarith [mul_nonneg hd.le (sub_nonneg.mpr hLd)]
    simpa only [← mul_assoc,hiL,one_mul] using mul_le_mul_of_nonneg_left hn (inv_nonneg.mpr hL.le)
  change ‖d⁻¹ • v + ((-2 / d ^ 2) * ⟪a,v⟫_ℝ) • a‖ ≤ _
  calc
    _ ≤ ‖d⁻¹ • v‖ + ‖((-2 / d ^ 2) * ⟪a,v⟫_ℝ) • a‖ := norm_add_le _ _
    _ = d⁻¹ * ‖v‖ + (2 / d ^ 2) * |⟪a,v⟫_ℝ| * ‖a‖ := by
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hd),abs_mul,abs_div,abs_neg,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
        abs_of_nonneg (sq_nonneg d)]
    _ ≤ d⁻¹ * ‖v‖ + (2 / d ^ 2) * (‖a‖ * ‖v‖) * ‖a‖ := by
      gcongr
      exact abs_real_inner_le_norm a v
    _ = (d⁻¹ + 2 * (‖a‖ ^ 2 / d ^ 2)) * ‖v‖ := by ring
    _ ≤ (L⁻¹ + 2 * L⁻¹) * ‖v‖ := by gcongr
    _ = (3 / L) * ‖v‖ := by ring

theorem cappedRationalVector_lipschitz (L : ℝ) (hL : 0 < L) :
    LipschitzWith (3 / L).toNNReal (cappedRationalVector L : E → E) := by
  apply lipschitzWith_of_nnnorm_fderiv_le
    (fun a => (hasFDerivAt_cappedRationalVector L hL a).differentiableAt)
  intro a
  rw [(hasFDerivAt_cappedRationalVector L hL a).fderiv]
  apply ContinuousLinearMap.opNorm_le_bound _ (NNReal.coe_nonneg _)
  intro v
  simpa only [Real.coe_toNNReal _ (by positivity : 0 ≤ 3 / L)] using
    cappedRationalVectorDerivative_apply_norm_le L hL a v

end WeightedCalderon.CriticalRegularity
