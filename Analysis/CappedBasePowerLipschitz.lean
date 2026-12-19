module

public import CappedRationalCoordinates

/-!
# Fixed-parameter global Lipschitz bounds for powers of the rational cap

The true derivative contains the decaying rational factor.  Its global
bound uses epsilon <= B <= epsilon+L and the already proved actual
bounded rational vector.  The constants depend on the fixed positive
epsilon and L, for every real power q.  They are not uniform as either
regularization is removed.
Author: Codex AI.  Reuse: Mathlib real-power and
norm-square chain rules and the proved global mean-value theorem.
-/

@[expose] public section
noncomputable section

namespace WeightedCalderon.CriticalRegularity

open scoped InnerProductSpace ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

def cappedBasePowerDerivative (q ε L : ℝ) (a : E) : E →L[ℝ] ℝ :=
  (q * cappedGradientBase ε L a ^ (q - 1) *
    (2 * L ^ 2 / (L + ‖a‖ ^ 2) ^ 2)) • innerSL ℝ a

def cappedBasePowerLipConstant (q ε L : ℝ) : ℝ :=
  |q| * max (ε ^ (q - 1)) ((ε + L) ^ (q - 1)) * (2 * L * (1 + L⁻¹))

theorem hasFDerivAt_cappedBasePower (q ε L : ℝ) (hε : 0 < ε) (hL : 0 < L) (a : E) :
    HasFDerivAt (fun z : E => cappedGradientBase ε L z ^ q)
      (cappedBasePowerDerivative q ε L a) a := by
  have hd : L + ‖a‖ ^ 2 ≠ 0 := (add_pos_of_pos_of_nonneg hL (sq_nonneg _)).ne'
  have hb : cappedGradientBase ε L a ≠ 0 := (cappedGradientBase_pos ε L hε hL a).ne'
  have hs := (hasStrictFDerivAt_norm_sq a).hasFDerivAt
  have hscalar := (((hasDerivAt_id (‖a‖ ^ 2)).const_mul L).div
    ((hasDerivAt_id (‖a‖ ^ 2)).const_add L) hd).const_add ε
  have hB := hscalar.comp_hasFDerivAt a hs
  have hh := hB.rpow_const (p := q) (Or.inl hb)
  convert! hh using 1
  ext v
  simp only [cappedBasePowerDerivative,ContinuousLinearMap.smul_apply,
    innerSL_apply_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul,id_eq]
  dsimp only [cappedGradientBase,Function.comp_apply,Pi.div_apply,id_eq]
  field_simp [hd]
  <;> ring

theorem cappedBasePowerDerivative_apply_norm_le (q ε L : ℝ)
    (hε : 0 < ε) (hL : 0 < L) (a v : E) :
    ‖cappedBasePowerDerivative q ε L a v‖ ≤ cappedBasePowerLipConstant q ε L * ‖v‖ := by
  let d := L + ‖a‖ ^ 2
  let V := 1 + L⁻¹
  have hd : 0 < d := add_pos_of_pos_of_nonneg hL (sq_nonneg _)
  have hV : 0 ≤ V := by dsimp only [V]; positivity
  have hi : d⁻¹ ≤ L⁻¹ := (inv_le_inv₀ hd hL).mpr (le_add_of_nonneg_right (sq_nonneg _))
  have hn : ‖a‖ / d ≤ V := by
    simpa only [cappedRationalVector,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hd),div_eq_inv_mul,d,V] using cappedRationalVector_norm_le L hL a
  have hdecay : 2 * L ^ 2 * ‖a‖ / d ^ 2 ≤ 2 * L * V := by
    calc
      _ = 2 * L ^ 2 * ((‖a‖ / d) * d⁻¹) := by ring
      _ ≤ 2 * L ^ 2 * (V * L⁻¹) := mul_le_mul_of_nonneg_left
        (mul_le_mul hn hi (inv_nonneg.mpr hd.le) hV) (by positivity)
      _ = _ := by field_simp [hL.ne'] <;> ring
  have hb := (Real.rpow_pos_of_pos (cappedGradientBase_pos ε L hε hL a) (q-1)).le
  have hp := (cappedGradientBase_rpow_bounds (q-1) ε L hε hL a).2
  have hc : 0 ≤ 2 * L ^ 2 / d ^ 2 := by positivity
  change ‖(q * cappedGradientBase ε L a ^ (q-1) * (2 * L ^ 2 / d ^ 2)) * ⟪a,v⟫_ℝ‖ ≤ _
  calc
    _ = (|q| * cappedGradientBase ε L a ^ (q-1)) *
        (2 * L ^ 2 / d ^ 2) * |⟪a,v⟫_ℝ| := by
      rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_mul,abs_of_nonneg hb,abs_of_nonneg hc]
    _ ≤ (|q| * cappedGradientBase ε L a ^ (q-1)) *
        (2 * L ^ 2 / d ^ 2) * (‖a‖ * ‖v‖) := by
      gcongr
      exact abs_real_inner_le_norm a v
    _ = (|q| * cappedGradientBase ε L a ^ (q-1)) *
        (2 * L ^ 2 * ‖a‖ / d ^ 2) * ‖v‖ := by ring
    _ ≤ (|q| * max (ε ^ (q-1)) ((ε+L) ^ (q-1))) * (2 * L * V) * ‖v‖ := by
      gcongr
    _ = cappedBasePowerLipConstant q ε L * ‖v‖ := rfl

theorem cappedBasePower_lipschitz (q ε L : ℝ) (hε : 0 < ε) (hL : 0 < L) :
    LipschitzWith (cappedBasePowerLipConstant q ε L).toNNReal
      (fun a : E => cappedGradientBase ε L a ^ q) := by
  have hC : 0 ≤ cappedBasePowerLipConstant q ε L := by
    have hb : 0 ≤ max (ε ^ (q-1)) ((ε+L) ^ (q-1)) :=
      (Real.rpow_pos_of_pos hε _).le.trans (le_max_left _ _)
    unfold cappedBasePowerLipConstant
    positivity
  apply lipschitzWith_of_nnnorm_fderiv_le
    (fun a => (hasFDerivAt_cappedBasePower q ε L hε hL a).differentiableAt)
  intro a
  rw [(hasFDerivAt_cappedBasePower q ε L hε hL a).fderiv]
  apply ContinuousLinearMap.opNorm_le_bound _ (NNReal.coe_nonneg _)
  intro v
  simpa only [Real.coe_toNNReal _ hC] using cappedBasePowerDerivative_apply_norm_le q ε L hε hL a v

end WeightedCalderon.CriticalRegularity
