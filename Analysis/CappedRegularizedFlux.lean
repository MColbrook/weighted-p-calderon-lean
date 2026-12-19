module

public import CriticalRegularizedEnergy

/-!
# A genuine second regularization that also controls large gradients

The radial base is epsilon + L |a|^2/(L+|a|^2), with epsilon,L>0.
It stays in [epsilon,epsilon+L] on the entire gradient space. The actual
Frechet derivative has the same relative eigenvalue bounds min(1,p-1),
max(1,p-1), because its longitudinal fraction lies in [0,|v|^2]. Thus fixed
epsilon,L give genuine global absolute ellipticity and boundedness, for
both 1<p<2 and p>2. This removes neither the need to construct actual
smooth approximants nor the need for estimates uniform in both parameters.

Reuse: Mathlib norm-square, real-power and quotient calculus (Apache-2.0),
and the previously proved scalar quadratic interpolation lemma.
Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open scoped InnerProductSpace ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

def cappedGradientBase (ε L : ℝ) (a : E) : ℝ :=
  ε + L * ‖a‖ ^ 2 / (L + ‖a‖ ^ 2)

def cappedRegularizedFlux (p γ ε L : ℝ) (a : E) : E :=
  (γ * cappedGradientBase ε L a ^ ((p - 2) / 2)) • a

def cappedRegularizedTensor (p γ ε L : ℝ) (a : E) : E →L[ℝ] E :=
  (γ * cappedGradientBase ε L a ^ ((p - 2) / 2)) • ContinuousLinearMap.id ℝ E +
    ((γ * cappedGradientBase ε L a ^ ((p - 2) / 2) * (p - 2) * L ^ 2 /
      ((L + ‖a‖ ^ 2) ^ 2 * cappedGradientBase ε L a)) • innerSL ℝ a).smulRight a

theorem cappedGradientBase_bounds (ε L : ℝ) (hL : 0 < L) (a : E) :
    ε ≤ cappedGradientBase ε L a ∧ cappedGradientBase ε L a ≤ ε + L := by
  have hd : 0 < L + ‖a‖ ^ 2 := add_pos_of_pos_of_nonneg hL (sq_nonneg _)
  have hf0 : 0 ≤ L * ‖a‖ ^ 2 / (L + ‖a‖ ^ 2) := div_nonneg (by positivity) hd.le
  have hf1 : L * ‖a‖ ^ 2 / (L + ‖a‖ ^ 2) ≤ L := by
    apply (div_le_iff₀ hd).mpr
    nlinarith [sq_nonneg L]
  constructor <;> dsimp [cappedGradientBase] <;> linarith

theorem cappedGradientBase_pos (ε L : ℝ) (hε : 0 < ε) (hL : 0 < L) (a : E) :
    0 < cappedGradientBase ε L a := lt_of_lt_of_le hε (cappedGradientBase_bounds ε L hL a).1

theorem hasFDerivAt_cappedRegularizedFlux (p γ ε L : ℝ) (hε : 0 < ε) (hL : 0 < L) (a : E) :
    HasFDerivAt (cappedRegularizedFlux p γ ε L) (cappedRegularizedTensor p γ ε L a) a := by
  have hd : L + ‖a‖ ^ 2 ≠ 0 := (add_pos_of_pos_of_nonneg hL (sq_nonneg _)).ne'
  have hb : cappedGradientBase ε L a ≠ 0 := (cappedGradientBase_pos ε L hε hL a).ne'
  have hs := (hasStrictFDerivAt_norm_sq a).hasFDerivAt
  have hscalar := (((hasDerivAt_id (‖a‖ ^ 2)).const_mul L).div
    ((hasDerivAt_id (‖a‖ ^ 2)).const_add L) hd).const_add ε
  have hB := hscalar.comp_hasFDerivAt a hs
  have hr := hB.rpow_const (p := (p - 2) / 2) (Or.inl hb)
  have hf := (hr.const_mul γ).smul (hasFDerivAt_id a)
  have hpow : cappedGradientBase ε L a ^ ((p - 2) / 2 - 1) =
      cappedGradientBase ε L a ^ ((p - 2) / 2) / cappedGradientBase ε L a :=
    Real.rpow_sub_one hb _
  convert! hf using 1
  ext v
  simp only [cappedRegularizedTensor, add_apply, smul_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, smul_eq_mul, smul_smul, id_eq, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, one_mul, mul_one]
  dsimp [cappedGradientBase] at hpow ⊢
  rw [hpow]
  congr 1
  congr 1
  field_simp [hd, hb]
  <;> ring

theorem cappedRegularizedFlux_contDiff (p γ ε L : ℝ) (hε : 0 < ε) (hL : 0 < L) :
    ContDiff ℝ ∞ (cappedRegularizedFlux p γ ε L : E → E) := by
  have hS : ContDiff ℝ ∞ (fun a : E => ‖a‖ ^ 2) := contDiff_norm_sq ℝ
  have hB : ContDiff ℝ ∞ (cappedGradientBase ε L : E → ℝ) :=
    contDiff_const.add ((contDiff_const.mul hS).div (contDiff_const.add hS)
      (fun a => (add_pos_of_pos_of_nonneg hL (sq_nonneg ‖a‖)).ne'))
  have hpow : ContDiff ℝ ∞ (fun a : E => cappedGradientBase ε L a ^ ((p - 2) / 2)) :=
    hB.rpow_const_of_ne (fun a => (cappedGradientBase_pos ε L hε hL a).ne')
  exact (contDiff_const.mul hpow).smul contDiff_id

theorem cappedRegularizedTensor_quadratic (p γ ε L : ℝ) (a v : E) :
    ⟪v, cappedRegularizedTensor p γ ε L a v⟫_ℝ =
      (γ * cappedGradientBase ε L a ^ ((p - 2) / 2)) *
        (‖v‖ ^ 2 + (p - 2) *
          (L ^ 2 * ⟪a, v⟫_ℝ ^ 2 / ((L + ‖a‖ ^ 2) ^ 2 * cappedGradientBase ε L a))) := by
  simp only [cappedRegularizedTensor, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq,
    real_inner_comm v a, smul_eq_mul]
  ring

theorem capped_longitudinal_bounds (ε L : ℝ) (hε : 0 < ε) (hL : 0 < L) (a v : E) :
    0 ≤ L ^ 2 * ⟪a, v⟫_ℝ ^ 2 / ((L + ‖a‖ ^ 2) ^ 2 * cappedGradientBase ε L a) ∧
      L ^ 2 * ⟪a, v⟫_ℝ ^ 2 / ((L + ‖a‖ ^ 2) ^ 2 * cappedGradientBase ε L a) ≤ ‖v‖ ^ 2 := by
  have hd : 0 < L + ‖a‖ ^ 2 := add_pos_of_pos_of_nonneg hL (sq_nonneg _)
  have hb := cappedGradientBase_pos ε L hε hL a
  have hden : 0 < (L + ‖a‖ ^ 2) ^ 2 * cappedGradientBase ε L a :=
    mul_pos (sq_pos_of_pos hd) hb
  have hpoly : L ^ 2 * ‖a‖ ^ 2 ≤ (L + ‖a‖ ^ 2) ^ 2 * cappedGradientBase ε L a := by
    have heq : (L + ‖a‖ ^ 2) ^ 2 * cappedGradientBase ε L a =
        ε * (L + ‖a‖ ^ 2) ^ 2 + L * ‖a‖ ^ 2 * (L + ‖a‖ ^ 2) := by
      dsimp [cappedGradientBase]
      field_simp [hd.ne']
      <;> ring
    rw [heq]
    nlinarith [mul_nonneg hε.le (sq_nonneg (L + ‖a‖ ^ 2)),
      mul_nonneg hL.le (sq_nonneg (‖a‖ ^ 2))]
  constructor
  · exact div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hden.le
  · apply (div_le_iff₀ hden).mpr
    have hc := real_inner_mul_inner_self_le a v
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hc
    have h1 := mul_le_mul_of_nonneg_left hc (sq_nonneg L)
    have h2 := mul_le_mul_of_nonneg_right hpoly (sq_nonneg ‖v‖)
    nlinarith

theorem cappedRegularizedTensor_relative_bounds (p γ ε L : ℝ) (hγ : 0 ≤ γ)
    (hε : 0 < ε) (hL : 0 < L) (a v : E) :
    (γ * cappedGradientBase ε L a ^ ((p - 2) / 2)) * min 1 (p - 1) * ‖v‖ ^ 2 ≤
      ⟪v, cappedRegularizedTensor p γ ε L a v⟫_ℝ ∧
    ⟪v, cappedRegularizedTensor p γ ε L a v⟫_ℝ ≤
      (γ * cappedGradientBase ε L a ^ ((p - 2) / 2)) * max 1 (p - 1) * ‖v‖ ^ 2 := by
  have hcoef : 0 ≤ γ * cappedGradientBase ε L a ^ ((p - 2) / 2) :=
    mul_nonneg hγ (Real.rpow_nonneg (cappedGradientBase_pos ε L hε hL a).le _)
  obtain ⟨hl, hu⟩ := capped_longitudinal_bounds ε L hε hL a v
  obtain ⟨hlo, hup⟩ := scalar_quadratic_bounds p (‖v‖ ^ 2)
    (L ^ 2 * ⟪a, v⟫_ℝ ^ 2 / ((L + ‖a‖ ^ 2) ^ 2 * cappedGradientBase ε L a)) (sq_nonneg _) hl hu
  rw [cappedRegularizedTensor_quadratic]
  constructor
  · simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hlo hcoef
  · simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hup hcoef

theorem cappedGradientBase_rpow_bounds (q ε L : ℝ) (hε : 0 < ε) (hL : 0 < L) (a : E) :
    min (ε ^ q) ((ε + L) ^ q) ≤ cappedGradientBase ε L a ^ q ∧
      cappedGradientBase ε L a ^ q ≤ max (ε ^ q) ((ε + L) ^ q) := by
  obtain ⟨hl, hu⟩ := cappedGradientBase_bounds ε L hL a
  by_cases hq : 0 ≤ q
  · exact ⟨(min_le_left _ _).trans (Real.rpow_le_rpow hε.le hl hq),
      (Real.rpow_le_rpow (cappedGradientBase_pos ε L hε hL a).le hu hq).trans (le_max_right _ _)⟩
  · have hq' : q ≤ 0 := le_of_lt (lt_of_not_ge hq)
    exact ⟨(min_le_right _ _).trans
        (Real.rpow_le_rpow_of_nonpos (cappedGradientBase_pos ε L hε hL a) hu hq'),
      (Real.rpow_le_rpow_of_nonpos hε hl hq').trans (le_max_left _ _)⟩

theorem cappedRegularizedTensor_global_bounds (p γ ε L : ℝ) (hp : 1 < p) (hγ : 0 ≤ γ)
    (hε : 0 < ε) (hL : 0 < L) (a v : E) :
    (γ * min (ε ^ ((p - 2) / 2)) ((ε + L) ^ ((p - 2) / 2))) * min 1 (p - 1) * ‖v‖ ^ 2 ≤
      ⟪v, cappedRegularizedTensor p γ ε L a v⟫_ℝ ∧
    ⟪v, cappedRegularizedTensor p γ ε L a v⟫_ℝ ≤
      (γ * max (ε ^ ((p - 2) / 2)) ((ε + L) ^ ((p - 2) / 2))) * max 1 (p - 1) * ‖v‖ ^ 2 := by
  obtain ⟨hlo, hup⟩ := cappedRegularizedTensor_relative_bounds p γ ε L hγ hε hL a v
  obtain ⟨hpowlo, hpowhi⟩ := cappedGradientBase_rpow_bounds ((p - 2) / 2) ε L hε hL a
  constructor
  · exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpowlo hγ)
        (le_min (by norm_num) (by linarith))) (sq_nonneg _)).trans hlo
  · exact hup.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpowhi hγ)
        (le_trans (by norm_num : (0 : ℝ) ≤ 1) (le_max_left _ _))) (sq_nonneg _))


end WeightedCalderon.CriticalRegularity
