module

public import CappedRelativeLevelEllipticity
public import CappedJointFluxLimit

/-!
# Actual linear amplitude bound for the normalized capped flux

One constant precedes every local amplitude mu, positive epsilon and L>=1.
After dividing by (epsilon+mu-squared)^((p-2)/2), the true capped flux has
norm at most C*mu whenever |q|<=mu<=B. Both singular and degenerate ranges
p>1 are retained. The negative-power case treats epsilon-dominated and
gradient-dominated scales separately and never asserts continuity of a
singular power at zero. This supplies a true scale-linear forcing budget;
it does not itself prove gradient Holder continuity.
Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set
open scoped InnerProductSpace ContDiff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem capped_flux_norm_growth_of_nonpositive_exponent (p B μ ε L : ℝ)
    (hp : 1 < p) (hr : (p-2)/2 ≤ 0) (hμ : 0 < μ) (hμB : μ ≤ B)
    (hε : 0 < ε) (hL : 1 ≤ L) (a : E) (ha : ‖a‖ ≤ μ) :
    ‖cappedRegularizedFlux p 1 ε L a‖ ≤ (1+B^2)^|(p-2)/2| * μ^(p-1) := by
  let ε0 := min ε 1
  have hε0 : 0 < ε0 := lt_min hε zero_lt_one
  have hε01 : ε0 ≤ 1 := min_le_right _ _
  have hε0ε : ε0 ≤ ε := min_le_left _ _
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hbase0 := cappedGradientBase_pos ε0 L hε0 hLp a
  have hbase := cappedGradientBase_pos ε L hε hLp a
  have hb : cappedGradientBase ε0 L a ≤ cappedGradientBase ε L a := by
    dsimp only [cappedGradientBase]
    linarith
  have hm := Real.rpow_le_rpow_of_nonpos hbase0 hb hr
  have hnorm : ‖cappedRegularizedFlux p 1 ε L a‖ ≤ ‖cappedRegularizedFlux p 1 ε0 L a‖ := by
    simp only [cappedRegularizedFlux,one_mul,norm_smul,Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos hbase ((p-2)/2)),
      abs_of_pos (Real.rpow_pos_of_pos hbase0 ((p-2)/2))]
    exact mul_le_mul_of_nonneg_right hm (norm_nonneg _)
  have hmin : min 1 (p-1) = p-1 := min_eq_right (by linarith)
  have hg := cappedRegularizedFlux_uniform_norm_bound p 1 ε0 L hp hε0 hε01 hL a μ hμ.le ha
  simp only [abs_one,one_mul,hmin] at hg
  have hs : μ^2 ≤ B^2 := pow_le_pow_left₀ hμ.le hμB 2
  exact hnorm.trans (hg.trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (by positivity : 0 ≤ 1+μ^2) (by linarith) (abs_nonneg _))
      (Real.rpow_nonneg hμ.le _)))

theorem exists_uniform_capped_flux_relative_scale_bound (p B : ℝ) (hp : 1 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ μ ε L : ℝ, 0 < μ → μ ≤ B → 0 < ε → 1 ≤ L →
      ∀ a : E, ‖a‖ ≤ μ → ‖cappedRegularizedFlux p 1 ε L a‖ ≤
        C*((ε+μ^2)^((p-2)/2))*μ := by
  let r := (p-2)/2
  let C1 := (2 : ℝ)^|r|
  let C2 := (1+B^2)^|r|
  let C := 1+C1+C1*C2
  have hC1 : 0 ≤ C1 := Real.rpow_nonneg (by norm_num) _
  have hC2 : 0 ≤ C2 := Real.rpow_nonneg (by positivity) _
  have hC : 0 < C := by dsimp only [C]; positivity
  have hCge1 : 1 ≤ C := by dsimp only [C]; nlinarith only [hC1,mul_nonneg hC1 hC2]
  have hCgeC1 : C1 ≤ C := by dsimp only [C]; nlinarith only [mul_nonneg hC1 hC2]
  have hCgeProd : C1*C2 ≤ C := by dsimp only [C]; linarith only [hC1]
  refine ⟨C,hC,?_⟩
  intro μ ε L hμ hμB hε hL a ha
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hbase := cappedGradientBase_pos ε L hε hLp a
  have hden : 0 < ε+μ^2 := add_pos_of_pos_of_nonneg hε (sq_nonneg _)
  have hσ : 0 < (ε+μ^2)^r := Real.rpow_pos_of_pos hden _
  have hflux : ‖cappedRegularizedFlux p 1 ε L a‖ = cappedGradientBase ε L a^r*‖a‖ := by
    simp only [cappedRegularizedFlux,one_mul,norm_smul,Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos hbase ((p-2)/2)),r]
  by_cases hr : 0 ≤ r
  · have hb := (cappedGradientBase_le_epsilon_norm_sq ε L hLp a).trans
      (show ε+‖a‖^2 ≤ ε+μ^2 by nlinarith [pow_le_pow_left₀ (norm_nonneg _) ha 2])
    have hpw := Real.rpow_le_rpow hbase.le hb hr
    rw [hflux]
    exact (mul_le_mul hpw ha (norm_nonneg _) hσ.le).trans
      (by nlinarith only [mul_le_mul_of_nonneg_right hCge1 (mul_nonneg hσ.le hμ.le)])
  · have hr' : r ≤ 0 := le_of_lt (lt_of_not_ge hr)
    have hcancel : C1*(2 : ℝ)^r = 1 := by
      dsimp only [C1]
      rw [abs_of_nonpos hr',← Real.rpow_add (by norm_num : (0 : ℝ) < 2),neg_add_cancel,Real.rpow_zero]
    have hdouble (x : ℝ) (hx : 0 ≤ x) : C1*(2*x)^r = x^r := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hx,← mul_assoc,hcancel,one_mul]
    by_cases hlarge : μ^2 ≤ ε
    · have hpw := Real.rpow_le_rpow_of_nonpos hden (show ε+μ^2 ≤ 2*ε by linarith) hr'
      have hn := mul_le_mul_of_nonneg_left hpw hC1
      rw [hdouble ε hε.le] at hn
      have hb : ε ≤ cappedGradientBase ε L a := (cappedGradientBase_bounds ε L hLp a).1
      have hwa := Real.rpow_le_rpow_of_nonpos hε hb hr'
      have hh := (mul_le_mul_of_nonneg_right hwa (norm_nonneg a)).trans
        (mul_le_mul hn ha (norm_nonneg _) (mul_nonneg hC1 hσ.le))
      rw [← hflux] at hh
      exact hh.trans (by nlinarith only [mul_le_mul_of_nonneg_right hCgeC1 (mul_nonneg hσ.le hμ.le)])
    · have hsmall : ε ≤ μ^2 := le_of_lt (lt_of_not_ge hlarge)
      have hpw := Real.rpow_le_rpow_of_nonpos hden (show ε+μ^2 ≤ 2*μ^2 by linarith) hr'
      have hn := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpw hC1) hμ.le
      rw [hdouble (μ^2) (sq_nonneg _)] at hn
      have hid : (μ^2)^r*μ = μ^(p-1) := by
        have hs : (μ^2)^r = μ^(2*r) := by
          simpa using (Real.rpow_natCast_mul hμ.le 2 r).symm
        calc
          (μ^2)^r*μ = μ^(2*r)*μ^1 := by rw [hs,Real.rpow_one]
          _ = μ^(2*r+1) := (Real.rpow_add hμ _ _).symm
          _ = μ^(p-1) := by congr 1; dsimp only [r]; ring
      rw [hid] at hn
      have hg := capped_flux_norm_growth_of_nonpositive_exponent p B μ ε L hp hr' hμ hμB hε hL a ha
      have hh := hg.trans (mul_le_mul_of_nonneg_left hn hC2)
      change ‖cappedRegularizedFlux p 1 ε L a‖ ≤ C*((ε+μ^2)^r)*μ
      exact hh.trans (by nlinarith only [mul_le_mul_of_nonneg_right hCgeProd (mul_nonneg hσ.le hμ.le)])

theorem exists_uniform_normalized_capped_flux_bound (p B : ℝ) (hp : 1 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ μ ε L : ℝ, 0 < μ → μ ≤ B → 0 < ε → 1 ≤ L →
      ∀ a : E, ‖a‖ ≤ μ →
        ‖((ε+μ^2)^((p-2)/2))⁻¹ • cappedRegularizedFlux p 1 ε L a‖ ≤ C*μ := by
  obtain ⟨C,hC,hbound⟩ := exists_uniform_capped_flux_relative_scale_bound (E := E) p B hp
  refine ⟨C,hC,?_⟩
  intro μ ε L hμ hμB hε hL a ha
  have hσ : 0 < (ε+μ^2)^((p-2)/2) := Real.rpow_pos_of_pos (by positivity) _
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hσ)]
  exact (mul_le_mul_of_nonneg_left (hbound μ ε L hμ hμB hε hL a ha) (inv_nonneg.mpr hσ.le)).trans_eq (by field_simp [hσ.ne'])


end WeightedCalderon.CriticalRegularity
