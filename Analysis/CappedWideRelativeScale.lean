module

public import CappedRelativeRadialWeight
import Mathlib.Tactic

/-! Actual comparison at the ORIGINAL constitutive scale on a wider annulus.
The upper amplitude D*mu is permitted without replacing the final sigma by
epsilon+(D*mu)^2. Fixed dilation of the scalar scale is proved for EVERY real
power, so both singular and degenerate p regimes are retained. Constants are
chosen before mu, epsilon, cap and state. Codex AI;
reuses the attributed exact rational-cap relative-weight argument. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option backward.isDefEq.respectTransparency false

theorem constitutive_scale_fixed_dilation_bounds
    (D r mu eps : ℝ) (hD : 1 ≤ D) (heps : 0 < eps) :
    (min 1 ((D^2)^r))*(eps+mu^2)^r ≤ (eps+(D*mu)^2)^r ∧
      (eps+(D*mu)^2)^r ≤ (max 1 ((D^2)^r))*(eps+mu^2)^r := by
  let a := eps+mu^2
  let b := eps+(D*mu)^2
  have hDp : 0 < D := zero_lt_one.trans_le hD
  have hDD : 1 ≤ D^2 := by nlinarith only [hD]
  have ha : 0 < a := by dsimp only [a]; positivity
  have hb : 0 < b := by dsimp only [b]; positivity
  have hab : a ≤ b := by
    have hh := mul_le_mul_of_nonneg_right hDD (sq_nonneg mu)
    dsimp only [a,b]
    rw [mul_pow]
    nlinarith only [hh]
  have hba : b ≤ D^2*a := by
    have hh := mul_le_mul_of_nonneg_right hDD heps.le
    dsimp only [a,b]
    rw [mul_pow]
    nlinarith only [hh]
  have haP : 0 ≤ a^r := (Real.rpow_pos_of_pos ha r).le
  by_cases hr : 0 ≤ r
  · have hlo := Real.rpow_le_rpow ha.le hab hr
    have hhi := Real.rpow_le_rpow hb.le hba hr
    rw [Real.mul_rpow (sq_nonneg D) ha.le] at hhi
    constructor
    · exact (mul_le_mul_of_nonneg_right (min_le_left 1 ((D^2)^r)) haP).trans
        (by simpa only [one_mul] using hlo)
    · exact hhi.trans (mul_le_mul_of_nonneg_right (le_max_right 1 ((D^2)^r)) haP)
  · have hr0 : r ≤ 0 := (lt_of_not_ge hr).le
    have hlo := Real.rpow_le_rpow_of_nonpos hb hba hr0
    have hhi := Real.rpow_le_rpow_of_nonpos ha hab hr0
    rw [Real.mul_rpow (sq_nonneg D) ha.le] at hlo
    constructor
    · exact (mul_le_mul_of_nonneg_right (min_le_right 1 ((D^2)^r)) haP).trans hlo
    · exact hhi.trans (by simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (le_max_left 1 ((D^2)^r)) haP)

theorem exists_uniform_capped_radial_weight_wide_relative_annulus
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (p theta D B : ℝ) (htheta : 0 < theta) (hthetaD : theta ≤ D) (hD : 1 ≤ D) :
    ∃ alpha Lambda : ℝ,0 < alpha ∧ 0 ≤ Lambda ∧
      ∀ mu eps L : ℝ,0 < mu → mu ≤ B → 0 < eps → 1 ≤ L →
      ∀ a : E,theta*mu ≤ ‖a‖ → ‖a‖ ≤ D*mu →
        alpha*((eps+mu^2)^((p-2)/2)) ≤ cappedGradientBase eps L a^((p-2)/2) ∧
        cappedGradientBase eps L a^((p-2)/2) ≤ Lambda*((eps+mu^2)^((p-2)/2)) := by
  have hDp : 0 < D := zero_lt_one.trans_le hD
  have htheta' : 0 < theta/D := div_pos htheta hDp
  have htheta1 : theta/D ≤ 1 := (div_le_one hDp).mpr hthetaD
  obtain ⟨alpha0,Lambda0,halpha0,hLambda0,hWeight⟩ :=
    exists_uniform_capped_radial_weight_relative_level_bounds
      (E := E) p (theta/D) (D*B) htheta' htheta1
  let r := (p-2)/2
  let lower := min 1 ((D^2)^r)
  let upper := max 1 ((D^2)^r)
  have hlower : 0 < lower := lt_min zero_lt_one
    (Real.rpow_pos_of_pos (sq_pos_of_pos hDp) _)
  have hupper : 0 ≤ upper := zero_le_one.trans (le_max_left _ _)
  refine ⟨alpha0*lower,Lambda0*upper,mul_pos halpha0 hlower,
    mul_nonneg hLambda0 hupper,?_⟩
  intro mu eps L hmu hmuB heps hL a haLow haHigh
  have hLower : (theta/D)*(D*mu) ≤ ‖a‖ := by
    have he : (theta/D)*(D*mu)=theta*mu := by field_simp [hDp.ne']
    rw [he]
    exact haLow
  obtain ⟨hlo,hhi⟩ := hWeight (D*mu) eps L (mul_pos hDp hmu)
    (mul_le_mul_of_nonneg_left hmuB hDp.le) heps hL a hLower haHigh
  obtain ⟨hscaleLo,hscaleHi⟩ := constitutive_scale_fixed_dilation_bounds D r mu eps hD heps
  change lower*(eps+mu^2)^r ≤ (eps+(D*mu)^2)^r at hscaleLo
  change (eps+(D*mu)^2)^r ≤ upper*(eps+mu^2)^r at hscaleHi
  change alpha0*(eps+(D*mu)^2)^r ≤ cappedGradientBase eps L a^r at hlo
  change cappedGradientBase eps L a^r ≤ Lambda0*(eps+(D*mu)^2)^r at hhi
  constructor
  · have hh := mul_le_mul_of_nonneg_left hscaleLo halpha0.le
    change (alpha0*lower)*(eps+mu^2)^r ≤ cappedGradientBase eps L a^r
    nlinarith only [hh,hlo]
  · have hh := mul_le_mul_of_nonneg_left hscaleHi hLambda0
    change cappedGradientBase eps L a^r ≤ (Lambda0*upper)*(eps+mu^2)^r
    nlinarith only [hh,hhi]

end WeightedCalderon.CriticalRegularity
