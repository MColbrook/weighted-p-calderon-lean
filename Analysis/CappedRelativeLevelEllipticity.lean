module

public import CappedLevelEllipticity

/-!
# Actual scale-uniform capped ellipticity on relative gradient levels

At theta*mu<=|q|<=mu<=B, the true capped base is between
(theta-squared/(1+B-squared))*(epsilon+mu-squared) and epsilon+mu-squared.
The normalized tensor divided by (epsilon+mu-squared)^((p-2)/2) therefore
has positive lower ellipticity and finite operator norm constants chosen
before mu, epsilon and L. This retains the common constitutive scale and
avoids falsely using absolute annular bounds as scale-invariant bounds.
The positive relative level theta remains explicit, so no assertion at
the zero-gradient set or original Holder regularity is made here.
Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set
open scoped InnerProductSpace ContDiff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem cappedGradientBase_relative_level_bounds (θ B μ ε L : ℝ)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hμ : 0 < μ) (hμB : μ ≤ B)
    (hε : 0 < ε) (hL : 1 ≤ L) (a : E)
    (halow : θ*μ ≤ ‖a‖) (hahi : ‖a‖ ≤ μ) :
    (θ^2/(1+B^2))*(ε+μ^2) ≤ cappedGradientBase ε L a ∧
      cappedGradientBase ε L a ≤ ε+μ^2 := by
  have hθsq : θ^2 ≤ 1 := by simpa using pow_le_pow_left₀ hθ.le hθ1 2
  have hc : θ^2/(1+B^2) ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith [sq_nonneg B])
  have hslo : θ^2*μ^2 ≤ ‖a‖^2 := by
    simpa only [mul_pow] using pow_le_pow_left₀ (mul_pos hθ hμ).le halow 2
  have hshi : ‖a‖^2 ≤ μ^2 := pow_le_pow_left₀ (norm_nonneg _) hahi 2
  have hsB : ‖a‖^2 ≤ B^2 := pow_le_pow_left₀ (norm_nonneg _) (hahi.trans hμB) 2
  have hfrac : θ^2*μ^2/(1+B^2) ≤ ‖a‖^2/(1+‖a‖^2) := by
    exact (div_le_div_of_nonneg_right hslo (by positivity)).trans
      (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith))
  have hbare := cappedGradientBase_ge_norm_fraction 0 L (by norm_num) hL a
  have hlower : ε+‖a‖^2/(1+‖a‖^2) ≤ cappedGradientBase ε L a := by
    dsimp only [cappedGradientBase] at hbare ⊢
    linarith
  constructor
  · have hεc := mul_le_mul_of_nonneg_right hc hε.le
    have hl : ε+θ^2*μ^2/(1+B^2) ≤ cappedGradientBase ε L a := by linarith only [hfrac,hlower]
    calc
      (θ^2/(1+B^2))*(ε+μ^2) = ε*(θ^2/(1+B^2))+θ^2*μ^2/(1+B^2) := by ring
      _ ≤ ε+θ^2*μ^2/(1+B^2) := by nlinarith only [hεc]
      _ ≤ cappedGradientBase ε L a := hl
  · exact (cappedGradientBase_le_epsilon_norm_sq ε L (zero_lt_one.trans_le hL) a).trans (by linarith)

theorem exists_uniform_normalized_capped_tensor_relative_level_bounds
    (p θ B : ℝ) (hp : 1 < p) (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    ∃ α Λ : ℝ, 0 < α ∧ 0 ≤ Λ ∧
      ∀ μ ε L : ℝ, 0 < μ → μ ≤ B → 0 < ε → 1 ≤ L →
      ∀ a : E, θ*μ ≤ ‖a‖ → ‖a‖ ≤ μ →
        ‖((ε+μ^2)^((p-2)/2))⁻¹ • cappedRegularizedTensor p 1 ε L a‖ ≤ Λ ∧
        ∀ v : E, α*‖v‖^2 ≤
          ⟪(((ε+μ^2)^((p-2)/2))⁻¹ • cappedRegularizedTensor p 1 ε L a) v,v⟫_ℝ := by
  let c := θ^2/(1+B^2)
  let r := (p-2)/2
  let ρ0 := min (c^r) 1
  let ρ1 := max (c^r) 1
  have hc : 0 < c := div_pos (sq_pos_of_pos hθ) (by positivity)
  have hρ0 : 0 < ρ0 := lt_min (Real.rpow_pos_of_pos hc _) zero_lt_one
  have hρ1 : 0 ≤ ρ1 := zero_le_one.trans (le_max_right _ _)
  have hm : 0 < min 1 (p-1) := lt_min zero_lt_one (by linarith)
  have hM : 0 ≤ max 1 (p-1) := zero_le_one.trans (le_max_left _ _)
  refine ⟨ρ0*min 1 (p-1),ρ1*max 1 (p-1),mul_pos hρ0 hm,mul_nonneg hρ1 hM,?_⟩
  intro μ ε L hμ hμB hε hL a halow hahi
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hden : 0 < ε+μ^2 := add_pos_of_pos_of_nonneg hε (sq_nonneg _)
  have hbase := cappedGradientBase_pos ε L hε hLp a
  obtain ⟨hlo,hhi⟩ := cappedGradientBase_relative_level_bounds θ B μ ε L hθ hθ1 hμ hμB hε hL a halow hahi
  have hratio : c ≤ cappedGradientBase ε L a/(ε+μ^2) ∧
      cappedGradientBase ε L a/(ε+μ^2) ≤ 1 :=
    ⟨(le_div_iff₀ hden).mpr hlo,(div_le_one hden).mpr hhi⟩
  have hfactor : (cappedGradientBase ε L a/(ε+μ^2))^r =
      ((ε+μ^2)^r)⁻¹*cappedGradientBase ε L a^r := by
    rw [Real.div_rpow hbase.le hden.le,div_eq_mul_inv,mul_comm]
  have hpow : ρ0 ≤ ((ε+μ^2)^r)⁻¹*cappedGradientBase ε L a^r ∧
      ((ε+μ^2)^r)⁻¹*cappedGradientBase ε L a^r ≤ ρ1 := by
    rw [← hfactor]
    by_cases hr : 0 ≤ r
    · constructor
      · exact (min_le_left _ _).trans (Real.rpow_le_rpow hc.le hratio.1 hr)
      · simpa only [Real.one_rpow] using
          (Real.rpow_le_rpow (div_pos hbase hden).le hratio.2 hr).trans (le_max_right (c^r) (1^r))
    · have hr' : r ≤ 0 := le_of_lt (lt_of_not_ge hr)
      constructor
      · simpa only [Real.one_rpow] using
          (min_le_right (c^r) (1^r)).trans (Real.rpow_le_rpow_of_nonpos (div_pos hbase hden) hratio.2 hr')
      · exact (Real.rpow_le_rpow_of_nonpos hc hratio.1 hr').trans (le_max_left _ _)
  have hσ : 0 < (ε+μ^2)^r := Real.rpow_pos_of_pos hden _
  constructor
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hσ)]
    have ht := capped_tensor_relative_opNorm_le p 1 ε L hp (by norm_num) hε hLp a
    simp only [one_mul] at ht
    have hh := (mul_le_mul_of_nonneg_left ht (inv_nonneg.mpr hσ.le)).trans
      (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hpow.2 hM)
    exact hh
  · intro v
    change (ρ0*min 1 (p-1))*‖v‖^2 ≤
      ⟪(((ε+μ^2)^r)⁻¹) • (cappedRegularizedTensor p 1 ε L a v),v⟫_ℝ
    rw [real_inner_comm,inner_smul_right]
    have ht := (cappedRegularizedTensor_relative_bounds p 1 ε L (by norm_num) hε hLp a v).1
    simp only [one_mul] at ht
    have hl := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow.1 hm.le) (sq_nonneg ‖v‖)
    have hh := hl.trans (by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left ht (inv_nonneg.mpr hσ.le))
    simpa only [mul_assoc] using hh


end WeightedCalderon.CriticalRegularity
