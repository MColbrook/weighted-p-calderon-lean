module

public import CappedRelativeLevelEllipticity

/-! Actual cap-uniform comparison of the genuine radial weight with sigma.
The real rational capped base and true relative annulus prove both weight
ratios, for every real power, including the singular p<2 branch. Constants
precede original caps, amplitude and state. No absolute zero-level floor
or original regularity conclusion is inferred. This exposes and reuses
the actual ratio argument of CappedRelativeLevelEllipticity with attribution.
Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option backward.isDefEq.respectTransparency false

theorem exists_uniform_capped_radial_weight_relative_level_bounds
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (p θ B : ℝ) (hθ : 0<θ) (hθ1 : θ≤1) :
    ∃ α Λ : ℝ,0<α ∧ 0≤Λ ∧
      ∀ μ ε L : ℝ,0<μ → μ≤B → 0<ε → 1≤L →
      ∀ a : E,θ*μ≤‖a‖ → ‖a‖≤μ →
        α*((ε+μ^2)^((p-2)/2))≤cappedGradientBase ε L a^((p-2)/2) ∧
        cappedGradientBase ε L a^((p-2)/2)≤Λ*((ε+μ^2)^((p-2)/2)) := by
  let c := θ^2/(1+B^2)
  let r := (p-2)/2
  let ρ0 := min (c^r) 1
  let ρ1 := max (c^r) 1
  have hc : 0 < c := div_pos (sq_pos_of_pos hθ) (by positivity)
  have hρ0 : 0 < ρ0 := lt_min (Real.rpow_pos_of_pos hc _) zero_lt_one
  have hρ1 : 0 ≤ ρ1 := zero_le_one.trans (le_max_right _ _)
  refine ⟨ρ0,ρ1,hρ0,hρ1,?_⟩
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
  have hσ : 0<(ε+μ^2)^r := Real.rpow_pos_of_pos hden _
  have heq : (ε+μ^2)^r*(((ε+μ^2)^r)⁻¹*cappedGradientBase ε L a^r)=
      cappedGradientBase ε L a^r := by field_simp [hσ.ne']
  have hlo' := mul_le_mul_of_nonneg_left hpow.1 hσ.le
  have hhi' := mul_le_mul_of_nonneg_left hpow.2 hσ.le
  rw [heq] at hlo' hhi'
  constructor <;> nlinarith only [hlo',hhi']

end WeightedCalderon.CriticalRegularity
