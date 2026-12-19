module

public import PDE.Elliptic.Regularity.Interior.DeGiorgi.PowerDecay
public import QuarterBallRadii

/-!
# Actual vector geometric ranges give a positive power at every radius

This generalizes the pinned PDEAtlas PowerDecay real-valued quarter-scale
proof to an arbitrary normed additive target and every fixed 0<a<1.
A genuine positive exponent gamma<1 is constructed from logarithms of
the actual contraction factors. The adjacent actual geometric radius
gives the literal power bound; no Holder or modulus premise is supplied
beyond the displayed geometric range. The final identity identifies the
actual two-quarter-scale source windows with ratio 1/16.
Reuse: PDEAtlas Team Apache2.0, immutable commit
5667695a5658fd715b2b0066e961f33fe056b258, DeGiorgi/PowerDecay.lean.
New vector/ratio generalization: Codex AI.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Metric Set
open scoped ENNReal NNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

theorem exists_power_exponent_for_geometric_contraction {a ρ : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ γ : ℝ≥0,0 < γ ∧ γ < 1 ∧ ρ ≤ a^(γ : ℝ) := by
  have hb : Real.log a < 0 := Real.log_neg ha ha1
  let β := Real.log ρ/Real.log a
  have hβ : 0 < β := div_pos_of_neg_of_neg (Real.log_neg hρ hρ1) hb
  let γ : ℝ≥0 := ⟨min (1/2) β,(lt_min (by norm_num) hβ).le⟩
  refine ⟨γ,lt_min (by norm_num) hβ,?_,?_⟩
  · change min (1/2 : ℝ) β < 1
    exact lt_of_le_of_lt (min_le_left _ _) (by norm_num : (1/2 : ℝ) < 1)
  · apply (Real.le_rpow_iff_log_le hρ ha).mpr
    calc
      Real.log ρ=β*Real.log a := (div_mul_cancel₀ _ hb.ne).symm
      _ ≤ (γ : ℝ)*Real.log a := mul_le_mul_of_nonpos_right (min_le_right _ _) hb.le

theorem exists_vector_power_range_of_geometric_range
    {X F : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [NormedAddCommGroup F]
    {μ : Measure X} {a ρ : ℝ} (ha : 0 < a) (ha1 : a < 1) (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ (γ : ℝ≥0) (C : ℝ),0 < γ ∧ γ < 1 ∧ 0 < C ∧
      ∀ (v : X → F) (z : X) (R : ℝ),0 < R → ∀ M : ℝ,0 < M →
        (∀ j : ℕ,∃ d : F,∀ᵐ x ∂μ.restrict (ball z (a^j*R)),‖v x-d‖ ≤ ρ^j*M) →
        ∀ r : ℝ,0 < r → r ≤ R → ∃ d : F,
          ∀ᵐ x ∂μ.restrict (ball z r),‖v x-d‖ ≤ C*(r/R)^(γ : ℝ)*M := by
  obtain ⟨γ,hγ,hγ1,hpower⟩ := exists_power_exponent_for_geometric_contraction ha ha1 hρ hρ1
  let b := a^(γ : ℝ)
  have hb : 0 < b := Real.rpow_pos_of_pos ha _
  refine ⟨γ,b⁻¹,hγ,hγ1,inv_pos.mpr hb,?_⟩
  intro v z R hR M hM hdecay r hr hrR
  obtain ⟨j,hjlt,hjle⟩ := exists_nat_pow_near_of_lt_one
    (div_pos hr hR) ((div_le_one hR).mpr hrR) ha ha1
  obtain ⟨d,hd⟩ := hdecay j
  have hrj : r ≤ a^j*R := (div_le_iff₀ hR).mp hjle
  have hp : b^(j+1) ≤ (r/R)^(γ : ℝ) := by
    have h := Real.rpow_le_rpow (pow_nonneg ha.le _) hjlt.le γ.coe_nonneg
    rw [← Real.rpow_natCast_mul ha.le,mul_comm (↑(j+1) : ℝ) (γ : ℝ),Real.rpow_mul_natCast ha.le] at h
    exact h
  have hfactor : ρ^j ≤ b⁻¹*(r/R)^(γ : ℝ) := by
    apply (pow_le_pow_left₀ hρ.le hpower j).trans
    change b^j ≤ b⁻¹*(r/R)^(γ : ℝ)
    have h := (le_div_iff₀ hb).mpr (show b^j*b ≤ (r/R)^(γ : ℝ) by simpa only [pow_succ] using hp)
    exact h.trans_eq (by rw [div_eq_mul_inv,mul_comm])
  refine ⟨d,?_⟩
  filter_upwards [hd.filter_mono (ae_mono (Measure.restrict_mono (ball_subset_ball hrj) le_rfl))] with x hx
  exact hx.trans (mul_le_mul_of_nonneg_right hfactor hM.le)

theorem quarterRadius_two_scales (R : ℝ) (N : ℕ) :
    quarterRadius R (2*N+2)=(1/16 : ℝ)^N*(R/16) := by
  rw [quarterRadius_eq_pow,show 2*N+2=2*(N+1) by omega,pow_mul]
  norm_num only [one_div_pow,show (4 : ℝ)^2=16 by norm_num] 
  rw [pow_succ]
  ring


end WeightedCalderon.CriticalRegularity
