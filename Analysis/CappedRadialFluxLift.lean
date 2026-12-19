module
public import CappedRegularizedFlux

/-! A literal radial preimage of the actual capped flux under its derivative.
The longitudinal fraction is proved to lie in [0,1], so the denominator is at
least min(1,p-1)>0 for every p>1. The constructed lift has a bound independent
of both caps. This supplies the metric divergence-load structure needed when
the full derivative tensor can degenerate. Only constitutive algebra is used.
Reuse: CappedRegularizedFlux and Mathlib norm/real algebra; Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open scoped InnerProductSpace ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def cappedRadialFraction (ε L : ℝ) (a : E) : ℝ :=
  L^2*‖a‖^2/((L+‖a‖^2)^2*cappedGradientBase ε L a)

def cappedRadialFluxLift (p ε L d : ℝ) (a : E) : E :=
  (d/(1+(p-2)*cappedRadialFraction ε L a)) • a

theorem cappedRadialFraction_bounds
    (ε L : ℝ) (hε : 0 < ε) (hL : 0 < L) (a : E) :
    0 ≤ cappedRadialFraction ε L a ∧ cappedRadialFraction ε L a ≤ 1 := by
  have hd : 0 < L+‖a‖^2 := add_pos_of_pos_of_nonneg hL (sq_nonneg _)
  have hb := cappedGradientBase_pos ε L hε hL a
  have hden : 0 < (L+‖a‖^2)^2*cappedGradientBase ε L a :=
    mul_pos (sq_pos_of_pos hd) hb
  have heq : (L+‖a‖^2)^2*cappedGradientBase ε L a =
      ε*(L+‖a‖^2)^2+L*‖a‖^2*(L+‖a‖^2) := by
    dsimp only [cappedGradientBase]
    field_simp [hd.ne'] <;> ring
  have hpoly : L^2*‖a‖^2 ≤ (L+‖a‖^2)^2*cappedGradientBase ε L a := by
    rw [heq]
    nlinarith only [mul_nonneg hε.le (sq_nonneg (L+‖a‖^2)),
      mul_nonneg hL.le (sq_nonneg (‖a‖^2))]
  exact ⟨div_nonneg (by positivity) hden.le,(div_le_one₀ hden).mpr hpoly⟩

theorem cappedRegularizedTensor_radial
    (p ε L : ℝ) (a : E) :
    cappedRegularizedTensor p 1 ε L a a =
      (cappedGradientBase ε L a^((p-2)/2)*
        (1+(p-2)*cappedRadialFraction ε L a)) • a := by
  simp only [cappedRegularizedTensor,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply,innerSL_apply_apply,
    real_inner_self_eq_norm_sq,one_mul,smul_smul,←add_smul]
  congr 1
  dsimp only [cappedRadialFraction]
  ring

theorem cappedRadialFluxLift_identity_and_bound
    (p ε L d : ℝ) (hp : 1 < p) (hε : 0 < ε) (hL : 0 < L) (a : E) :
    cappedRegularizedTensor p 1 ε L a (cappedRadialFluxLift p ε L d a) =
        d • cappedRegularizedFlux p 1 ε L a ∧
      ‖cappedRadialFluxLift p ε L d a‖ ≤ |d|/min 1 (p-1)*‖a‖ := by
  obtain ⟨hτ0,hτ1⟩ := cappedRadialFraction_bounds ε L hε hL a
  have hRadBounds := scalar_quadratic_bounds p 1 (cappedRadialFraction ε L a)
    zero_le_one hτ0 hτ1
  have hm : 0 < min 1 (p-1) := lt_min zero_lt_one (by linarith)
  have hRadPositive : 0 < 1+(p-2)*cappedRadialFraction ε L a := by
    have hl : min 1 (p-1) ≤ 1+(p-2)*cappedRadialFraction ε L a := by
      simpa only [mul_one] using hRadBounds.1
    exact hm.trans_le hl
  constructor
  · rw [cappedRadialFluxLift,map_smul,cappedRegularizedTensor_radial,smul_smul]
    simp only [cappedRegularizedFlux,one_mul,smul_smul]
    congr 1
    field_simp [hRadPositive.ne'] <;> ring
  · rw [cappedRadialFluxLift,norm_smul,Real.norm_eq_abs,abs_div,abs_of_pos hRadPositive]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg a)
    apply div_le_div_of_nonneg_left (abs_nonneg d) hm
    simpa only [mul_one] using hRadBounds.1

end WeightedCalderon.CriticalRegularity
