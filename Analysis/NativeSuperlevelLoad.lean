module

public import CappedWeightedSobolevGain

/-!
# The actual restricted scalar load has the superlevel measure bound

For genuine L2 classes, an actual bounded scalar load restricted to a
measurable set has squared L2 norm at most M-squared times its actual
measure. The native representative and its actual integral norm identity
are used; no desired forcing norm budget is supplied.
Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter
open scoped ENNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

theorem L2_restricted_load_norm_sq_le {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (f g : Lp ℝ 2 μ)
    (E : Set X) (hE : MeasurableSet E) (M : ℝ) (hM : 0 ≤ M)
    (hf : ∀ᵐ x ∂μ, ‖f x‖ ≤ M)
    (hg : (g : X → ℝ) =ᵐ[μ] E.indicator f) :
    ‖g‖^2 ≤ M^2*μ.real E := by
  classical
  have hgi : Integrable (fun x => ‖g x‖^2) μ := by
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using
      (Lp.memLp g).integrable_norm_rpow
        (by norm_num : (2 : ENNReal) ≠ 0) (by norm_num : (2 : ENNReal) ≠ ⊤)
  have hei : Integrable (E.indicator (fun _ : X => M^2)) μ := (integrable_const _).indicator hE
  have hle : (fun x => ‖g x‖^2) ≤ᵐ[μ] E.indicator (fun _ : X => M^2) := by
    filter_upwards [hf,hg] with x hfx hgx
    by_cases hx : x ∈ E
    · simp only [hgx,indicator_of_mem hx]
      exact pow_le_pow_left₀ (norm_nonneg _) hfx 2
    · simp only [hgx,indicator_of_notMem hx,norm_zero,zero_pow (by norm_num : 2 ≠ 0),le_refl]
  rw [real_L2_norm_sq_integral μ g]
  calc
    _ ≤ ∫ x, E.indicator (fun _ : X => M^2) x ∂μ := integral_mono_ae hgi hei hle
    _ = _ := by rw [integral_indicator hE,setIntegral_const,smul_eq_mul,mul_comm]


end WeightedCalderon.CriticalRegularity
