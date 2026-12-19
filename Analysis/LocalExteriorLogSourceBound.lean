module
public import ExteriorLogSourceBound
public import CappedWeightedPowerSize

/-! True first-log-derivative forcing bound for relative exterior energy.
Actual f=Jcap(DU) dot Db gives f^2/rho <= |Db|_infinity^2 rho|DU|^2.
The real Cauchy-Schwarz/square/division argument and genuine integrability
are proved; no derivative of f or Hessian of b is required.
This adaptation uses the actual Db bound ONLY on the physical domain Ω;
no coefficient bound on an ambient extension enters the constants.
Attributed direct adaptation of ExteriorLogSourceBound, Codex AI. This is a
constitutive/Bochner bridge, with its source identity and smooth-data bound
constructed separately from the original weak state. Reuse attributed
actual weighted-power size and Mathlib Hilbert algebra; Codex AI.
-/
@[expose] public noncomputable section
namespace WeightedCalderon.Extension
open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.CriticalRegularity
open scoped ENNReal NNReal Sobolev ContDiff InnerProductSpace RealInnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 200000

 theorem capped_log_source_normalized_square_le_on_domain {n : ℕ} {Ω : Set (Space n)}
    (hΩ : IsOpen Ω) (p ε L : ℝ) (hε : 0 < ε) (hL : 0 < L)
    (W : WkpSpaceOn n 2 2 Ω) (b : Space n → ℝ) (N : ℝ) (hN : 0 ≤ N)
    (hb : ∀ x ∈ Ω,‖gradient b x‖ ≤ N) (f : DerivLp n 2 Ω)
    (hf : (f : Space n → ℝ)=ᵐ[SobolevSpace.domainMeasure n Ω]
      fun x => ⟪cappedRegularizedFlux p 1 ε L
        (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x),gradient b x⟫_ℝ) :
    ∀ᵐ x ∂SobolevSpace.domainMeasure n Ω,(f x)^2/cappedConstitutiveWeight p ε L W x ≤
      N^2*cappedConstitutiveWeight p ε L W x*
        ‖wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x‖^2 := by
  filter_upwards [hf,ae_restrict_mem hΩ.measurableSet] with x hfx hxΩ
  let Q := wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x
  let ρ := cappedConstitutiveWeight p ε L W x
  have hρ : 0 < ρ := (cappedConstitutiveWeight_bounds p ε L hε hL W x).1
  have heq : f x=ρ*⟪Q,gradient b x⟫_ℝ := by
    rw [hfx]
    simp only [cappedRegularizedFlux,one_mul,real_inner_smul_left,ρ,cappedConstitutiveWeight,Q]
  have hi := (abs_real_inner_le_norm Q (gradient b x)).trans
    (mul_le_mul_of_nonneg_left (hb x hxΩ) (norm_nonneg Q))
  have hisq := pow_le_pow_left₀ (abs_nonneg ⟪Q,gradient b x⟫_ℝ) hi 2
  rw [sq_abs] at hisq
  have hF : (f x)^2 ≤ ρ^2*(‖Q‖*N)^2 := by
    rw [heq,mul_pow]
    exact mul_le_mul_of_nonneg_left hisq (sq_nonneg ρ)
  apply (div_le_iff₀ hρ).mpr
  convert! hF using 1 <;> dsimp only [ρ,Q] <;> ring

 theorem exterior_normalized_log_source_integral_le_on_domain {n : ℕ} {Ω : Set (Space n)}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (p ε L r τ : ℝ) (hp : 1 < p) (hε : 0 < ε) (hL : 0 < L)
    (hr : 0 ≤ r) (hτ : 0 < τ)
    (W : WkpSpaceOn n 2 2 Ω) (b : Space n → ℝ) (N : ℝ) (hN : 0 ≤ N)
    (hb : ∀ x ∈ Ω,‖gradient b x‖ ≤ N) (f : DerivLp n 2 Ω)
    (hf : (f : Space n → ℝ)=ᵐ[SobolevSpace.domainMeasure n Ω]
      fun x => ⟪cappedRegularizedFlux p 1 ε L
        (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x),gradient b x⟫_ℝ) :
    (∫ x,cappedGradientBase 1 τ
      (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)^(r/2)*(f x)^2/
        cappedConstitutiveWeight p ε L W x ∂SobolevSpace.domainMeasure n Ω) ≤
      N^2*(∫ x,cappedWeightedPowerSize p ε L r τ W x ∂SobolevSpace.domainMeasure n Ω) := by
  have hcost := exterior_normalized_source_power_integrable p ε L r τ hε hL hr hτ W f
  have hsize := cappedWeightedPowerSize_integrable hΩ hΩb p ε L r τ hp hε hL hr hτ W
  have hpoint : ∀ᵐ x ∂SobolevSpace.domainMeasure n Ω,
      cappedGradientBase 1 τ
        (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)^(r/2)*(f x)^2/
          cappedConstitutiveWeight p ε L W x ≤ N^2*cappedWeightedPowerSize p ε L r τ W x := by
    filter_upwards [capped_log_source_normalized_square_le_on_domain hΩ p ε L hε hL W b N hN hb f hf] with x hx
    have hw := (capped_test_power_bounds r τ hr hτ
      (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)).1
    have hm := mul_le_mul_of_nonneg_left hx hw
    convert! hm using 1 <;> (try dsimp only [cappedWeightedPowerSize,cappedGradientTestWeight]) <;> ring
  have he := integral_mono_ae hcost (hsize.const_mul (N^2)) hpoint
  rw [integral_const_mul] at he
  exact he

end WeightedCalderon.Extension
