module
public import ExteriorGlobalSobolev
public import CappedUncappedSobolev

/-! True auxiliary-test-cap removal for actual gated global half-power maps.
Only the TEST cap tends to infinity. The original constitutive caps remain
fixed. Actual finite Lp Fatou, genuine pointwise map convergence and true
weighted-size domination construct the uncapped Lq class and norm bound.
The preceding actual moment is the explicit finite induction input; no
infinite recurrence, gradient bound or original closure regularity is
assumed. Actual source step supplies every capped gain/integrability.
Reuse Analytic AI's proved real finite-Lp Fatou and actual capped-to-uncapped
calculus, Mathlib kernel-checked limits; Codex AI assembly.
-/
@[expose] public noncomputable section
namespace WeightedCalderon.Extension
open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.CriticalRegularity
open scoped ENNReal NNReal Sobolev ContDiff InnerProductSpace RealInnerProductSpace Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 200000

 theorem cappedWeightedPowerSize_le_uncapped {n : ℕ} {Ω : Set (Space n)}
    (p ε L r τ : ℝ) (hε : 0 < ε) (hL : 0 < L) (hr : 0 ≤ r) (hτ : 0 < τ)
    (W : WkpSpaceOn n 2 2 Ω) (x : Space n) :
    cappedWeightedPowerSize p ε L r τ W x ≤ uncappedWeightedPowerSize p ε L r W x := by
  have hρ := (cappedConstitutiveWeight_bounds p ε L hε hL W x).1.le
  have hw := capped_auxiliary_power_le_uncapped r τ hr hτ
    (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw hρ) (sq_nonneg _)

 theorem uncapped_exterior_weighted_gain_of_capped_gains {n : ℕ} {Ω : Set (Space n)}
    {q : ENNReal} (p ε L A r : ℝ) (hε : 0 < ε) (hL : 0 < L) (hr : 0 ≤ r)
    (W : WkpSpaceOn n 2 2 Ω) (C : ℝ) (hC : 0 ≤ C)
    (hprevious : Integrable (uncappedWeightedPowerSize p ε L r W) (SobolevSpace.domainMeasure n Ω))
    (hcap : ∀ τ : ℝ,0 < τ →
      MemLp (fun x => nativeExteriorFlux A (cappedWeightedPowerMap p ε L r τ)
        (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)) q (SobolevSpace.domainMeasure n Ω) ∧
      Integrable (cappedWeightedPowerSize p ε L r τ W) (SobolevSpace.domainMeasure n Ω) ∧
      (eLpNorm (fun x => nativeExteriorFlux A (cappedWeightedPowerMap p ε L r τ)
        (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)) q
          (SobolevSpace.domainMeasure n Ω)).toReal^2 ≤
        C*(∫ x,cappedWeightedPowerSize p ε L r τ W x ∂SobolevSpace.domainMeasure n Ω)) :
    MemLp (fun x => nativeExteriorFlux A (uncappedWeightedPowerMap p ε L r)
      (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)) q (SobolevSpace.domainMeasure n Ω) ∧
    (eLpNorm (fun x => nativeExteriorFlux A (uncappedWeightedPowerMap p ε L r)
      (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)) q
        (SobolevSpace.domainMeasure n Ω)).toReal^2 ≤
      C*(∫ x,uncappedWeightedPowerSize p ε L r W x ∂SobolevSpace.domainMeasure n Ω) := by
  let τ : ℕ → ℝ := fun j => (j : ℝ)+1
  have hτ (j : ℕ) : 0 < τ j := by dsimp only [τ];positivity
  have hτtop : Tendsto τ atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hB : 0 ≤ C*(∫ x,uncappedWeightedPowerSize p ε L r W x ∂SobolevSpace.domainMeasure n Ω) := by
    apply mul_nonneg hC
    apply integral_nonneg
    intro x
    have hρ := (cappedConstitutiveWeight_bounds p ε L hε hL W x).1.le
    have hw : 0 ≤ (1+‖wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x‖^2)^(r/2) :=
      Real.rpow_nonneg (by positivity) _
    exact mul_nonneg (mul_nonneg hρ hw) (sq_nonneg _)
  apply memLp_and_sq_norm_bound_of_ae_tendsto (SobolevSpace.domainMeasure n Ω) _ hB
    (fun j => (hcap (τ j) (hτ j)).1)
  · intro j
    have hm := integral_mono_ae (hcap (τ j) (hτ j)).2.1 hprevious
      (Eventually.of_forall (cappedWeightedPowerSize_le_uncapped p ε L r (τ j) hε hL hr (hτ j) W))
    exact (hcap (τ j) (hτ j)).2.2.trans (mul_le_mul_of_nonneg_left hm hC)
  · exact Eventually.of_forall fun x => tendsto_const_nhds.smul
      (tendsto_cappedWeightedPowerMap hτtop p ε L r
        (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x))

end WeightedCalderon.Extension
