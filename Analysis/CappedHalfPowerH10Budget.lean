module

public import CappedIterationBudget

/-!
# Actual H10 norm budget for the weighted half-power cutoff graphs

The true base and gradient L2 integrals are identified. The actual native
H1-zero-trace graph norm is their exact sum, so the proved relative
Caccioppoli estimate yields a full graph budget. This is the compactness
input for the genuine nonlinear half-power fields, with the r dependence
retained in the explicit step factor.
Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev ContDiff Topology Distributions

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

theorem weighted_halfpower_cutoff_full_H10_budget {n : ℕ}
    {V : Set (EuclideanSpace ℝ (Fin n))} (hV : IsOpen V) (hVb : Bornology.IsBounded V)
    (p ε L r τ D1 D2 : ℝ) (hp : 1 < p) (hε : 0 < ε) (hL : 0 < L)
    (hr : 0 ≤ r) (hτ : 0 < τ) (hD1 : 0 ≤ D1) (hD2 : 0 ≤ D2)
    (η : 𝓓((⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))), ℝ))
    (hη : tsupport η.toFun ⊆ V) (W : WkpSpaceOn n 2 2 V)
    (hcacc : min 1 (p - 1) / 2 *
      (∫ x, (η x) ^ 2 * cappedConstitutiveWeight p ε L W x *
        cappedGradientTestWeight r τ W x * weakSecondEnergy W x ∂domainMeasure n V) ≤
      ∫ x, cappedRelativeCaccioppoliCost p ε L r τ D1 D2 η.toFun W x ∂domainMeasure n V) :
    ∃ T : Fin n → Wkp0SpaceOn n 1 2 V,
      (∀ᵐ x ∂domainMeasure n V, ∀ i : Fin n, baseCoordCLM (T i) x =
        η x * cappedWeightedPowerMap p ε L r τ
          (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x) i) ∧
      (∑ i : Fin n, ‖T i‖ ^ 2) ≤ (1 + cappedSobolevStepFactor p r D1 D2) *
        (∫ x, weightedSizeCutoffBudget p ε L r τ η.toFun W x ∂domainMeasure n V) := by
  obtain ⟨T, hbase, hsize, hgrad⟩ := exists_actual_weighted_power_H10_cutoffs hV hVb
    p ε L r τ hp hε hL hr hτ W η hη
  have hbasei (i : Fin n) : Integrable (fun x => (baseCoordCLM (T i) x) ^ 2) (domainMeasure n V) :=
    (Lp.memLp (baseCoordCLM (T i))).integrable_sq
  have hgradi (i : Fin n) : Integrable (fun x => ‖wkpGradientCLM (T i : WkpSpaceOn n 1 2 V) x‖ ^ 2) (domainMeasure n V) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (Lp.memLp (wkpGradientCLM (T i : WkpSpaceOn n 1 2 V))).integrable_norm_rpow
        (by norm_num : (2 : ENNReal) ≠ 0) (by norm_num : (2 : ENNReal) ≠ ⊤)
  have hsizei := weightedSizeCutoffBudget_integrable hV hVb p ε L r τ hp hε hL hr hτ W
    η.toFun η.contDiff η.hasCompactSupport
  have hcuti := weightedCutoffEnergyBudget_integrable hV hVb p ε L r τ hp hε hL hr hτ
    η.toFun η.contDiff η.hasCompactSupport W
  have hbint : (∑ i : Fin n, ‖baseCoordCLM (T i)‖ ^ 2) =
      ∫ x, ∑ i : Fin n, (baseCoordCLM (T i) x) ^ 2 ∂domainMeasure n V := by
    rw [integral_finsetSum _ (fun i _ => hbasei i)]
    apply Finset.sum_congr rfl
    intro i _
    simpa only [Real.norm_eq_abs, sq_abs] using real_L2_norm_sq_integral (domainMeasure n V) (baseCoordCLM (T i))
  have hgint : (∑ i : Fin n, ‖wkpGradientCLM (T i : WkpSpaceOn n 1 2 V)‖ ^ 2) =
      ∫ x, ∑ i : Fin n, ‖wkpGradientCLM (T i : WkpSpaceOn n 1 2 V) x‖ ^ 2 ∂domainMeasure n V := by
    rw [integral_finsetSum _ (fun i _ => hgradi i)]
    exact Finset.sum_congr rfl fun i _ => real_L2_norm_sq_integral (domainMeasure n V) _
  have hbpoint : (fun x => ∑ i : Fin n, (baseCoordCLM (T i) x) ^ 2) ≤ᵐ[domainMeasure n V]
      weightedSizeCutoffBudget p ε L r τ η.toFun W := by
    filter_upwards [hsize] with x hx
    have hs0 := cappedWeightedPowerSize_nonneg p ε L r τ hε hL hr hτ W x
    have hh := mul_nonneg hs0 (sq_nonneg ‖gradient η.toFun x‖)
    unfold weightedSizeCutoffBudget cappedWeightedPowerSize at *
    have hηval : η x = η.toFun x := rfl
    rw [← hηval, hx]
    nlinarith only [hh]
  have hb := integral_mono_ae (integrable_finsetSum _ (fun i _ => hbasei i)) hsizei hbpoint
  have hgpoint : (fun x => ∑ i : Fin n, ‖wkpGradientCLM (T i : WkpSpaceOn n 1 2 V) x‖ ^ 2) ≤ᵐ[domainMeasure n V]
      weightedCutoffEnergyBudget p ε L r τ η.toFun W := by
    filter_upwards [hgrad] with x hx
    unfold weightedCutoffEnergyBudget cappedWeightedPowerSize
    have hηval : η x = η.toFun x := rfl
    rw [← hηval]
    exact hx.trans_eq (by ring)
  have hg := integral_mono_ae (integrable_finsetSum _ (fun i _ => hgradi i)) hcuti hgpoint
  have hcut := weightedCutoffEnergyBudget_integral_le hV hVb p ε L r τ D1 D2 hp hε hL hr hτ hD1 hD2
    η.toFun η.contDiff η.hasCompactSupport W hcacc
  have hnorm (i : Fin n) : ‖T i‖ ^ 2 = ‖baseCoordCLM (T i)‖ ^ 2 +
      ‖wkpGradientCLM (T i : WkpSpaceOn n 1 2 V)‖ ^ 2 := by
    rw [norm_sq_eq_base_sq_add_sum_deriv_sq, norm_gradientCLM_sq_eq_sum_deriv_sq]
  refine ⟨T, hbase, ?_⟩
  simp only [hnorm, Finset.sum_add_distrib, hbint, hgint]
  exact (add_le_add hb (hg.trans hcut)).trans_eq (by ring)


end WeightedCalderon.CriticalRegularity
