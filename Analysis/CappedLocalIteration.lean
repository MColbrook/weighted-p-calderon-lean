module

public import CappedLocalBudget

/-!
# Actual localized weighted energy iteration step

A true normalized vector Sobolev gain on the compact cutoff and previous
local weighted-size integrability imply the actual next local energy and
its integral recurrence. Every integrability and measure restriction is
constructed; the source specialization supplies the gain from the PDE.
Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev ContDiff Topology Distributions

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

theorem capped_local_energy_iteration_step {n : ℕ}
    {V S T : Set (EuclideanSpace ℝ (Fin n))} [IsFiniteMeasure (domainMeasure n V)]
    (hS : MeasurableSet S) (hT : MeasurableSet T)
    {q : ENNReal} (hq0 : q ≠ 0) (hqtop : q ≠ ⊤) (hqχ : 1 ≤ q.toReal / 2)
    (p ε L r : ℝ) (hp : 1 < p) (hε : 0 < ε) (hε1 : ε ≤ 1) (hL : 1 ≤ L) (hr : 0 ≤ r)
    (W : WkpSpaceOn n 2 2 V)
    (η : 𝓓((⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))), ℝ))
    (hs : tsupport η.toFun ⊆ S) (hone : ∀ x ∈ T, η.toFun x = 1)
    (hrange : ∀ x, 0 ≤ η x ∧ η x ≤ 1)
    (G : ℝ) (hG : 0 ≤ G) (hgrad : ∀ x, ‖gradient η.toFun x‖ ≤ G)
    (hprevious : Integrable (fun x => normalizedCappedPowerSize p ε L r
      (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)) ((domainMeasure n V).restrict S))
    (A : ℝ) (hA : 0 ≤ A)
    (hm : MemLp (fun x => η x • normalizedWeightedPowerMap p ε L r
      (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)) q (domainMeasure n V))
    (hb : (eLpNorm (fun x => η x • normalizedWeightedPowerMap p ε L r
      (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)) q (domainMeasure n V)).toReal ^ 2 ≤
      A * (∫ x, normalizedWeightedSizeCutoffBudget p ε L r η.toFun W x ∂domainMeasure n V)) :
    Integrable (fun x => 1 + normalizedCappedPowerSize p ε L (nextCappedTestPower p (q.toReal / 2) r)
      (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)) ((domainMeasure n V).restrict T) ∧
    (∫ x in T, 1 + normalizedCappedPowerSize p ε L (nextCappedTestPower p (q.toReal / 2) r)
      (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x) ∂domainMeasure n V) ≤
      (cappedPowerGrowthConstant p (q.toReal / 2) * (2 : ℝ) ^ (q.toReal / 2)) *
        (((domainMeasure n V).restrict T).real univ +
          (A * (1 + G ^ 2) * (∫ x in S, normalizedCappedPowerSize p ε L r
            (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x) ∂domainMeasure n V)) ^ (q.toReal / 2)) := by
  have hLp : 0 < L := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hL
  obtain ⟨_, hbudget⟩ := normalized_cutoff_budget_of_local_size hS p ε L r hε hLp W η hs hrange G hG hgrad hprevious
  have hb' : (eLpNorm (fun x => η x • normalizedWeightedPowerMap p ε L r
      (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)) q (domainMeasure n V)).toReal ^ 2 ≤
      A * (1 + G ^ 2) * (∫ x in S, normalizedCappedPowerSize p ε L r
        (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x) ∂domainMeasure n V) :=
    (hb.trans (mul_le_mul_of_nonneg_left hbudget hA)).trans_eq (by ring)
  obtain ⟨hi, hmoment⟩ := normalized_weighted_inner_moment hT hq0 hqtop p ε L r hε hLp η.toFun hone W _ hm hb'
  obtain ⟨hnext, hbound⟩ := normalized_weighted_next_integral_bound
    (μ := (domainMeasure n V).restrict T) p ε L (q.toReal / 2) r hp hε hε1 hL hqχ hr
    ((Lp.aestronglyMeasurable (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W))).restrict) hi
  have hc := cappedIterationLowerConstant_pos p
  have hC : 0 ≤ cappedPowerGrowthConstant p (q.toReal / 2) * (2 : ℝ) ^ (q.toReal / 2) := by
    unfold cappedPowerGrowthConstant
    positivity
  exact ⟨hnext, hbound.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hmoment) hC)⟩


end WeightedCalderon.CriticalRegularity
