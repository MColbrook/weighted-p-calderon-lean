module

public import CappedUncappedPowerMap
public import FiniteLpFatou
public import CappedNormedSobolevStep

/-!
# The actual weighted Sobolev gain with auxiliary test cap removed

Fatou's theorem is applied to the literal vector-valued maps. The original
constitutive cap remains fixed. The previous-step weighted integrability
is explicit, as needed for a genuine iteration; no pointwise gradient cap
or infinite Moser conclusion is assumed or asserted.
Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev ContDiff Topology Distributions

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

def uncappedWeightedPowerSize {n : ℕ} {V : Set (EuclideanSpace ℝ (Fin n))}
    (p ε L r : ℝ) (W : WkpSpaceOn n 2 2 V) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  cappedConstitutiveWeight p ε L W x *
    (1 + ‖wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x‖ ^ 2) ^ (r / 2) *
    ‖wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x‖ ^ 2

def uncappedWeightedSizeCutoffBudget {n : ℕ} {V : Set (EuclideanSpace ℝ (Fin n))}
    (p ε L r : ℝ) (η : EuclideanSpace ℝ (Fin n) → ℝ)
    (W : WkpSpaceOn n 2 2 V) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  uncappedWeightedPowerSize p ε L r W x * ((η x) ^ 2 + ‖gradient η x‖ ^ 2)

theorem uncappedWeightedSizeCutoffBudget_nonneg {n : ℕ}
    {V : Set (EuclideanSpace ℝ (Fin n))} (p ε L r : ℝ) (hε : 0 < ε) (hL : 0 < L)
    (η : EuclideanSpace ℝ (Fin n) → ℝ) (W : WkpSpaceOn n 2 2 V)
    (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ uncappedWeightedSizeCutoffBudget p ε L r η W x := by
  have h0 := (cappedConstitutiveWeight_bounds p ε L hε hL W x).1.le
  have h1 : 0 ≤ (1 + ‖wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x‖ ^ 2) ^ (r / 2) :=
    Real.rpow_nonneg (by positivity) _
  unfold uncappedWeightedSizeCutoffBudget uncappedWeightedPowerSize
  positivity

theorem weightedSizeCutoffBudget_le_uncapped {n : ℕ}
    {V : Set (EuclideanSpace ℝ (Fin n))} (p ε L r τ : ℝ)
    (hε : 0 < ε) (hL : 0 < L) (hr : 0 ≤ r) (hτ : 0 < τ)
    (η : EuclideanSpace ℝ (Fin n) → ℝ) (W : WkpSpaceOn n 2 2 V)
    (x : EuclideanSpace ℝ (Fin n)) :
    weightedSizeCutoffBudget p ε L r τ η W x ≤ uncappedWeightedSizeCutoffBudget p ε L r η W x := by
  have h0 := (cappedConstitutiveWeight_bounds p ε L hε hL W x).1.le
  have hh := capped_auxiliary_power_le_uncapped r τ hr hτ
    (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)
  unfold weightedSizeCutoffBudget cappedWeightedPowerSize uncappedWeightedSizeCutoffBudget
    uncappedWeightedPowerSize cappedGradientTestWeight
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh h0) (sq_nonneg _))
    (add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem uncapped_weighted_gain_of_capped_gains {n : ℕ}
    {V : Set (EuclideanSpace ℝ (Fin n))} (hV : IsOpen V) (hVb : Bornology.IsBounded V)
    {q : ENNReal} (p ε L r : ℝ) (hp : 1 < p) (hε : 0 < ε) (hL : 0 < L) (hr : 0 ≤ r)
    (η : EuclideanSpace ℝ (Fin n) → ℝ) (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηc : HasCompactSupport η)
    (W : WkpSpaceOn n 2 2 V) (A : ℝ) (hA : 0 ≤ A)
    (hprevious : Integrable (uncappedWeightedSizeCutoffBudget p ε L r η W) (domainMeasure n V))
    (hcap : ∀ τ : ℝ, 0 < τ →
      MemLp (fun x => η x • cappedWeightedPowerMap p ε L r τ
        (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)) q (domainMeasure n V) ∧
      (eLpNorm (fun x => η x • cappedWeightedPowerMap p ε L r τ
        (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)) q (domainMeasure n V)).toReal ^ 2 ≤
        A * (∫ x, weightedSizeCutoffBudget p ε L r τ η W x ∂domainMeasure n V)) :
    MemLp (fun x => η x • uncappedWeightedPowerMap p ε L r
      (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)) q (domainMeasure n V) ∧
    (eLpNorm (fun x => η x • uncappedWeightedPowerMap p ε L r
      (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)) q (domainMeasure n V)).toReal ^ 2 ≤
      A * (∫ x, uncappedWeightedSizeCutoffBudget p ε L r η W x ∂domainMeasure n V) := by
  let τ : ℕ → ℝ := fun j => (j : ℝ) + 1
  have hτ (j : ℕ) : 0 < τ j := by dsimp [τ]; positivity
  have hτtop : Tendsto τ atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hB : 0 ≤ A * (∫ x, uncappedWeightedSizeCutoffBudget p ε L r η W x ∂domainMeasure n V) :=
    mul_nonneg hA (integral_nonneg (uncappedWeightedSizeCutoffBudget_nonneg p ε L r hε hL η W))
  apply memLp_and_sq_norm_bound_of_ae_tendsto (domainMeasure n V) _ hB
    (fun j => (hcap (τ j) (hτ j)).1)
  · intro j
    have hb := (hcap (τ j) (hτ j)).2
    have hm := integral_mono_ae
      (weightedSizeCutoffBudget_integrable hV hVb p ε L r (τ j) hp hε hL hr (hτ j) W η hη hηc)
      hprevious (Eventually.of_forall (weightedSizeCutoffBudget_le_uncapped p ε L r (τ j)
        hε hL hr (hτ j) η W))
    exact hb.trans (mul_le_mul_of_nonneg_left hm hA)
  · exact Eventually.of_forall fun x => tendsto_const_nhds.smul
      (tendsto_cappedWeightedPowerMap hτtop p ε L r
        (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x))


end WeightedCalderon.CriticalRegularity
