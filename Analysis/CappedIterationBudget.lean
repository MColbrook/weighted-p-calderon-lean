module

public import CappedWeightedSobolevGain
public import CappedRelativeCaccioppoli

/-!
# Uniform data-only budget for a weighted Sobolev iteration step

The exact relative Caccioppoli cost is bounded by the actual weighted
half-power size times eta^2+|Deta|^2. The outside factor depends solely on
p and prescribed-log derivative bounds. Combining the already proved
energy inequality with the actual cutoff energy gives the displayed
r-dependent Sobolev-step factor; no regularization parameter occurs in it.
Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev ContDiff

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

def cappedCaccioppoliRatioBound (p D1 D2 : ℝ) : ℝ :=
  ((max 1 (p - 1) * D1) ^ 2 / min 1 (p - 1) + max 1 (p - 1) * D2) +
    4 * (max 1 (p - 1)) ^ 2 / min 1 (p - 1) + 1

def weightedSizeCutoffBudget {n : ℕ} {V : Set (EuclideanSpace ℝ (Fin n))}
    (p ε L r τ : ℝ) (η : EuclideanSpace ℝ (Fin n) → ℝ)
    (W : WkpSpaceOn n 2 2 V) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  cappedWeightedPowerSize p ε L r τ W x * ((η x) ^ 2 + ‖gradient η x‖ ^ 2)

def cappedSobolevStepFactor (p r D1 D2 : ℝ) : ℝ :=
  4 * (cappedPowerFactor p r) ^ 2 / min 1 (p - 1) * cappedCaccioppoliRatioBound p D1 D2 + 2

theorem cappedWeightedPowerSize_nonneg {n : ℕ} {V : Set (EuclideanSpace ℝ (Fin n))}
    (p ε L r τ : ℝ) (hε : 0 < ε) (hL : 0 < L) (hr : 0 ≤ r) (hτ : 0 < τ)
    (W : WkpSpaceOn n 2 2 V) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ cappedWeightedPowerSize p ε L r τ W x := by
  have h0 := (cappedConstitutiveWeight_bounds p ε L hε hL W x).1.le
  have h1 := (capped_test_power_bounds r τ hr hτ
    (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)).1
  exact mul_nonneg (mul_nonneg h0 h1) (sq_nonneg _)

theorem cappedCaccioppoliRatioBound_pos (p D1 D2 : ℝ) (hp : 1 < p) (hD2 : 0 ≤ D2) :
    0 < cappedCaccioppoliRatioBound p D1 D2 := by
  have hm : 0 < min 1 (p - 1) := lt_min (by norm_num) (by linarith)
  have hM : 0 ≤ max 1 (p - 1) := zero_le_one.trans (le_max_left _ _)
  unfold cappedCaccioppoliRatioBound
  positivity

theorem weightedSizeCutoffBudget_integrable {n : ℕ}
    {V : Set (EuclideanSpace ℝ (Fin n))} (hV : IsOpen V) (hVb : Bornology.IsBounded V)
    (p ε L r τ : ℝ) (hp : 1 < p) (hε : 0 < ε) (hL : 0 < L) (hr : 0 ≤ r) (hτ : 0 < τ)
    (W : WkpSpaceOn n 2 2 V) (η : EuclideanSpace ℝ (Fin n) → ℝ)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηc : HasCompactSupport η) :
    Integrable (weightedSizeCutoffBudget p ε L r τ η W) (domainMeasure n V) := by
  obtain ⟨B0, _, _, _, hbound⟩ := smooth_compact_scalar_and_gradient_bounds η hη hηc
  have hsize := cappedWeightedPowerSize_integrable hV hVb p ε L r τ hp hε hL hr hτ W
  have hhigh : Integrable (fun x => cappedWeightedPowerSize p ε L r τ W x * (η x) ^ 2)
      (domainMeasure n V) := by
    apply hsize.mul_bdd (c := B0 ^ 2) (hη.continuous.aestronglyMeasurable.pow 2)
    exact Eventually.of_forall fun x => by
      change ‖(η x) ^ 2‖ ≤ B0 ^ 2
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h := (hbound x).1
      nlinarith [abs_le.mp h]
  have hlow := weightedPowerSize_cutoff_gradient_integrable hV hVb p ε L r τ hp hε hL hr hτ W η hη hηc
  convert! hhigh.add hlow using 1
  funext x
  unfold weightedSizeCutoffBudget
  simp only [Pi.add_apply]
  ring

theorem relativeCaccioppoliCost_le_sizeBudget {n : ℕ}
    {V : Set (EuclideanSpace ℝ (Fin n))}
    (p ε L r τ D1 D2 : ℝ) (hp : 1 < p) (hε : 0 < ε) (hL : 0 < L)
    (hr : 0 ≤ r) (hτ : 0 < τ) (hD2 : 0 ≤ D2)
    (η : EuclideanSpace ℝ (Fin n) → ℝ) (W : WkpSpaceOn n 2 2 V) (x : EuclideanSpace ℝ (Fin n)) :
    cappedRelativeCaccioppoliCost p ε L r τ D1 D2 η W x ≤
      cappedCaccioppoliRatioBound p D1 D2 * weightedSizeCutoffBudget p ε L r τ η W x := by
  let m := min 1 (p - 1)
  let M := max 1 (p - 1)
  let Kf := (M * D1) ^ 2 / m + M * D2
  let Kc := 4 * M ^ 2 / m
  have hm : 0 < m := lt_min (by norm_num) (by linarith)
  have hM : 0 ≤ M := zero_le_one.trans (le_max_left _ _)
  have hKf : 0 ≤ Kf := by dsimp [Kf]; positivity
  have hKc : 0 ≤ Kc := by dsimp [Kc]; positivity
  have hsize := cappedWeightedPowerSize_nonneg p ε L r τ hε hL hr hτ W x
  have hcost : cappedRelativeCaccioppoliCost p ε L r τ D1 D2 η W x =
      cappedWeightedPowerSize p ε L r τ W x * ((η x) ^ 2 * Kf + Kc * ‖gradient η x‖ ^ 2) := by
    dsimp [cappedRelativeCaccioppoliCost, cappedWeightedPowerSize, Kf, Kc, m, M]
    ring
  have hcoeff : (η x) ^ 2 * Kf + Kc * ‖gradient η x‖ ^ 2 ≤
      (Kf + Kc + 1) * ((η x) ^ 2 + ‖gradient η x‖ ^ 2) := by
    nlinarith only [mul_nonneg hKf (sq_nonneg ‖gradient η x‖),
      mul_nonneg hKc (sq_nonneg (η x)), sq_nonneg (η x), sq_nonneg ‖gradient η x‖]
  rw [hcost]
  exact (mul_le_mul_of_nonneg_left hcoeff hsize).trans_eq (by unfold weightedSizeCutoffBudget cappedCaccioppoliRatioBound; dsimp [Kf, Kc, m, M]; ring)

theorem weightedCutoffEnergyBudget_integral_le {n : ℕ}
    {V : Set (EuclideanSpace ℝ (Fin n))} (hV : IsOpen V) (hVb : Bornology.IsBounded V)
    (p ε L r τ D1 D2 : ℝ) (hp : 1 < p) (hε : 0 < ε) (hL : 0 < L)
    (hr : 0 ≤ r) (hτ : 0 < τ) (hD1 : 0 ≤ D1) (hD2 : 0 ≤ D2)
    (η : EuclideanSpace ℝ (Fin n) → ℝ) (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηc : HasCompactSupport η)
    (W : WkpSpaceOn n 2 2 V)
    (hcacc : min 1 (p - 1) / 2 *
      (∫ x, (η x) ^ 2 * cappedConstitutiveWeight p ε L W x *
        cappedGradientTestWeight r τ W x * weakSecondEnergy W x ∂domainMeasure n V) ≤
      ∫ x, cappedRelativeCaccioppoliCost p ε L r τ D1 D2 η W x ∂domainMeasure n V) :
    (∫ x, weightedCutoffEnergyBudget p ε L r τ η W x ∂domainMeasure n V) ≤
      cappedSobolevStepFactor p r D1 D2 *
        (∫ x, weightedSizeCutoffBudget p ε L r τ η W x ∂domainMeasure n V) := by
  let m := min 1 (p - 1)
  have hm : 0 < m := lt_min (by norm_num) (by linarith)
  obtain ⟨hweighted, hcost⟩ := actual_capped_relative_caccioppoli_terms_integrable
    p ε L hp hε hL D1 D2 hD1 hD2 r τ hr hτ η hη hηc W
  have hlow := weightedPowerSize_cutoff_gradient_integrable hV hVb p ε L r τ hp hε hL hr hτ W η hη hηc
  have hsize := weightedSizeCutoffBudget_integrable hV hVb p ε L r τ hp hε hL hr hτ W η hη hηc
  have hcostle : (∫ x, cappedRelativeCaccioppoliCost p ε L r τ D1 D2 η W x ∂domainMeasure n V) ≤
      cappedCaccioppoliRatioBound p D1 D2 *
        (∫ x, weightedSizeCutoffBudget p ε L r τ η W x ∂domainMeasure n V) := by
    have hh := integral_mono_ae hcost (hsize.const_mul (cappedCaccioppoliRatioBound p D1 D2))
      (Eventually.of_forall (relativeCaccioppoliCost_le_sizeBudget p ε L r τ D1 D2 hp hε hL hr hτ hD2 η W))
    simpa only [integral_const_mul] using hh
  have hlowle : (∫ x, cappedWeightedPowerSize p ε L r τ W x * ‖gradient η x‖ ^ 2 ∂domainMeasure n V) ≤
      ∫ x, weightedSizeCutoffBudget p ε L r τ η W x ∂domainMeasure n V := by
    apply integral_mono_ae hlow hsize
    exact Eventually.of_forall fun x => by
      unfold weightedSizeCutoffBudget
      nlinarith only [mul_nonneg (cappedWeightedPowerSize_nonneg p ε L r τ hε hL hr hτ W x) (sq_nonneg (η x))]
  have hwle : (∫ x, (η x) ^ 2 * cappedConstitutiveWeight p ε L W x *
      cappedGradientTestWeight r τ W x * weakSecondEnergy W x ∂domainMeasure n V) ≤
      (2 / m) * (cappedCaccioppoliRatioBound p D1 D2 *
        (∫ x, weightedSizeCutoffBudget p ε L r τ η W x ∂domainMeasure n V)) := by
    have hh := mul_le_mul_of_nonneg_left hcacc (by positivity : 0 ≤ 2 / m)
    have heq : (2 / m) * (min 1 (p - 1) / 2) = 1 := by dsimp [m]; field_simp [hm.ne']
    rw [← mul_assoc, heq, one_mul] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left hcostle (by positivity))
  have hsplit : (∫ x, weightedCutoffEnergyBudget p ε L r τ η W x ∂domainMeasure n V) =
      (2 * (cappedPowerFactor p r) ^ 2) *
        (∫ x, (η x) ^ 2 * cappedConstitutiveWeight p ε L W x *
          cappedGradientTestWeight r τ W x * weakSecondEnergy W x ∂domainMeasure n V) +
      2 * (∫ x, cappedWeightedPowerSize p ε L r τ W x * ‖gradient η x‖ ^ 2 ∂domainMeasure n V) := by
    have heq : weightedCutoffEnergyBudget p ε L r τ η W = fun x =>
        (2 * (cappedPowerFactor p r) ^ 2) * ((η x) ^ 2 * cappedConstitutiveWeight p ε L W x *
          cappedGradientTestWeight r τ W x * weakSecondEnergy W x) +
        2 * (cappedWeightedPowerSize p ε L r τ W x * ‖gradient η x‖ ^ 2) := by
      funext x
      unfold weightedCutoffEnergyBudget
      ring
    rw [heq]
    have hh := integral_add (hweighted.const_mul (2 * (cappedPowerFactor p r) ^ 2)) (hlow.const_mul 2)
    simp only [integral_const_mul] at hh
    exact hh
  rw [hsplit]
  have hh := add_le_add (mul_le_mul_of_nonneg_left hwle (by positivity : 0 ≤ 2 * (cappedPowerFactor p r) ^ 2))
    (mul_le_mul_of_nonneg_left hlowle (by norm_num : (0 : ℝ) ≤ 2))
  exact hh.trans_eq (by unfold cappedSobolevStepFactor; dsimp [m]; ring)


end WeightedCalderon.CriticalRegularity
