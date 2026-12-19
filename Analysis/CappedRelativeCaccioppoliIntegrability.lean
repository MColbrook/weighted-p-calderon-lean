module

public import CappedRelativeCaccioppoliPointwise
public import CappedGradientCaccioppoliIntegrability

/-!
# Integrability while retaining the genuine constitutive weight

For each fixed original regularization the positive constitutive weight
is a bounded measurable function of the actual weak gradient. Mathlib's
proved bounded-multiplier theorem preserves integrability. This supplies
integrability witnesses only: their bounds may depend on epsilon and L,
while the relative energy inequality retains the weight inside its
integrals. No epsilon/L-uniform global ellipticity bound is assumed.
Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev ContDiff

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

theorem actual_capped_relative_caccioppoli_terms_integrable {n : ℕ}
    {V : Set (EuclideanSpace ℝ (Fin n))}
    (p ε L : ℝ) (hp : 1 < p) (hε : 0 < ε) (hL : 0 < L)
    (D1 D2 : ℝ) (hD1 : 0 ≤ D1) (hD2 : 0 ≤ D2)
    (r τ : ℝ) (hr : 0 ≤ r) (hτ : 0 < τ)
    (η : EuclideanSpace ℝ (Fin n) → ℝ)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηc : HasCompactSupport η)
    (W : WkpSpaceOn n 2 2 V) :
    Integrable (fun x => (η x) ^ 2 * cappedConstitutiveWeight p ε L W x *
      cappedGradientTestWeight r τ W x * weakSecondEnergy W x) (domainMeasure n V) ∧
      Integrable (cappedRelativeCaccioppoliCost p ε L r τ D1 D2 η W) (domainMeasure n V) := by
  let Q := wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W)
  let ρ := cappedConstitutiveWeight p ε L W
  let m := min 1 (p - 1)
  let M := max 1 (p - 1)
  let Kf := (M * D1) ^ 2 / m + M * D2
  let Dv := m * Kf / M ^ 2
  have hm : 0 < m := lt_min (by norm_num) (by linarith)
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  have hKf : 0 ≤ Kf := by dsimp [Kf]; positivity
  have hDv : 0 ≤ Dv := by dsimp [Dv]; positivity
  have hρm : AEStronglyMeasurable ρ (domainMeasure n V) :=
    (capped_constitutive_weight_contDiff p ε L hε hL).continuous.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable Q)
  have hρb : ∀ᵐ x ∂domainMeasure n V, ‖ρ x‖ ≤
      max (ε ^ ((p - 2) / 2)) ((ε + L) ^ ((p - 2) / 2)) := by
    exact Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_pos (cappedConstitutiveWeight_bounds p ε L hε hL W x).1]
      exact (cappedConstitutiveWeight_bounds p ε L hε hL W x).2
  obtain ⟨hRaw, hVirtual⟩ := actual_capped_caccioppoli_terms_integrable
    2 1 1 (by norm_num) (by norm_num) (by norm_num) 0 Dv (by norm_num) hDv
    r τ hr hτ η hη hηc W
  constructor
  · have hh := hRaw.bdd_mul hρm hρb
    convert! hh using 1
    funext x
    ring
  · have hh := (hVirtual.const_mul (M ^ 2 / m)).bdd_mul hρm hρb
    have hVC (x : EuclideanSpace ℝ (Fin n)) :
        cappedCaccioppoliCost 2 1 1 r τ 0 Dv η W x =
          cappedGradientTestWeight r τ W x * ‖Q x‖ ^ 2 *
            ((η x) ^ 2 * Dv + (2 * ‖gradient η x‖) ^ 2) := by
      norm_num [cappedCaccioppoliCost, cappedLowerConstant, cappedUpperConstant, Q]
    convert! hh using 1
    funext x
    rw [hVC]
    change ρ x * cappedGradientTestWeight r τ W x * ‖Q x‖ ^ 2 *
        ((η x) ^ 2 * Kf + (2 * M * ‖gradient η x‖) ^ 2 / m) =
      ρ x * ((M ^ 2 / m) * (cappedGradientTestWeight r τ W x * ‖Q x‖ ^ 2 *
        ((η x) ^ 2 * Dv + (2 * ‖gradient η x‖) ^ 2)))
    dsimp [Dv]
    field_simp [hm.ne', hM.ne']


end WeightedCalderon.CriticalRegularity
