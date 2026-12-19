module

public import CappedWeightedPowerSobolev

/-!
# Integrability of the true weighted half-power size

Actual H1 half-power graphs give genuine L2 bases, so their squared size is
integrable. The exact a.e. norm identity transfers this to the constitutive
weight times the test weight times |Du|^2. The cutoff-gradient factor is an
actual bounded smooth multiplier. No weighted integrability certificate or
norm bound on an unknown is supplied.
Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev ContDiff

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

def cappedWeightedPowerSize {n : ℕ} {V : Set (EuclideanSpace ℝ (Fin n))}
    (p ε L r τ : ℝ) (W : WkpSpaceOn n 2 2 V) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  cappedConstitutiveWeight p ε L W x * cappedGradientTestWeight r τ W x *
    ‖wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x‖ ^ 2

theorem cappedWeightedPowerSize_integrable {n : ℕ}
    {V : Set (EuclideanSpace ℝ (Fin n))} (hV : IsOpen V) (hVb : Bornology.IsBounded V)
    (p ε L r τ : ℝ) (hp : 1 < p) (hε : 0 < ε) (hL : 0 < L) (hr : 0 ≤ r) (hτ : 0 < τ)
    (W : WkpSpaceOn n 2 2 V) :
    Integrable (cappedWeightedPowerSize p ε L r τ W) (domainMeasure n V) := by
  obtain ⟨Q, _, _, hsize, _⟩ := exists_actual_weighted_power_H1_graphs hV hVb p ε L r τ hp hε hL hr hτ W
  have hsum : Integrable (fun x => ∑ i : Fin n, (wkpBaseCoordinateCLM (Q i) x) ^ 2)
      (domainMeasure n V) := by
    apply integrable_finsetSum
    intro i _
    exact (Lp.memLp (wkpBaseCoordinateCLM (Q i))).integrable_sq
  exact hsum.congr hsize

theorem weightedPowerSize_cutoff_gradient_integrable {n : ℕ}
    {V : Set (EuclideanSpace ℝ (Fin n))} (hV : IsOpen V) (hVb : Bornology.IsBounded V)
    (p ε L r τ : ℝ) (hp : 1 < p) (hε : 0 < ε) (hL : 0 < L) (hr : 0 ≤ r) (hτ : 0 < τ)
    (W : WkpSpaceOn n 2 2 V) (η : EuclideanSpace ℝ (Fin n) → ℝ)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηc : HasCompactSupport η) :
    Integrable (fun x => cappedWeightedPowerSize p ε L r τ W x * ‖gradient η x‖ ^ 2)
      (domainMeasure n V) := by
  obtain ⟨_, B1, _, _, hbound⟩ := smooth_compact_scalar_and_gradient_bounds η hη hηc
  apply (cappedWeightedPowerSize_integrable hV hVb p ε L r τ hp hε hL hr hτ W).mul_bdd
    (((PDE.Analysis.contDiff_top_gradient hη).continuous.aestronglyMeasurable.norm).pow 2)
  exact Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hbound x).2 2


end WeightedCalderon.CriticalRegularity
