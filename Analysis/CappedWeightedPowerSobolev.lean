module

public import CappedWeightedPowerBounds
public import PDE.Elliptic.Regularity.Quasilinear.Interior.HigherOrder.Flux

/-!
# Actual H1 graphs for the weighted half-power weak gradient

The genuine globally Lipschitz half-power map acts on the actual H2 weak
gradient. Its constructed H1 components have exactly the prescribed base,
chain-rule rows, squared size and uniform relative derivative energy. No
Sobolev graph, chain-rule certificate, bounded gradient or classical
unknown is supplied.
Reuse: PDEAtlas Team, Apache-2.0, immutable commit
5667695a5658fd715b2b0066e961f33fe056b258, exists_H1_linearizedFlux.
Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev ContDiff

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

theorem exists_actual_weighted_power_H1_graphs {n : ℕ}
    {V : Set (EuclideanSpace ℝ (Fin n))} (hV : IsOpen V) (hVb : Bornology.IsBounded V)
    (p ε L r τ : ℝ) (hp : 1 < p) (hε : 0 < ε) (hL : 0 < L) (hr : 0 ≤ r) (hτ : 0 < τ)
    (W : WkpSpaceOn n 2 2 V) :
    ∃ Q : Fin n → WkpSpaceOn n 1 2 V,
      (∀ᵐ x ∂domainMeasure n V, ∀ i : Fin n,
        wkpBaseCoordinateCLM (Q i) x = cappedWeightedPowerMap p ε L r τ
          (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x) i) ∧
      (∀ᵐ x ∂domainMeasure n V, ∀ i k : Fin n,
        wkpCoordinateCLM (singleDerivIndex n k) (Q i) x =
          (cappedWeightedPowerTensor p ε L r τ
            (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)
            (wkpGradientCLM (partialDerivCLM k W) x)) i) ∧
      (∀ᵐ x ∂domainMeasure n V,
        (∑ i : Fin n, (wkpBaseCoordinateCLM (Q i) x) ^ 2) =
          cappedConstitutiveWeight p ε L W x * cappedGradientTestWeight r τ W x *
            ‖wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x‖ ^ 2) ∧
      (∀ᵐ x ∂domainMeasure n V,
        (∑ i : Fin n, ‖wkpGradientCLM (Q i) x‖ ^ 2) ≤
          (cappedPowerFactor p r) ^ 2 * cappedConstitutiveWeight p ε L W x *
            cappedGradientTestWeight r τ W x * weakSecondEnergy W x) := by
  have hA : ContDiff ℝ 1 (cappedWeightedPowerMap p ε L r τ :
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :=
    (cappedWeightedPowerMap_contDiff p ε L r τ hε hL hτ).of_le (by simp)
  obtain ⟨Q, hQ, hDQ⟩ := PDE.Elliptic.Regularity.Quasilinear.exists_H1_linearizedFlux
    hV hVb hA (cappedWeightedPowerMap_lipschitz p ε L r τ hp hε hL hr hτ) W
  have hD (x : EuclideanSpace ℝ (Fin n)) :=
    (hasFDerivAt_cappedWeightedPowerMap p ε L r τ hε hL hτ
      (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)).fderiv
  have hrows : ∀ᵐ x ∂domainMeasure n V, ∀ i k : Fin n,
      wkpCoordinateCLM (singleDerivIndex n k) (Q i) x =
        (cappedWeightedPowerTensor p ε L r τ
          (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)
          (wkpGradientCLM (partialDerivCLM k W) x)) i := by
    filter_upwards [hDQ] with x hx
    intro i k
    simpa only [hD x] using hx i k
  refine ⟨Q, hQ, hrows, ?_, ?_⟩
  · filter_upwards [hQ] with x hx
    calc
      (∑ i : Fin n, (wkpBaseCoordinateCLM (Q i) x) ^ 2) =
          ‖cappedWeightedPowerMap p ε L r τ
            (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        exact Finset.sum_congr rfl fun i _ => congrArg (fun z : ℝ => z ^ 2) (hx i)
      _ = _ := cappedWeightedPowerMap_norm_sq p ε L r τ hε hL hτ _
  · have hgrad := ae_all_iff.mpr fun i : Fin n => wkpGradientCLM_apply_ae (Q i)
    filter_upwards [hgrad, hrows] with x hg hd
    have heq : (∑ i : Fin n, ‖wkpGradientCLM (Q i) x‖ ^ 2) =
        ∑ k : Fin n, ‖cappedWeightedPowerTensor p ε L r τ
          (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)
          (wkpGradientCLM (partialDerivCLM k W) x)‖ ^ 2 := by
      simp only [EuclideanSpace.real_norm_sq_eq]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro i _
      exact congrArg (fun z : ℝ => z ^ 2) ((hg i k).trans (hd i k))
    rw [heq]
    calc
      _ ≤ ∑ k : Fin n, (cappedPowerFactor p r) ^ 2 * cappedConstitutiveWeight p ε L W x *
          cappedGradientTestWeight r τ W x * ‖wkpGradientCLM (partialDerivCLM k W) x‖ ^ 2 :=
        Finset.sum_le_sum fun k _ => cappedWeightedPowerTensor_norm_sq_le p ε L r τ hp hε hL hr hτ _ _
      _ = _ := by rw [← Finset.mul_sum]; rfl


end WeightedCalderon.CriticalRegularity
