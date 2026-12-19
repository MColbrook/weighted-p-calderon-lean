module

public import CappedLinearizedPairing
public import CappedForcingDerivative

/-!
# Literal integral gradient equations from the weighted capped H1 problem

The weak H1 unknown acquires its actual local H2 graph and a genuine H1
forcing whose base is <A(Du),Db>. Every first weak derivative satisfies
its literal tensor integral equation against every native H10 test. Both
integrability claims are proved. No native coefficient record or
linearized weak-equation certificate remains in the input or output.
Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace PDE.Analysis
open scoped ENNReal InnerProductSpace Sobolev ContDiff

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

theorem exists_literal_capped_gradient_equation {n : ℕ}
    {Ω V : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hV : IsOpen V)
    (hVc : IsCompact (closure V)) (hVΩ : closure V ⊆ Ω)
    (p ε L : ℝ) (hp : 1 < p) (hε : 0 < ε) (hL : 0 < L)
    (b : EuclideanSpace ℝ (Fin n) → ℝ)
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hbc : HasCompactSupport b)
    (U : WkpSpaceOn n 1 2 Ω)
    (hweak : ∀ v : Wkp0SpaceOn n 1 2 Ω,
      Integrable (nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U v)
        (domainMeasure n Ω) ∧
      (∫ x, nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U v x
        ∂domainMeasure n Ω) = 0) :
    ∃ (W : WkpSpaceOn n 2 2 V) (F : WkpSpaceOn n 1 2 V),
      lowerOrderCLM (by omega : 1 ≤ 2) W =
        restrictCLM hV.measurableSet (subset_closure.trans hVΩ) U ∧
      ((wkpBaseCoordinateCLM F : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n V]
        fun x => ⟪cappedRegularizedFlux p 1 ε L
          (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x), gradient b x⟫_ℝ) ∧
      ∀ (k : Fin n) (v : Wkp0SpaceOn n 1 2 V),
        Integrable (fun x => ⟪cappedRegularizedTensor p 1 ε L
          (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)
          (wkpGradientCLM (partialDerivCLM k W) x),
          wkpGradientCLM (v : WkpSpaceOn n 1 2 V) x⟫_ℝ) (domainMeasure n V) ∧
        Integrable (fun x => wkpCoordinateCLM (singleDerivIndex n k) F x * baseCoordCLM v x)
          (domainMeasure n V) ∧
        (∫ x, ⟪cappedRegularizedTensor p 1 ε L
          (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)
          (wkpGradientCLM (partialDerivCLM k W) x),
          wkpGradientCLM (v : WkpSpaceOn n 1 2 V) x⟫_ℝ ∂domainMeasure n V) =
          ∫ x, wkpCoordinateCLM (singleDerivIndex n k) F x * baseCoordCLM v x
            ∂domainMeasure n V := by
  obtain ⟨W, F, B, hW, hF, hBrep, _, _, hlinear⟩ :=
    exists_actual_weighted_capped_linearized_system hΩ hΩb hV hVc hVΩ
      p ε L hp hε hL b hb hbc U hweak
  have hgrad : (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) :
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[domainMeasure n V]
        wkpGradientCLM U := by
    rw [hW]
    exact wkpGradientCLM_restrictCLM_ae hV.measurableSet (subset_closure.trans hVΩ) U
  have hFW : (wkpBaseCoordinateCLM F : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n V]
      fun x => ⟪cappedRegularizedFlux p 1 ε L
        (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x), gradient b x⟫_ℝ := by
    filter_upwards [hF, hgrad] with x hx hgx
    exact hx.trans (congrArg (fun z => ⟪cappedRegularizedFlux p 1 ε L z, gradient b x⟫_ℝ) hgx.symm)
  refine ⟨W, F, hW, hFW, ?_⟩
  intro k v
  obtain ⟨hi, hpair⟩ := capped_tensor_integrable_pairing p ε L hε hL
    (fun x => wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)
    B hBrep (partialDerivCLM k W) v
  obtain ⟨hfi, hfpair⟩ := real_L2_mul_integral
    (wkpCoordinateCLM (singleDerivIndex n k) F) (baseCoordCLM v)
  have heq : interiorVariableCoeffForm (multiplicationCoefficientOperator B) (partialDerivCLM k W) v =
      ⟪wkpCoordinateCLM (singleDerivIndex n k) F, baseCoordCLM v⟫_ℝ := by
    simpa only [loadFunctional_apply] using (hlinear k).2 v
  exact ⟨hi, hfi, hpair.trans (heq.trans hfpair.symm)⟩


end WeightedCalderon.CriticalRegularity
