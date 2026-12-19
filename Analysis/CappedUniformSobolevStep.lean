module

public import CappedIterationBudget

/-!
# A genuine uniform weighted Sobolev step from the original capped H1 equation

The Sobolev constant and prescribed-log derivative bounds are chosen
before every original epsilon/L, weak H1 unknown, power and auxiliary test
cap. The local H2 graph, weighted half-power H10 graphs, true Lq membership,
nonlinear energy inequality and displayed uniform step bound are all
constructed. No graph, gradient budget, Caccioppoli estimate or Sobolev
gain certificate is supplied as a source hypothesis. The power factor
remains explicit; its later infinite iteration and original limiting
regularity are separate obligations.
Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev ContDiff Distributions

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

theorem exists_actual_uniform_weighted_sobolev_step {n : ℕ}
    {Ω V : Set (EuclideanSpace ℝ (Fin n))} (hn : 0 < n)
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hV : IsOpen V)
    (hVc : IsCompact (closure V)) (hVΩ : closure V ⊆ Ω)
    {q : ENNReal} (hq2 : 2 < q)
    (hq : q ≤ (if 2 < n then SobolevSpace.Inequalities.pStar n 2 else 4 : NNReal))
    (p : ℝ) (hp : 1 < p)
    (b : EuclideanSpace ℝ (Fin n) → ℝ)
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hbc : HasCompactSupport b) :
    ∃ C D1 D2 : ℝ, 0 < C ∧ 0 ≤ D1 ∧ 0 ≤ D2 ∧
      (∀ x, ‖gradient b x‖ ≤ D1 ∧ ‖fderiv ℝ (gradient b) x‖ ≤ D2) ∧
      ∀ ε : ℝ, 0 < ε → ∀ L : ℝ, 0 < L →
      ∀ U : WkpSpaceOn n 1 2 Ω,
      (∀ v : Wkp0SpaceOn n 1 2 Ω,
        Integrable (nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U v)
          (domainMeasure n Ω) ∧
        (∫ x, nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U v x
          ∂domainMeasure n Ω) = 0) →
      ∃ (W : WkpSpaceOn n 2 2 V) (F : WkpSpaceOn n 1 2 V),
        lowerOrderCLM (by omega : 1 ≤ 2) W =
          restrictCLM hV.measurableSet (subset_closure.trans hVΩ) U ∧
        ((wkpBaseCoordinateCLM F : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n V]
          fun x => ⟪cappedRegularizedFlux p 1 ε L
            (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x), gradient b x⟫_ℝ) ∧
        ∀ (r τ : ℝ), 0 ≤ r → 0 < τ →
        ∀ (η : 𝓓((⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))), ℝ)),
          tsupport η.toFun ⊆ V →
          ∃ T : Fin n → Wkp0SpaceOn n 1 2 V,
            (∀ᵐ x ∂domainMeasure n V, ∀ i : Fin n,
              baseCoordCLM (T i) x = η x * cappedWeightedPowerMap p ε L r τ
                (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x) i) ∧
            (∀ i, MemLp (baseCoordCLM (T i)) q (domainMeasure n V)) ∧
            Integrable (weightedSizeCutoffBudget p ε L r τ η.toFun W) (domainMeasure n V) ∧
            (∑ i : Fin n, ((eLpNorm (baseCoordCLM (T i)) q (domainMeasure n V)).toReal) ^ 2) ≤
              C ^ 2 * cappedSobolevStepFactor p r D1 D2 *
                (∫ x, weightedSizeCutoffBudget p ε L r τ η.toFun W x ∂domainMeasure n V) := by
  have hVb : Bornology.IsBounded V := hΩb.subset (subset_closure.trans hVΩ)
  obtain ⟨C, hC, hSob⟩ := exists_actual_weighted_power_sobolev_gain hn hV hVb hq2.le hq
  obtain ⟨D1, D2, hD1, hD2, hbound, hfamily⟩ :=
    exists_actual_capped_relative_gradient_caccioppoli hΩ hΩb hV hVc hVΩ p hp b hb hbc
  refine ⟨C, D1, D2, hC, hD1, hD2, hbound, ?_⟩
  intro ε hε L hL U hweak
  obtain ⟨W, F, hW, hF, hCacc⟩ := hfamily ε hε L hL U hweak
  refine ⟨W, F, hW, hF, ?_⟩
  intro r τ hr hτ η hη
  obtain ⟨_, _, hcacc⟩ := hCacc r τ hr hτ η hη
  obtain ⟨T, hbase, hmem, _, hs⟩ := hSob p ε L r τ hp hε hL hr hτ W η hη
  have hbudget := weightedCutoffEnergyBudget_integral_le hV hVb p ε L r τ D1 D2 hp hε hL
    hr hτ hD1 hD2 η.toFun η.contDiff η.hasCompactSupport W hcacc
  have hsize := weightedSizeCutoffBudget_integrable hV hVb p ε L r τ hp hε hL hr hτ W
    η.toFun η.contDiff η.hasCompactSupport
  refine ⟨T, hbase, hmem, hsize, ?_⟩
  exact hs.trans ((mul_le_mul_of_nonneg_left hbudget (sq_nonneg C)).trans_eq (by ring))


end WeightedCalderon.CriticalRegularity
