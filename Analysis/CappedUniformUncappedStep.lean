module

public import CappedUncappedSobolev

/-!
# The source-discharged weighted Sobolev step without the auxiliary test cap

The only integrability input is the genuine previous-step weighted energy.
Actual H2 and forcing graphs, every capped test, and the Fatou passage are
constructed. No pointwise gradient estimate or infinite iteration is assumed.
Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev ContDiff Topology Distributions

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
theorem exists_actual_uniform_uncapped_sobolev_step {n : ℕ}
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
        ∀ r : ℝ, 0 ≤ r →
        ∀ (η : 𝓓((⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))), ℝ)),
          tsupport η.toFun ⊆ V →
          Integrable (uncappedWeightedSizeCutoffBudget p ε L r η.toFun W) (domainMeasure n V) →
          MemLp (fun x => η x • uncappedWeightedPowerMap p ε L r
            (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)) q (domainMeasure n V) ∧
          (eLpNorm (fun x => η x • uncappedWeightedPowerMap p ε L r
            (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)) q (domainMeasure n V)).toReal ^ 2 ≤
            (n : ℝ) * C ^ 2 * cappedSobolevStepFactor p r D1 D2 *
              (∫ x, uncappedWeightedSizeCutoffBudget p ε L r η.toFun W x ∂domainMeasure n V) := by
  obtain ⟨C, D1, D2, hC, hD1, hD2, hbound, hfamily⟩ :=
    exists_actual_uniform_vector_sobolev_step hn hΩ hΩb hV hVc hVΩ hq2 hq p hp b hb hbc
  refine ⟨C, D1, D2, hC, hD1, hD2, hbound, ?_⟩
  intro ε hε L hL U hweak
  obtain ⟨W, F, hW, hF, hstep⟩ := hfamily ε hε L hL U hweak
  refine ⟨W, F, hW, hF, ?_⟩
  intro r hr η hη hprevious
  have hm : 0 < min 1 (p - 1) := lt_min (by norm_num) (by linarith)
  have hK := cappedCaccioppoliRatioBound_pos p D1 D2 hp hD2
  have hA : 0 ≤ (n : ℝ) * C ^ 2 * cappedSobolevStepFactor p r D1 D2 := by
    unfold cappedSobolevStepFactor
    positivity
  apply uncapped_weighted_gain_of_capped_gains hV (hVc.isBounded.subset subset_closure) p ε L r hp hε hL hr
    η.toFun η.contDiff η.hasCompactSupport W _ hA hprevious
  intro τ hτ
  obtain ⟨hm, _, hs⟩ := hstep r τ hr hτ η hη
  exact ⟨hm, hs⟩


end WeightedCalderon.CriticalRegularity
