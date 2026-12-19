module

public import CappedLocalIteration

/-!
# Actual weak-PDE local weighted-moment step

One set of data constants and the actual local H2/forcing graphs is chosen
before every original regularization and every iteration power/cutoff.
The true normalized vector gain and all local budget/moment integrability
are constructed from the source weighted capped weak H1 equation.
Only the genuine previous local relative-size integrability is a step input.
Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev ContDiff Topology Distributions

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
theorem exists_actual_capped_local_moment_step {n : ℕ}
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
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ L : ℝ, 1 ≤ L →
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
        ∀ r : ℝ, 0 ≤ r → ∀ S T : Set (EuclideanSpace ℝ (Fin n)),
          MeasurableSet S → MeasurableSet T → S ⊆ V →
          ∀ η : 𝓓((⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))), ℝ),
            tsupport η.toFun ⊆ S → (∀ x ∈ T, η.toFun x = 1) →
            (∀ x, 0 ≤ η x ∧ η x ≤ 1) → ∀ G : ℝ, 0 ≤ G →
            (∀ x, ‖gradient η.toFun x‖ ≤ G) →
            Integrable (fun x => normalizedCappedPowerSize p ε L r
              (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)) ((domainMeasure n V).restrict S) →
            Integrable (fun x => 1 + normalizedCappedPowerSize p ε L (nextCappedTestPower p (q.toReal / 2) r)
              (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)) ((domainMeasure n V).restrict T) ∧
            (∫ x in T, 1 + normalizedCappedPowerSize p ε L (nextCappedTestPower p (q.toReal / 2) r)
              (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x) ∂domainMeasure n V) ≤
              (cappedPowerGrowthConstant p (q.toReal / 2) * (2 : ℝ) ^ (q.toReal / 2)) *
                (((domainMeasure n V).restrict T).real univ +
                  ((n : ℝ) * C ^ 2 * cappedSobolevStepFactor p r D1 D2 * (1 + G ^ 2) *
                    (∫ x in S, normalizedCappedPowerSize p ε L r
                      (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x) ∂domainMeasure n V)) ^ (q.toReal / 2)) := by
  have hqtop : q ≠ ⊤ := ne_of_lt (hq.trans_lt ENNReal.coe_lt_top)
  have hq0 : q ≠ 0 := (lt_trans (by norm_num : (0 : ENNReal) < 2) hq2).ne'
  have hqReal : (2 : ℝ) < q.toReal := by
    simpa only [ENNReal.toReal_ofNat] using ENNReal.toReal_strict_mono hqtop hq2
  have hqχ : 1 ≤ q.toReal / 2 := by linarith
  letI : IsFiniteMeasure (domainMeasure n V) := ⟨by
    change volume.restrict V univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact (measure_mono subset_closure).trans_lt hVc.measure_lt_top⟩
  obtain ⟨C, D1, D2, hC, hD1, hD2, hbound, hfamily⟩ :=
    exists_actual_uniform_normalized_sobolev_step hn hΩ hΩb hV hVc hVΩ hq2 hq p hp b hb hbc
  refine ⟨C, D1, D2, hC, hD1, hD2, hbound, ?_⟩
  intro ε hε hε1 L hL U hweak
  have hLp : 0 < L := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hL
  obtain ⟨W, F, hW, hF, hstep⟩ := hfamily ε hε L hLp U hweak
  refine ⟨W, F, hW, hF, ?_⟩
  intro r hr S T hS hT hSV η hs hone hrange G hG hgrad hprevious
  obtain ⟨hiBudget, _⟩ := normalized_cutoff_budget_of_local_size hS p ε L r hε hLp W η hs hrange G hG hgrad hprevious
  obtain ⟨hm, hb⟩ := hstep r hr η (hs.trans hSV) hiBudget
  have hm0 : 0 < min 1 (p - 1) := lt_min (by norm_num) (by linarith)
  have hK := cappedCaccioppoliRatioBound_pos p D1 D2 hp hD2
  have hA : 0 ≤ (n : ℝ) * C ^ 2 * cappedSobolevStepFactor p r D1 D2 := by
    unfold cappedSobolevStepFactor
    positivity
  exact capped_local_energy_iteration_step hS hT hq0 hqtop hqχ p ε L r hp hε hε1 hL hr W η
    hs hone hrange G hG hgrad hprevious _ hA hm hb


end WeightedCalderon.CriticalRegularity
