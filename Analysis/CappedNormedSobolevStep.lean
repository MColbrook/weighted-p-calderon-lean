module

public import FiniteLpVector
public import CappedUniformSobolevStep

/-!
# The literal vector-norm weighted Sobolev step

Actual H10 component graphs determine the literal vector-valued cutoff
half-power map almost everywhere. Genuine vector Lq membership and the
norm bound are proved by finite Cauchy-Schwarz, with the explicit dimension
factor n. The source constructor discharges every component and energy
hypothesis from the actual weighted capped weak H1 equation.
Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev ContDiff Distributions

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

theorem actual_weighted_power_cutoff_vector_bound {n : ℕ}
    {V : Set (EuclideanSpace ℝ (Fin n))} {q : ENNReal} [Fact (1 ≤ q)]
    (p ε L r τ : ℝ) (W : WkpSpaceOn n 2 2 V) (η : EuclideanSpace ℝ (Fin n) → ℝ)
    (T : Fin n → Wkp0SpaceOn n 1 2 V)
    (hbase : ∀ᵐ x ∂domainMeasure n V, ∀ i : Fin n,
      baseCoordCLM (T i) x = η x * cappedWeightedPowerMap p ε L r τ
        (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x) i)
    (hmem : ∀ i, MemLp (baseCoordCLM (T i)) q (domainMeasure n V)) :
    MemLp (fun x => η x • cappedWeightedPowerMap p ε L r τ
      (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)) q (domainMeasure n V) ∧
      (eLpNorm (fun x => η x • cappedWeightedPowerMap p ε L r τ
        (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)) q (domainMeasure n V)).toReal ^ 2 ≤
      (n : ℝ) * (∑ i : Fin n, (eLpNorm (baseCoordCLM (T i)) q (domainMeasure n V)).toReal ^ 2) := by
  let f := fun x => η x • cappedWeightedPowerMap p ε L r τ
    (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)
  have hc (i : Fin n) : (fun x => f x i) =ᵐ[domainMeasure n V] baseCoordCLM (T i) := by
    filter_upwards [hbase] with x hx
    change η x * cappedWeightedPowerMap p ε L r τ
      (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x) i = baseCoordCLM (T i) x
    exact (hx i).symm
  have hmf (i : Fin n) : MemLp (fun x => f x i) q (domainMeasure n V) :=
    MemLp.ae_eq (hc i).symm (hmem i)
  obtain ⟨hm, hn⟩ := euclidean_memLp_and_norm_sq_of_components (domainMeasure n V) f hmf
  have heq : (∑ i : Fin n, (eLpNorm (fun x => f x i) q (domainMeasure n V)).toReal ^ 2) =
      ∑ i : Fin n, (eLpNorm (baseCoordCLM (T i)) q (domainMeasure n V)).toReal ^ 2 := by
    exact Finset.sum_congr rfl fun i _ =>
      congrArg (fun a : ENNReal => a.toReal ^ 2) (eLpNorm_congr_ae (hc i))
  rw [heq] at hn
  exact ⟨hm, hn⟩

theorem exists_actual_uniform_vector_sobolev_step {n : ℕ}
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
          MemLp (fun x => η x • cappedWeightedPowerMap p ε L r τ
            (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)) q (domainMeasure n V) ∧
          Integrable (weightedSizeCutoffBudget p ε L r τ η.toFun W) (domainMeasure n V) ∧
          (eLpNorm (fun x => η x • cappedWeightedPowerMap p ε L r τ
            (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)) q (domainMeasure n V)).toReal ^ 2 ≤
            (n : ℝ) * C ^ 2 * cappedSobolevStepFactor p r D1 D2 *
              (∫ x, weightedSizeCutoffBudget p ε L r τ η.toFun W x ∂domainMeasure n V) := by
  letI : Fact (1 ≤ q) := ⟨(by norm_num : (1 : ENNReal) ≤ 2).trans hq2.le⟩
  obtain ⟨C, D1, D2, hC, hD1, hD2, hbound, hfamily⟩ :=
    exists_actual_uniform_weighted_sobolev_step hn hΩ hΩb hV hVc hVΩ hq2 hq p hp b hb hbc
  refine ⟨C, D1, D2, hC, hD1, hD2, hbound, ?_⟩
  intro ε hε L hL U hweak
  obtain ⟨W, F, hW, hF, hstep⟩ := hfamily ε hε L hL U hweak
  refine ⟨W, F, hW, hF, ?_⟩
  intro r τ hr hτ η hη
  obtain ⟨T, hbase, hmem, hsize, hs⟩ := hstep r τ hr hτ η hη
  obtain ⟨hm, hnVec⟩ := actual_weighted_power_cutoff_vector_bound p ε L r τ W η.toFun T hbase hmem
  refine ⟨hm, hsize, ?_⟩
  exact hnVec.trans ((mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg n)).trans_eq (by ring))


end WeightedCalderon.CriticalRegularity
