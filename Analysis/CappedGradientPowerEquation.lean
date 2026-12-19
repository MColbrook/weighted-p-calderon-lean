module

public import CappedLiteralGradientEquation
public import CappedGradientVectorTest

/-!
# Actual nonlinear capped-power energy identity for the weak gradient

The unknown starts in native H1 with the genuine weighted capped weak
Dirichlet equation. The local H2 graph, differentiated forcing, and the
radial zero-boundary tests are constructed. Testing every differentiated
weak equation and summing proves the displayed literal energy identity,
including integrability of both sides. No classical unknown, admissibility
certificate, energy inequality, or linearized solver is supplied.
The original critical-gradient limiting estimate remains a later step.
Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev ContDiff Distributions

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

def cappedGradientPowerEnergy {n : ℕ} {V : Set (EuclideanSpace ℝ (Fin n))}
    (p ε L r τ : ℝ) (ψ : EuclideanSpace ℝ (Fin n) → ℝ)
    (W : WkpSpaceOn n 2 2 V) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ k : Fin n, ⟪cappedRegularizedTensor p 1 ε L
      (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)
      (wkpGradientCLM (partialDerivCLM k W) x),
    ψ x • weakRadialTestGradient W (cappedRegularizedTensor (r + 2) 1 1 τ
      (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)) x k +
    (cappedRegularizedFlux (r + 2) 1 1 τ
      (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x) k) • gradient ψ x⟫_ℝ

def cappedGradientPowerLoad {n : ℕ} {V : Set (EuclideanSpace ℝ (Fin n))}
    (r τ : ℝ) (ψ : EuclideanSpace ℝ (Fin n) → ℝ)
    (W : WkpSpaceOn n 2 2 V) (F : WkpSpaceOn n 1 2 V)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ k : Fin n, wkpCoordinateCLM (singleDerivIndex n k) F x *
    (ψ x * cappedRegularizedFlux (r + 2) 1 1 τ
      (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x) k)

theorem exists_actual_capped_gradient_power_energy {n : ℕ}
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
      ∀ (r τ : ℝ), 0 ≤ r → 0 < τ →
      ∀ (ψ : 𝓓((⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))), ℝ)),
        tsupport ψ.toFun ⊆ V →
        Integrable (cappedGradientPowerEnergy p ε L r τ ψ.toFun W) (domainMeasure n V) ∧
        Integrable (cappedGradientPowerLoad r τ ψ.toFun W F) (domainMeasure n V) ∧
        (∫ x, cappedGradientPowerEnergy p ε L r τ ψ.toFun W x ∂domainMeasure n V) =
          ∫ x, cappedGradientPowerLoad r τ ψ.toFun W F x ∂domainMeasure n V := by
  classical
  obtain ⟨W, F, hW, hF, heq⟩ := exists_literal_capped_gradient_equation
    hΩ hΩb hV hVc hVΩ p ε L hp hε hL b hb hbc U hweak
  refine ⟨W, F, hW, hF, ?_⟩
  intro r τ hr hτ ψ hψ
  obtain ⟨T, hbase, hgrad⟩ := exists_admissible_capped_gradient_vector_tests
    hV (hΩb.subset (subset_closure.trans hVΩ)) W r τ hr hτ ψ hψ
  let l (k : Fin n) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
    ⟪cappedRegularizedTensor p 1 ε L
      (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)
      (wkpGradientCLM (partialDerivCLM k W) x),
    ψ x • weakRadialTestGradient W (cappedRegularizedTensor (r + 2) 1 1 τ
      (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)) x k +
    (cappedRegularizedFlux (r + 2) 1 1 τ
      (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x) k) • gradient ψ.toFun x⟫_ℝ
  let q (k : Fin n) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
    wkpCoordinateCLM (singleDerivIndex n k) F x *
      (ψ x * cappedRegularizedFlux (r + 2) 1 1 τ
        (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x) k)
  have hper (k : Fin n) : Integrable (l k) (domainMeasure n V) ∧
      Integrable (q k) (domainMeasure n V) ∧
      (∫ x, l k x ∂domainMeasure n V) = ∫ x, q k x ∂domainMeasure n V := by
    obtain ⟨hl, hq, htest⟩ := heq k (T k)
    have hleft : (fun x => ⟪cappedRegularizedTensor p 1 ε L
        (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)
        (wkpGradientCLM (partialDerivCLM k W) x),
        wkpGradientCLM (T k : WkpSpaceOn n 1 2 V) x⟫_ℝ) =ᵐ[domainMeasure n V] l k := by
      filter_upwards [hgrad] with x hx
      exact congrArg (fun z => ⟪cappedRegularizedTensor p 1 ε L
        (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)
        (wkpGradientCLM (partialDerivCLM k W) x), z⟫_ℝ) (hx k)
    have hright : (fun x => wkpCoordinateCLM (singleDerivIndex n k) F x * baseCoordCLM (T k) x)
        =ᵐ[domainMeasure n V] q k := by
      filter_upwards [hbase] with x hx
      exact congrArg (wkpCoordinateCLM (singleDerivIndex n k) F x * ·) (hx k)
    exact ⟨hl.congr hleft, hq.congr hright,
      (integral_congr_ae hleft).symm.trans (htest.trans (integral_congr_ae hright))⟩
  have hlint := integrable_finset_sum Finset.univ (fun k _ => (hper k).1)
  have hqint := integrable_finset_sum Finset.univ (fun k _ => (hper k).2.1)
  refine ⟨hlint, hqint, ?_⟩
  change (∫ x, ∑ k : Fin n, l k x ∂domainMeasure n V) =
    ∫ x, ∑ k : Fin n, q k x ∂domainMeasure n V
  rw [integral_finset_sum Finset.univ (fun k _ => (hper k).1),
    integral_finset_sum Finset.univ (fun k _ => (hper k).2.1)]
  exact Finset.sum_congr rfl fun k _ => (hper k).2.2


end WeightedCalderon.CriticalRegularity
