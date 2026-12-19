module

public import CappedWeakPrincipalEnergy

/-!
# Actual vector weak gradients of the nonlinear zero-boundary tests

The tests are constructed in H10 from the actual H2 unknown. Their vector
weak gradients split into the radial principal part and the actual cutoff
term. No pointwise differentiability of the unknown is used.
Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev ContDiff Distributions

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

theorem exists_admissible_capped_gradient_vector_tests {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (W : WkpSpaceOn n 2 2 Ω) (r τ : ℝ) (hr : 0 ≤ r) (hτ : 0 < τ)
    (ψ : 𝓓((⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))), ℝ))
    (hψ : tsupport ψ.toFun ⊆ Ω) :
    ∃ T : Fin n → Wkp0SpaceOn n 1 2 Ω,
      (∀ᵐ x ∂domainMeasure n Ω, ∀ k : Fin n,
        baseCoordCLM (T k) x = ψ x * cappedRegularizedFlux (r + 2) 1 1 τ
          (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x) k) ∧
      (∀ᵐ x ∂domainMeasure n Ω, ∀ k : Fin n,
        wkpGradientCLM (T k : WkpSpaceOn n 1 2 Ω) x =
          ψ x • weakRadialTestGradient W (cappedRegularizedTensor (r + 2) 1 1 τ
            (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)) x k +
          (cappedRegularizedFlux (r + 2) 1 1 τ
            (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x) k) • gradient ψ.toFun x) := by
  obtain ⟨T, hbase, hderiv⟩ := exists_admissible_capped_gradient_tests hΩ hΩb W r τ hr hτ ψ hψ
  refine ⟨T, hbase, ?_⟩
  have hgrad := ae_all_iff.mpr fun k : Fin n =>
    wkpGradientCLM_apply_ae (T k : WkpSpaceOn n 1 2 Ω)
  filter_upwards [hderiv, hgrad] with x hd hg
  intro k
  apply PiLp.ext
  intro i
  calc
    (wkpGradientCLM (T k : WkpSpaceOn n 1 2 Ω) x) i = derivCoordCLM i (T k) x := by
      simpa only [derivCoordCLM_apply, wkpCoordinateCLM_apply] using! hg k i
    _ = _ := hd k i
    _ = _ := by
      change ψ x * (cappedRegularizedTensor (r + 2) 1 1 τ
        (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)
        (wkpGradientCLM (partialDerivCLM i W) x)) k +
        PDE.partialDeriv i ψ.toFun x * cappedRegularizedFlux (r + 2) 1 1 τ
          (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x) k =
        ψ x * (cappedRegularizedTensor (r + 2) 1 1 τ
          (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)
          (wkpGradientCLM (partialDerivCLM i W) x)) k +
        cappedRegularizedFlux (r + 2) 1 1 τ
          (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x) k * (gradient ψ.toFun x) i
      rw [PDE.gradient_apply_eq_partialDeriv]
      ring


end WeightedCalderon.CriticalRegularity
