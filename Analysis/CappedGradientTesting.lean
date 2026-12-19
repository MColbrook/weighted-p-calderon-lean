module

public import CappedH1FluxForcing
public import PDE.Spaces.Sobolev.Localization.Cutoff.ZeroBoundary

/-!
# Genuine zero-boundary capped-power tests of an H2 weak gradient

The bounded radial power map is the already differentiated capped flux.
Its Sobolev composition and multiplication by any genuine compact test
construct actual H10 tests, with every first weak derivative identified.
The map fixes zero and is globally Lipschitz for each test cap. No bounded
or classical gradient representative is assumed. These are admissible
nonlinear gradient tests for the subsequent energy iteration.

Reuse: PDEAtlas Team, Apache-2.0, commit
5667695a5658fd715b2b0066e961f33fe056b258, true H2 flux chain rule and
zero-boundary localization theorem. Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev ContDiff Distributions

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

theorem exists_admissible_capped_gradient_tests {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (W : WkpSpaceOn n 2 2 Ω) (r τ : ℝ) (hr : 0 ≤ r) (hτ : 0 < τ)
    (ψ : 𝓓((⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))), ℝ))
    (hψ : tsupport ψ.toFun ⊆ Ω) :
    ∃ T : Fin n → Wkp0SpaceOn n 1 2 Ω,
      (∀ᵐ x ∂domainMeasure n Ω, ∀ k : Fin n,
        baseCoordCLM (T k) x = ψ x * cappedRegularizedFlux (r + 2) 1 1 τ
          (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x) k) ∧
      (∀ᵐ x ∂domainMeasure n Ω, ∀ k i : Fin n,
        derivCoordCLM i (T k) x =
          ψ x * (cappedRegularizedTensor (r + 2) 1 1 τ
            (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)
            (wkpGradientCLM (partialDerivCLM i W) x)) k +
          PDE.partialDeriv i ψ.toFun x * cappedRegularizedFlux (r + 2) 1 1 τ
            (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x) k) := by
  have hp : 1 < r + 2 := by linarith
  have hA : ContDiff ℝ 1 (cappedRegularizedFlux (r + 2) 1 1 τ :
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :=
    (cappedRegularizedFlux_contDiff (r + 2) 1 1 τ (by norm_num) hτ).of_le (by simp)
  obtain ⟨Q, hQ, hDQ⟩ := PDE.Elliptic.Regularity.Quasilinear.exists_H1_linearizedFlux
    hΩ hΩb hA
    (cappedRegularizedFlux_lipschitz (r + 2) 1 1 τ hp (by norm_num) (by norm_num) hτ) W
  let T (k : Fin n) : Wkp0SpaceOn n 1 2 Ω := cutoffH1ToH10 hΩ ψ hψ (Q k)
  refine ⟨T, ?_, ?_⟩
  · have hT := ae_all_iff.mpr fun k : Fin n => cutoffCLM_base_apply_ae ψ (Q k)
    filter_upwards [hT, hQ] with x hx hQx
    intro k
    change ((cutoffCLM ψ (Q k)).val (baseIndex n 1)) x = _
    exact (hx k).trans (congrArg (ψ x * ·) (hQx k))
  · have hT := ae_all_iff.mpr fun k : Fin n => ae_all_iff.mpr fun i : Fin n =>
      cutoffCLM_singleDeriv_apply_ae ψ (Q k) i
    filter_upwards [hT, hQ, hDQ] with x hx hQx hDQx
    intro k i
    change ((cutoffCLM ψ (Q k)).val (singleDerivIndex n i)) x = _
    refine (hx k i).trans ?_
    have hD := hDQx k i
    rw [(hasFDerivAt_cappedRegularizedFlux (r + 2) 1 1 τ (by norm_num) hτ _).fderiv] at hD
    simpa only [PDE.iteratedPartialDeriv, wkpCoordinateCLM_apply, wkpBaseCoordinateCLM_apply] using!
      congrArg₂ (fun d q : ℝ => ψ x * d + PDE.partialDeriv i ψ.toFun x * q) hD (hQx k)


end WeightedCalderon.CriticalRegularity
