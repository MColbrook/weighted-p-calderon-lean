module

public import CappedWeightRemoval
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Actual compact-test restriction of the original weighted capped equation

Every genuine compact smooth interior test is embedded in the actual native
H10 space of the original domain. Its native gradient is the literal smooth
gradient a.e.; the gradient vanishes off the test support. Consequently the
literal flux-pair integral over the smaller test domain is integrable and
zero, with no supplied tested-equation bridge.
Author: Codex AI; reuse actual PDEAtlas test embedding.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev ContDiff Topology Distributions

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

theorem native_capped_compact_weak_pair {n : ℕ}
    {Ω B : Set (EuclideanSpace ℝ (Fin n))} (hBΩ : B ⊆ Ω)
    (p : ℝ) (γ : EuclideanSpace ℝ (Fin n) → ℝ) (ε L : ℝ)
    (U : WkpSpaceOn n 1 2 Ω)
    (hweak : ∀ v : Wkp0SpaceOn n 1 2 Ω,
      Integrable (nativeCappedFluxPair p γ ε L U v) (domainMeasure n Ω) ∧
      (∫ x, nativeCappedFluxPair p γ ε L U v x ∂domainMeasure n Ω) = 0)
    (ψ : TestFunctionOn n B) :
    Integrable (fun x => ⟪cappedRegularizedFlux p (γ x) ε L (wkpGradientCLM U x), gradient ψ.1.toFun x⟫_ℝ)
      (domainMeasure n B) ∧
    (∫ x, ⟪cappedRegularizedFlux p (γ x) ε L (wkpGradientCLM U x), gradient ψ.1.toFun x⟫_ℝ
      ∂domainMeasure n B) = 0 := by
  let φ : TestFunctionOn n Ω := ⟨ψ.1, ψ.2.trans hBΩ⟩
  obtain ⟨hi, hz⟩ := hweak (testFunctionToH10 φ)
  have hgrad : (wkpGradientCLM (testFunctionToH10 φ : WkpSpaceOn n 1 2 Ω) :
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[domainMeasure n Ω]
      gradient φ.1.toFun := by exact wkpGradientCLM_testFunctionToWkp_ae φ
  have heq : nativeCappedFluxPair p γ ε L U (testFunctionToH10 φ) =ᵐ[domainMeasure n Ω]
      fun x => ⟪cappedRegularizedFlux p (γ x) ε L (wkpGradientCLM U x), gradient ψ.1.toFun x⟫_ℝ := by
    filter_upwards [hgrad] with x hx
    unfold nativeCappedFluxPair
    rw [hx]
  have hiΩ := hi.congr heq
  have hzΩ := (integral_congr_ae heq).symm.trans hz
  have hzero (x : EuclideanSpace ℝ (Fin n)) (hx : x ∉ B) :
      ⟪cappedRegularizedFlux p (γ x) ε L (wkpGradientCLM U x), gradient ψ.1.toFun x⟫_ℝ = 0 := by
    have hs : x ∉ tsupport ψ.1.toFun := fun h => hx (ψ.2 h)
    simp only [gradient, fderiv_of_notMem_tsupport ℝ hs, map_zero, inner_zero_right]
  have heqInt : (∫ x, ⟪cappedRegularizedFlux p (γ x) ε L (wkpGradientCLM U x), gradient ψ.1.toFun x⟫_ℝ
        ∂domainMeasure n B) =
      ∫ x, ⟪cappedRegularizedFlux p (γ x) ε L (wkpGradientCLM U x), gradient ψ.1.toFun x⟫_ℝ
        ∂domainMeasure n Ω := by
    unfold domainMeasure
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero,
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => hzero x (fun h => hx (hBΩ h)))]
  exact ⟨hiΩ.mono_measure (domainMeasure_le hBΩ), heqInt.trans hzΩ⟩


end WeightedCalderon.CriticalRegularity
