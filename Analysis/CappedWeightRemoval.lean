module

public import CappedWeightedWeak
public import CappedWeightCalculus
public import CappedFluxPairing

/-!
# Remove the actual logarithmic weight from a weak capped H1 equation

The test phi exp(-b) is constructed as an actual compact smooth test. Its
true gradient identity converts div(exp(b) A(Du))=0 into the autonomous
weak equation -div A(Du)=<A(Du),Db>. The forcing is a constructed real L2
class. Proved compact-test density extends the equation to every native
H1-zero-trace test. The unknown has only its actual H1 graph throughout.
Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.Friedrichs
open scoped ENNReal InnerProductSpace Sobolev ContDiff

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

private theorem h10_test_gradient_ae {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (φ : TestFunctionOn n Ω) :
    (wkpGradientCLM (testFunctionToH10 φ : WkpSpaceOn n 1 2 Ω) :
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[domainMeasure n Ω]
      gradient φ.1.toFun := by
  exact wkpGradientCLM_testFunctionToWkp_ae φ

private theorem h10_test_base_ae {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (φ : TestFunctionOn n Ω) :
    (wkpBaseCoordinateCLM (testFunctionToH10 φ : WkpSpaceOn n 1 2 Ω) :
      EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n Ω] φ.1.toFun := by
  exact baseCoordCLM_testFunction_apply_ae φ

theorem exists_unweighted_capped_equation {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (p ε L : ℝ) (hp : 1 < p) (hε : 0 < ε) (hL : 0 < L)
    (b : EuclideanSpace ℝ (Fin n) → ℝ) (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hbc : HasCompactSupport b)
    (U : WkpSpaceOn n 1 2 Ω)
    (hweak : ∀ V : Wkp0SpaceOn n 1 2 Ω,
      Integrable (nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U V) (domainMeasure n Ω) ∧
        (∫ x, nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U V x ∂domainMeasure n Ω) = 0) :
    ∃ f : DerivLp n 2 Ω,
      (f : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n Ω]
        (fun x => ⟪cappedRegularizedFlux p 1 ε L (wkpGradientCLM U x), gradient b x⟫_ℝ) ∧
      ∀ V : Wkp0SpaceOn n 1 2 Ω,
        Integrable (fun x => ⟪cappedRegularizedFlux p 1 ε L (wkpGradientCLM U x),
          wkpGradientCLM (V : WkpSpaceOn n 1 2 Ω) x⟫_ℝ) (domainMeasure n Ω) ∧
        (∫ x, ⟪cappedRegularizedFlux p 1 ε L (wkpGradientCLM U x),
          wkpGradientCLM (V : WkpSpaceOn n 1 2 Ω) x⟫_ℝ ∂domainMeasure n Ω) =
          ∫ x, f x * wkpBaseCoordinateCLM (V : WkpSpaceOn n 1 2 Ω) x ∂domainMeasure n Ω := by
  obtain ⟨f, hf⟩ := exists_capped_log_forcing_L2 p ε L hp hε hL b hb hbc U
  let Q : Lp (EuclideanSpace ℝ (Fin n)) 2 (domainMeasure n Ω) :=
    cappedFluxLp p ε L hp hε hL (wkpGradientCLM U)
  have hQ : (Q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[domainMeasure n Ω]
      fun x => cappedRegularizedFlux p 1 ε L (wkpGradientCLM U x) :=
    cappedFluxLp_ae p ε L hp hε hL (wkpGradientCLM U)
  have hcompact (φ : TestFunctionOn n Ω) :
      ⟪Q, wkpGradientCLM (testFunctionToH10 φ : WkpSpaceOn n 1 2 Ω)⟫_ℝ =
        ⟪f, wkpBaseCoordinateCLM (testFunctionToH10 φ : WkpSpaceOn n 1 2 Ω)⟫_ℝ := by
    let ψ := expNegativeTest b hb φ
    obtain ⟨_, hz⟩ := hweak (testFunctionToH10 ψ)
    have hψfun : ψ.1.toFun = (fun x => Real.exp (-b x) * φ.1 x) :=
      funext (expNegativeTest_apply b hb φ)
    have hdensity : nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U (testFunctionToH10 ψ) =ᵐ[
        domainMeasure n Ω] fun x =>
          ⟪Q x, wkpGradientCLM (testFunctionToH10 φ : WkpSpaceOn n 1 2 Ω) x⟫_ℝ -
            f x * wkpBaseCoordinateCLM (testFunctionToH10 φ : WkpSpaceOn n 1 2 Ω) x := by
      filter_upwards [hQ, hf, h10_test_gradient_ae ψ, h10_test_gradient_ae φ, h10_test_base_ae φ]
        with x hQx hfx hψx hφx hbase
      change ⟪cappedRegularizedFlux p (Real.exp (b x)) ε L (wkpGradientCLM U x),
        wkpGradientCLM (testFunctionToH10 ψ : WkpSpaceOn n 1 2 Ω) x⟫_ℝ = _
      rw [hψx, hφx, hbase, hQx, hfx, hψfun]
      exact weighted_capped_test_density p ε L b φ.1.toFun
        (hb.differentiable (by simp)) (φ.1.contDiff.differentiable (by simp)) (wkpGradientCLM U x) x
    have hi1 := L2.integrable_inner (𝕜 := ℝ) Q
      (wkpGradientCLM (testFunctionToH10 φ : WkpSpaceOn n 1 2 Ω))
    have hi2 := (real_L2_mul_integral f (wkpBaseCoordinateCLM (testFunctionToH10 φ : WkpSpaceOn n 1 2 Ω))).1
    have hz' := (integral_congr_ae hdensity).symm.trans hz
    rw [integral_sub hi1 hi2, ← L2.inner_def,
      (real_L2_mul_integral f (wkpBaseCoordinateCLM (testFunctionToH10 φ : WkpSpaceOn n 1 2 Ω))).2] at hz'
    exact sub_eq_zero.mp hz'
  let J : Wkp0SpaceOn n 1 2 Ω →L[ℝ] Lp (EuclideanSpace ℝ (Fin n)) 2 (domainMeasure n Ω) :=
    wkpGradientCLM.comp h10SubtypeL
  let B : Wkp0SpaceOn n 1 2 Ω →L[ℝ] DerivLp n 2 Ω :=
    wkpBaseCoordinateCLM.comp h10SubtypeL
  have heq : (fun V : Wkp0SpaceOn n 1 2 Ω => ((innerSL ℝ Q).comp J) V) =
      fun V => ((innerSL ℝ f).comp B) V :=
    (denseRange_testFunctionToH10Linear (n := n) (Ω := Ω)).equalizer
      ((innerSL ℝ Q).comp J).continuous ((innerSL ℝ f).comp B).continuous (funext fun φ => by
        simpa only [J, B, ContinuousLinearMap.comp_apply, innerSL_apply_apply, h10SubtypeL_apply, Function.comp_apply, testFunctionToH10Linear_coe_apply,
          testFunctionToH1Linear_apply, testFunctionToH10_coe] using hcompact φ)
  refine ⟨f, hf, ?_⟩
  intro V
  have hV := congrFun heq V
  change ⟪Q, wkpGradientCLM (V : WkpSpaceOn n 1 2 Ω)⟫_ℝ =
    ⟪f, wkpBaseCoordinateCLM (V : WkpSpaceOn n 1 2 Ω)⟫_ℝ at hV
  obtain ⟨hi, hpair⟩ := cappedFluxLp_integrable_pair p ε L hp hε hL
    (wkpGradientCLM U) (wkpGradientCLM (V : WkpSpaceOn n 1 2 Ω))
  refine ⟨hi, ?_⟩
  exact hpair.trans (hV.trans (real_L2_mul_integral f (wkpBaseCoordinateCLM (V : WkpSpaceOn n 1 2 Ω))).2.symm)


end WeightedCalderon.CriticalRegularity
