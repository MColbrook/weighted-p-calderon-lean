module

public import CappedHessianLoadIntegrability

/-!
# Actual weighted differentiated compact equation with only scalar Hessian-b load

The native H1 weighted capped weak solution acquires its genuine local H2
representative. Positive exponential compact tests in the true differentiated
weak equation cancel the logarithmic drift exactly. Both remaining literal
integrands are proved integrable. The result is the actual compact-test
form of div(exp(b) DA(Du) D(partial_k u)) = -exp(b)<A(Du),D(partial_k b)>.
No differentiated solver, bounded-load certificate or classical unknown
is supplied. Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev ContDiff Distributions

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

def cappedWeightedDerivativePair {n : ℕ} {V : Set (EuclideanSpace ℝ (Fin n))}
    (p ε L : ℝ) (b : EuclideanSpace ℝ (Fin n) → ℝ)
    (W : WkpSpaceOn n 2 2 V) (k : Fin n) (ψ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.exp (b x) * ⟪cappedRegularizedTensor p 1 ε L
    (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)
    (wkpGradientCLM (partialDerivCLM k W) x),gradient ψ x⟫_ℝ

def cappedWeightedHessianLoad {n : ℕ} {V : Set (EuclideanSpace ℝ (Fin n))}
    (p ε L : ℝ) (b : EuclideanSpace ℝ (Fin n) → ℝ)
    (W : WkpSpaceOn n 2 2 V) (k : Fin n) (ψ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (Real.exp (b x)*ψ x) * ⟪cappedRegularizedFlux p 1 ε L
    (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x),
    fderiv ℝ (gradient b) x (EuclideanSpace.single k 1)⟫_ℝ

theorem exists_actual_weighted_capped_compact_gradient_equation {n : ℕ}
    {Ω V : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hV : IsOpen V)
    (hVc : IsCompact (closure V)) (hVΩ : closure V ⊆ Ω)
    (p ε L : ℝ) (hp : 1 < p) (hε : 0 < ε) (hL : 0 < L)
    (b : EuclideanSpace ℝ (Fin n) → ℝ)
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hbc : HasCompactSupport b)
    (U : WkpSpaceOn n 1 2 Ω)
    (hweak : ∀ v : Wkp0SpaceOn n 1 2 Ω,
      Integrable (nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U v) (domainMeasure n Ω) ∧
      (∫ x, nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U v x ∂domainMeasure n Ω) = 0) :
    ∃ W : WkpSpaceOn n 2 2 V,
      lowerOrderCLM (by omega : 1 ≤ 2) W = restrictCLM hV.measurableSet (subset_closure.trans hVΩ) U ∧
      ∀ (k : Fin n) (ψ : TestFunctionOn n V),
        Integrable (cappedWeightedDerivativePair p ε L b W k ψ.1.toFun) (domainMeasure n V) ∧
        Integrable (cappedWeightedHessianLoad p ε L b W k ψ.1.toFun) (domainMeasure n V) ∧
        (∫ x, cappedWeightedDerivativePair p ε L b W k ψ.1.toFun x ∂domainMeasure n V) =
          ∫ x, cappedWeightedHessianLoad p ε L b W k ψ.1.toFun x ∂domainMeasure n V := by
  obtain ⟨W,F,hW,hF,heq⟩ := exists_literal_capped_gradient_equation hΩ hΩb hV hVc hVΩ
    p ε L hp hε hL b hb hbc U hweak
  refine ⟨W,hW,?_⟩
  intro k ψ
  let σ := expPositiveTest b hb ψ
  obtain ⟨hl,hr,hz⟩ := heq k (testFunctionToH10 σ)
  let A (x : EuclideanSpace ℝ (Fin n)) := cappedRegularizedTensor p 1 ε L
    (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)
    (wkpGradientCLM (partialDerivCLM k W) x)
  let l (x : EuclideanSpace ℝ (Fin n)) := ⟪A x,gradient σ.1.toFun x⟫_ℝ
  let r (x : EuclideanSpace ℝ (Fin n)) := wkpCoordinateCLM (singleDerivIndex n k) F x * σ.1 x
  let H := cappedWeightedHessianLoad p ε L b W k ψ.1.toFun
  have hgrad : (wkpGradientCLM (testFunctionToH10 σ : WkpSpaceOn n 1 2 V) :
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[domainMeasure n V]
      gradient σ.1.toFun := by exact wkpGradientCLM_testFunctionToWkp_ae σ
  have hleft : (fun x => ⟪A x,wkpGradientCLM (testFunctionToH10 σ : WkpSpaceOn n 1 2 V) x⟫_ℝ)
      =ᵐ[domainMeasure n V] l := by
    filter_upwards [hgrad] with x hx
    exact congrArg (fun z => ⟪A x,z⟫_ℝ) hx
  have hright : (fun x => wkpCoordinateCLM (singleDerivIndex n k) F x * baseCoordCLM (testFunctionToH10 σ) x)
      =ᵐ[domainMeasure n V] r := by
    filter_upwards [baseCoordCLM_testFunction_apply_ae σ] with x hx
    exact congrArg (wkpCoordinateCLM (singleDerivIndex n k) F x * ·) hx
  have hli : Integrable l (domainMeasure n V) := hl.congr hleft
  have hri : Integrable r (domainMeasure n V) := hr.congr hright
  have hzi : (∫ x, l x ∂domainMeasure n V) = ∫ x, r x ∂domainMeasure n V :=
    (integral_congr_ae hleft).symm.trans (hz.trans (integral_congr_ae hright))
  have hHi : Integrable H (domainMeasure n V) := by
    have hi := capped_hessian_log_load_test_integrable (hVc.isBounded.subset subset_closure)
      p ε L hp hε hL b hb W k σ.1
    convert! hi using 1
  have hpidentity : cappedWeightedDerivativePair p ε L b W k ψ.1.toFun =ᵐ[domainMeasure n V]
      fun x => l x - (r x-H x) := by
    filter_upwards [capped_log_forcing_component_decomposition_ae hV
      (hVc.isBounded.subset subset_closure) p ε L hp hε hL b hb hbc W F hF k] with x hx
    dsimp only [cappedWeightedDerivativePair,l,r,H,cappedWeightedHessianLoad]
    rw [show gradient σ.1.toFun x = Real.exp (b x) •
      (gradient ψ.1.toFun x + ψ.1 x • gradient b x) from expPositiveTest_gradient b hb ψ x,
      show σ.1 x = Real.exp (b x)*ψ.1 x from expPositiveTest_apply b hb ψ x,hx]
    simp only [A,inner_smul_right,inner_add_right]
    rw [show ψ.1.toFun x = ψ.1 x from rfl]
    ring
  refine ⟨(hli.sub (hri.sub hHi)).congr hpidentity.symm,hHi,?_⟩
  change (∫ x, cappedWeightedDerivativePair p ε L b W k ψ.1.toFun x ∂domainMeasure n V) =
    ∫ x, H x ∂domainMeasure n V
  rw [integral_congr_ae hpidentity]
  have hs := integral_sub hli (hri.sub hHi)
  simp only [Pi.sub_apply] at hs
  rw [hs,integral_sub hri hHi,hzi]
  ring


end WeightedCalderon.CriticalRegularity
