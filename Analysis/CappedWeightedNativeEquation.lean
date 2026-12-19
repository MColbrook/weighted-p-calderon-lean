module

public import CappedWeightedPairing
public import CappedWeightedCompactEquation
public import PDE.Elliptic.Regularity.Interior.DeGiorgi.Rescaling.Testing

/-!
# The literal weighted differentiated equation holds for every native H10 test

The actual bounded coefficient representatives identify the true weighted
capped tensor form. The actual scalar load representatives identify the
right hand side. Genuine compact-test density then extends the already
proved literal weighted compact equation to every actual H10 test.
This bridge proves the native weak equation; it does not assume it.
Author: Codex AI; reuse pinned PDEAtlas actual density.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace PDE.Analysis
open scoped ENNReal InnerProductSpace Sobolev ContDiff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

theorem weighted_capped_native_equation_of_actual_compact_equation {n : ℕ}
    {V : Set (EuclideanSpace ℝ (Fin n))} (hV : IsOpen V)
    (p ε L : ℝ) (hε : 0 < ε) (hL : 0 < L)
    (b : EuclideanSpace ℝ (Fin n) → ℝ) (W : WkpSpaceOn n 2 2 V)
    (C : Fin n → Fin n → DerivLp n ∞ V)
    (hC : ∀ i j, (C i j : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n V]
      fun x => Real.exp (b x)*jacobianMatrix (cappedRegularizedFlux p 1 ε L)
        (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x) i j)
    (f : Fin n → DerivLp n 2 V)
    (hf : ∀ k, (f k : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n V]
      fun x => Real.exp (b x) * ⟪cappedRegularizedFlux p 1 ε L
        (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x),
        fderiv ℝ (gradient b) x (EuclideanSpace.single k 1)⟫_ℝ)
    (heq : ∀ (k : Fin n) (ψ : TestFunctionOn n V),
      (∫ x, cappedWeightedDerivativePair p ε L b W k ψ.1.toFun x ∂domainMeasure n V) =
        ∫ x, cappedWeightedHessianLoad p ε L b W k ψ.1.toFun x ∂domainMeasure n V) :
    ∀ k : Fin n, IsInteriorWeakDivergenceSolution C (f k) (partialDerivCLM k W) := by
  intro k
  have htest (ψ : TestFunctionOn n V) :
      interiorVariableCoeffForm (multiplicationCoefficientOperator C) (partialDerivCLM k W) (testFunctionToH10 ψ) =
        loadFunctional (f k) (testFunctionToH10 ψ) := by
    obtain ⟨_,hpair⟩ := capped_weighted_tensor_integrable_pairing p ε L hε hL
      (fun x => Real.exp (b x)) (fun x => wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)
      C hC (partialDerivCLM k W) (testFunctionToH10 ψ)
    have hgrad : (wkpGradientCLM (testFunctionToH10 ψ : WkpSpaceOn n 1 2 V) :
        EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[domainMeasure n V] gradient ψ.1.toFun := by
      exact wkpGradientCLM_testFunctionToWkp_ae ψ
    calc
      _ = ∫ x, Real.exp (b x) * ⟪cappedRegularizedTensor p 1 ε L
          (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)
          (wkpGradientCLM (partialDerivCLM k W) x),
          wkpGradientCLM (testFunctionToH10 ψ : WkpSpaceOn n 1 2 V) x⟫_ℝ ∂domainMeasure n V := hpair.symm
      _ = ∫ x, cappedWeightedDerivativePair p ε L b W k ψ.1.toFun x ∂domainMeasure n V := by
        apply integral_congr_ae
        filter_upwards [hgrad] with x hx
        rw [hx]
        rfl
      _ = ∫ x, cappedWeightedHessianLoad p ε L b W k ψ.1.toFun x ∂domainMeasure n V := heq k ψ
      _ = _ := by
        rw [loadFunctional_apply,inner_base_testFunction_eq_integral]
        apply integral_congr_ae
        filter_upwards [hf k] with x hx
        rw [hx]
        unfold cappedWeightedHessianLoad
        ring
  refine ⟨hV,?_⟩
  have heq :
      (interiorVariableCoeffForm (multiplicationCoefficientOperator C) (partialDerivCLM k W) : Wkp0SpaceOn n 1 2 V → ℝ) ∘
          testFunctionToH10Linear =
        (loadFunctional (f k) : Wkp0SpaceOn n 1 2 V → ℝ) ∘ testFunctionToH10Linear := by
    funext ψ
    exact htest ψ
  exact fun v => congrFun (denseRange_testFunctionToH10Linear.equalizer
    (interiorVariableCoeffForm (multiplicationCoefficientOperator C) (partialDerivCLM k W)).continuous
    (loadFunctional (f k)).continuous heq) v


end WeightedCalderon.CriticalRegularity
