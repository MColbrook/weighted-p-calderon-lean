module

public import CappedRelativeHessianLoad
public import CappedWeightedRelativeLevelCoefficient
public import NativeEquationScaling

/-!
# Actual native normalized coefficient and scalar-load identities

The true Jacobian chain rule identifies constant-scaled native coefficients
with the literal normalized capped flux Jacobian. Genuine scalar load
representatives identify the separately constructed normalized load with
the actual constant multiple of the original L2 load. These are native
class equalities and actual a.e. formulas, so the proved weak-equation
rescaling theorem can be applied without a normalized-equation certificate.
Reuse: Mathlib Lp scalar actions and the actual normalized Frechet rule.
Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace PDE.Analysis
open scoped ENNReal InnerProductSpace Sobolev ContDiff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

theorem native_scaled_capped_coefficients_normalized_jacobian_ae {n : ℕ}
    {V : Set (EuclideanSpace ℝ (Fin n))}
    (p μ ε L : ℝ) (hε : 0 < ε) (hL : 0 < L)
    (γ : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (A : Fin n → Fin n → DerivLp n ∞ V)
    (hA : ∀ i j, (A i j : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n V]
      fun x => γ x*jacobianMatrix (cappedRegularizedFlux p 1 ε L) (g x) i j) :
    ∀ i j, (((((ε+μ^2)^((p-2)/2))⁻¹ • A i j : DerivLp n ∞ V)) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n V]
      fun x => γ x*jacobianMatrix (cappedScaleNormalizedFlux p μ ε L) (g x) i j := by
  intro i j
  filter_upwards [Lp.coeFn_smul (((ε+μ^2)^((p-2)/2))⁻¹) (A i j),hA i j] with x hx ha
  simp only [Pi.smul_apply,smul_eq_mul] at hx
  rw [hx,ha,jacobianMatrix_cappedScaleNormalizedFlux p μ ε L hε hL]
  ring

theorem native_relative_capped_Hessian_load_eq_scaled {n : ℕ}
    {V : Set (EuclideanSpace ℝ (Fin n))}
    (p μ ε L : ℝ) (b : EuclideanSpace ℝ (Fin n) → ℝ)
    (W : WkpSpaceOn n 2 2 V) (f F : Fin n → DerivLp n 2 V)
    (hf : ∀ k, (f k : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n V]
      fun x => Real.exp (b x)*⟪cappedRegularizedFlux p 1 ε L
        (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x),
        fderiv ℝ (gradient b) x (EuclideanSpace.single k 1)⟫_ℝ)
    (hF : ∀ k, (F k : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n V]
      fun x => Real.exp (b x)*⟪((ε+μ^2)^((p-2)/2))⁻¹ • cappedRegularizedFlux p 1 ε L
        (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x),
        fderiv ℝ (gradient b) x (EuclideanSpace.single k 1)⟫_ℝ) :
    ∀ k, F k = ((ε+μ^2)^((p-2)/2))⁻¹ • f k := by
  intro k
  apply Lp.ext
  filter_upwards [hf k,hF k,Lp.coeFn_smul (((ε+μ^2)^((p-2)/2))⁻¹) (f k)] with x hx hFx hs
  simp only [Pi.smul_apply,smul_eq_mul] at hs
  rw [hFx,hs,hx,real_inner_smul_left]
  ring


end WeightedCalderon.CriticalRegularity
