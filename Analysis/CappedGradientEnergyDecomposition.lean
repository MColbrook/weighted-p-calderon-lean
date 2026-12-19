module

public import CappedGradientPowerEquation
public import CappedGradientLoadContraction

/-!
# Exact decomposition of the actual weak gradient-power energy

The principal, cutoff, drift and prescribed-log-Hessian terms are
identified exactly. The constitutive norm budget is derived from the
proved global Lipschitz bound, and the gradient square identity is actual
Frechet calculus. No bound on a PDE unknown is supplied.
Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev ContDiff

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

theorem cappedRegularizedTensor_norm_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    (p γ ε L : ℝ) (hp : 1 < p) (hγ : 0 < γ) (hε : 0 < ε) (hL : 0 < L) (a : E) :
    ‖cappedRegularizedTensor p γ ε L a‖ ≤ (cappedUpperConstant p γ ε L).toNNReal := by
  have hn := norm_fderiv_le_of_lipschitz ℝ
    (cappedRegularizedFlux_lipschitz (E := E) p γ ε L hp hγ hε hL) (x₀ := a)
  simpa only [(hasFDerivAt_cappedRegularizedFlux p γ ε L hε hL a).fderiv] using hn

theorem capped_power_test_flux {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (r τ : ℝ) (a : E) :
    cappedRegularizedFlux (r + 2) 1 1 τ a = (cappedGradientBase 1 τ a ^ (r / 2)) • a := by
  have he : r + 2 - 2 = r := by ring
  simp only [cappedRegularizedFlux, he, one_mul]

theorem gradient_actual_square {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    (η : E → ℝ) (hη : Differentiable ℝ η) (x : E) :
    gradient (fun y => (η y) ^ 2) x = (2 * η x) • gradient η x := by
  have hd := (hη x).hasFDerivAt.mul (hη x).hasFDerivAt
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt]
  convert! hd using 1
  · funext y
    simp only [Pi.mul_apply, pow_two]
  · ext v
    have hv : fderiv ℝ η x v = ⟪gradient η x, v⟫_ℝ := by rw [← toDual_gradient]; rfl
    simp only [InnerProductSpace.toDual_apply_apply, real_inner_smul_left,
      ContinuousLinearMap.add_apply, smul_apply, smul_eq_mul, hv]
    ring

theorem cappedGradientPowerEnergy_decomposition {n : ℕ}
    {V : Set (EuclideanSpace ℝ (Fin n))}
    (p ε L r τ : ℝ) (ψ : EuclideanSpace ℝ (Fin n) → ℝ)
    (W : WkpSpaceOn n 2 2 V) (x : EuclideanSpace ℝ (Fin n)) :
    cappedGradientPowerEnergy p ε L r τ ψ W x =
      ψ x * (∑ k : Fin n, ⟪cappedRegularizedTensor p 1 ε L
        (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)
        (wkpGradientCLM (partialDerivCLM k W) x),
        weakRadialTestGradient W (cappedRegularizedTensor (r + 2) 1 1 τ
          (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)) x k⟫_ℝ) +
      (cappedGradientBase 1 τ (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x) ^ (r / 2)) *
        ⟪cappedRegularizedTensor p 1 ε L
          (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)
          (weakHessianMap W x (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)),
          gradient ψ x⟫_ℝ := by
  classical
  let a := wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x
  let H := weakHessianMap W x
  let T := cappedRegularizedTensor p 1 ε L a
  let α := cappedGradientBase 1 τ a ^ (r / 2)
  have hflux (k : Fin n) : cappedRegularizedFlux (r + 2) 1 1 τ a k = α * a k := by
    rw [capped_power_test_flux]
    rfl
  unfold cappedGradientPowerEnergy
  simp_rw [inner_add_right, inner_smul_right]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  change (∑ k : Fin n, cappedRegularizedFlux (r + 2) 1 1 τ a k *
    ⟪T (wkpGradientCLM (partialDerivCLM k W) x), gradient ψ x⟫_ℝ) = α * ⟪T (H a), gradient ψ x⟫_ℝ
  simp_rw [hflux, ← weakHessianMap_single W x]
  rw [show (∑ k : Fin n, α * a k * ⟪T (H (EuclideanSpace.single k 1)), gradient ψ x⟫_ℝ) =
      α * (∑ k : Fin n, a k * ⟪T (H (EuclideanSpace.single k 1)), gradient ψ x⟫_ℝ) by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring]
  exact congrArg (α * ·) (euclidean_weighted_column_inner (T.comp H) a (gradient ψ x))

theorem cappedGradientPowerLoad_decomposition_ae {n : ℕ}
    {V : Set (EuclideanSpace ℝ (Fin n))}
    (hV : IsOpen V) (hVb : Bornology.IsBounded V)
    (p ε L : ℝ) (hp : 1 < p) (hε : 0 < ε) (hL : 0 < L)
    (b : EuclideanSpace ℝ (Fin n) → ℝ)
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hbc : HasCompactSupport b)
    (W : WkpSpaceOn n 2 2 V) (F : WkpSpaceOn n 1 2 V)
    (hF : (wkpBaseCoordinateCLM F : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n V]
      fun x => ⟪cappedRegularizedFlux p 1 ε L
        (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x), gradient b x⟫_ℝ)
    (r τ : ℝ) (ψ : EuclideanSpace ℝ (Fin n) → ℝ) :
    ∀ᵐ x ∂domainMeasure n V,
      cappedGradientPowerLoad r τ ψ W F x =
      ψ x * (cappedGradientBase 1 τ (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x) ^ (r / 2)) *
        (⟪cappedRegularizedTensor p 1 ε L
          (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)
          (weakHessianMap W x (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)), gradient b x⟫_ℝ +
        ⟪cappedRegularizedFlux p 1 ε L
          (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x),
          fderiv ℝ (gradient b) x (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)⟫_ℝ) := by
  filter_upwards [actual_capped_forcing_gradient_contraction_ae hV hVb p ε L hp hε hL b hb hbc W F hF]
    with x hx
  rw [← hx]
  unfold cappedGradientPowerLoad
  simp_rw [capped_power_test_flux]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  change _ = _
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  ring


end WeightedCalderon.CriticalRegularity
