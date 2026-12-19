module

public import CappedGradientLoadContraction

/-!
# Exact scalar load after positive-weight cancellation in the differentiated PDE

The true derivative of the logarithmic H1 forcing is the sum of its drift
term and its classical prescribed-log Hessian term. Subtracting that drift
leaves the literal scalar Hessian-b load. The unknown is only an actual H2
graph; its weak Hessian or classical regularity is not assumed as extra data.
This pointwise a.e. identity prepares the actual weighted bounded-load
linear equation, with its sign and regularization dependence preserved.
Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev ContDiff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

theorem capped_log_forcing_component_decomposition_ae {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (p ε L : ℝ) (hp : 1 < p) (hε : 0 < ε) (hL : 0 < L)
    (b : EuclideanSpace ℝ (Fin n) → ℝ)
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hbc : HasCompactSupport b)
    (W : WkpSpaceOn n 2 2 Ω) (F : WkpSpaceOn n 1 2 Ω)
    (hF : (wkpBaseCoordinateCLM F : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n Ω]
      fun x => ⟪cappedRegularizedFlux p 1 ε L
        (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x),gradient b x⟫_ℝ)
    (k : Fin n) :
    ∀ᵐ x ∂domainMeasure n Ω,
      wkpCoordinateCLM (singleDerivIndex n k) F x =
        ⟪cappedRegularizedTensor p 1 ε L
          (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)
          (wkpGradientCLM (partialDerivCLM k W) x),gradient b x⟫_ℝ +
        ⟪cappedRegularizedFlux p 1 ε L
          (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x),
          fderiv ℝ (gradient b) x (EuclideanSpace.single k 1)⟫_ℝ := by
  filter_upwards [capped_log_forcing_derivative_ae hΩ hΩb p ε L hp hε hL b hb hbc W F hF k]
    with x hx
  rw [hx]
  simp only [PiLp.inner_apply,RCLike.inner_apply,conj_trivial]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [actual_log_hessian_basis_coordinate b hb x k i,PDE.gradient_apply_eq_partialDeriv,
    (hasFDerivAt_cappedRegularizedFlux p 1 ε L hε hL _).fderiv]
  ring

theorem capped_log_forcing_weighted_remainder_ae {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (p ε L : ℝ) (hp : 1 < p) (hε : 0 < ε) (hL : 0 < L)
    (b : EuclideanSpace ℝ (Fin n) → ℝ)
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hbc : HasCompactSupport b)
    (W : WkpSpaceOn n 2 2 Ω) (F : WkpSpaceOn n 1 2 Ω)
    (hF : (wkpBaseCoordinateCLM F : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n Ω]
      fun x => ⟪cappedRegularizedFlux p 1 ε L
        (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x),gradient b x⟫_ℝ)
    (k : Fin n) :
    ∀ᵐ x ∂domainMeasure n Ω,
      wkpCoordinateCLM (singleDerivIndex n k) F x -
        ⟪cappedRegularizedTensor p 1 ε L
          (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)
          (wkpGradientCLM (partialDerivCLM k W) x),gradient b x⟫_ℝ =
        ⟪cappedRegularizedFlux p 1 ε L
          (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x),
          fderiv ℝ (gradient b) x (EuclideanSpace.single k 1)⟫_ℝ := by
  filter_upwards [capped_log_forcing_component_decomposition_ae hΩ hΩb p ε L hp hε hL b hb hbc W F hF k]
    with x hx
  linarith only [hx]


end WeightedCalderon.CriticalRegularity
