module

public import CriticalSobolevHessian
public import CappedGradientTesting

/-!
# The actual weak Hessian gives positive capped-test principal energy

The derivative columns are the true H1 weak gradients of the H2 field's
first derivatives. Their a.e. symmetry identifies the transpose of the
nonlinear radial test derivative. The positive principal energy estimate
is therefore about these actual weak derivatives, without a classical
Hessian or a regularity certificate for the unknown.
Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev ContDiff

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

def weakRadialTestGradient {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (W : WkpSpaceOn n 2 2 Ω)
    (S : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (k : Fin n) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n => (S (wkpGradientCLM (partialDerivCLM i W) x)) k

theorem weakRadialTestGradient_eq_ae {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (W : WkpSpaceOn n 2 2 Ω) :
    ∀ᵐ x ∂domainMeasure n Ω,
      ∀ S : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n),
      (∀ v w, ⟪S v, w⟫_ℝ = ⟪v, S w⟫_ℝ) → ∀ k : Fin n,
        weakRadialTestGradient W S x k =
          weakHessianMap W x (S (EuclideanSpace.single k 1)) := by
  filter_upwards [weakHessianMap_symmetric_ae W] with x hx
  intro S hS k
  apply PiLp.ext
  intro i
  change (S (wkpGradientCLM (partialDerivCLM i W) x)) k = _
  rw [← weakHessianMap_single W x i]
  exact symmetric_map_transpose_coordinates (weakHessianMap W x) S hx hS i k

theorem actual_capped_gradient_principal_energy_lower_ae {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (W : WkpSpaceOn n 2 2 Ω) :
    ∀ᵐ x ∂domainMeasure n Ω,
      ∀ B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n),
      ∀ θ : ℝ, 0 ≤ θ → (∀ v, θ * ‖v‖ ^ 2 ≤ ⟪B v, v⟫_ℝ) →
      ∀ (a : EuclideanSpace ℝ (Fin n)) (r τ : ℝ), 0 ≤ r → 0 < τ →
        (cappedGradientBase 1 τ a ^ (r / 2)) * θ *
            (∑ k : Fin n, ‖wkpGradientCLM (partialDerivCLM k W) x‖ ^ 2) ≤
          ∑ k : Fin n, ⟪B (wkpGradientCLM (partialDerivCLM k W) x),
            weakRadialTestGradient W (cappedRegularizedTensor (r + 2) 1 1 τ a) x k⟫_ℝ := by
  filter_upwards [weakRadialTestGradient_eq_ae W] with x hx
  intro B θ hθ hB a r τ hr hτ
  have hS (v w : EuclideanSpace ℝ (Fin n)) :
      ⟪cappedRegularizedTensor (r + 2) 1 1 τ a v, w⟫_ℝ =
        ⟪v, cappedRegularizedTensor (r + 2) 1 1 τ a w⟫_ℝ :=
    cappedRegularizedTensor_symmetric _ _ _ _ _ _ _
  simp_rw [hx _ hS, ← weakHessianMap_single W x]
  exact capped_gradient_test_principal_energy_lower B (weakHessianMap W x) θ hθ hB a r τ hr hτ


theorem actual_capped_solution_principal_energy_lower_ae {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (W : WkpSpaceOn n 2 2 Ω)
    (p ε L : ℝ) (hp : 1 < p) (hε : 0 < ε) (hL : 0 < L) :
    ∀ᵐ x ∂domainMeasure n Ω, ∀ (r τ : ℝ), 0 ≤ r → 0 < τ →
      (cappedGradientBase 1 τ
        (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x) ^ (r / 2)) *
        cappedLowerConstant p 1 ε L *
          (∑ k : Fin n, ‖wkpGradientCLM (partialDerivCLM k W) x‖ ^ 2) ≤
      ∑ k : Fin n, ⟪cappedRegularizedTensor p 1 ε L
          (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)
          (wkpGradientCLM (partialDerivCLM k W) x),
        weakRadialTestGradient W (cappedRegularizedTensor (r + 2) 1 1 τ
          (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)) x k⟫_ℝ := by
  filter_upwards [actual_capped_gradient_principal_energy_lower_ae W] with x hx
  intro r τ hr hτ
  let a := wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x
  have hθ : 0 ≤ cappedLowerConstant p 1 ε L :=
    (cappedLowerConstant_pos p 1 ε L hp (by norm_num) hε hL).le
  have hcoercive (v : EuclideanSpace ℝ (Fin n)) :
      cappedLowerConstant p 1 ε L * ‖v‖ ^ 2 ≤
        ⟪cappedRegularizedTensor p 1 ε L a v, v⟫_ℝ := by
    rw [real_inner_comm]
    exact (cappedRegularizedTensor_global_bounds p 1 ε L hp (by norm_num) hε hL a v).1
  exact hx (cappedRegularizedTensor p 1 ε L a) (cappedLowerConstant p 1 ε L) hθ hcoercive a r τ hr hτ


end WeightedCalderon.CriticalRegularity
