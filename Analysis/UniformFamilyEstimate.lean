module

public import UniformFamilyBounds
public import InteriorEstimateGeometry
public import SobolevCutoffNorm

/-!
# Uniform all-order elliptic estimates for the actual coefficient family

The one displayed constant is chosen from the family budgets and fixed
cutoffs before the small parameter. Every coefficient hypothesis of the
proved elliptic estimate is discharged from actual family properties.
Author: Codex AI; Mathlib/PDEAtlas reuse Apache-2.0.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace WeightedCalderon.Friedrichs

open MeasureTheory Set
open scoped ENNReal Sobolev
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.Profile

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}

set_option backward.isDefEq.respectTransparency false

def uniformFamilyEstimateConstant (W : UniformEllipticFamily n)
    (I : InteriorEstimateGeometry n Ω) (k : ℕ) : ℝ :=
  compactTestEstimateConstant n
    |scaledInteriorFullNormConstant I.outer_open I.inner I.inner_support
      W.budget ((n : ℝ) * W.budget) (((n : ℝ) + 1) * W.budget) W.budget
      ‖testFunctionLpTop (n := n) (Ω := Ω) I.outer‖ (nativePartialTopSum Ω I.outer)
      ‖testFunctionLpTop (n := n) (Ω := univ) I.inner‖ (nativePartialTopSum univ I.inner)
      W.budget W.floor| (fun r (_ : FullLinearCoefficientIndex n) ↦ W.cap r) k

theorem uniformFamilyEstimateConstant_nonneg (W : UniformEllipticFamily n)
    (I : InteriorEstimateGeometry n Ω) (k : ℕ) : 0 ≤ uniformFamilyEstimateConstant W I k :=
  compactTestEstimateConstant_nonneg _ (abs_nonneg _) _ (fun r _ ↦ W.cap_nonneg r) k

set_option maxHeartbeats 1500000 in
theorem uniformFamily_cutoff_all_orders (W : UniformEllipticFamily n)
    (hΩ : IsOpen Ω) (I : InteriorEstimateGeometry n Ω)
    (μ : Approximation.Mollifier n) (k : ℕ) (ψ : NativeTest n)
    (hψ : tsupport ψ.toFun ⊆ I.innerSet)
    (s : SmallParameter W.radius) (U : WkpSpaceOn n (k + 2) 2 univ) :
    scaledGraphSum (s : ℝ) (nativeCompactMultiplier (k + 2) ψ U) ≤
      uniformFamilyEstimateConstant W I k *
        (scaledGraphSum (s : ℝ)
          (nativeSobolevWordOperator (s : ℝ) k (W.coefficient s) (W.smooth s) (W.jets s) (W.jets_rows s)
            fullLinearDerivativeWord fullLinearDerivativeWord_length
            (nativeCompactMultiplier (k + 2) ψ U)) +
          ‖wkpBaseCoordinateCLM (nativeCompactMultiplier (k + 2) ψ U)‖) := by
  have he := native_elliptic_sobolev_cutoff_all_orders hΩ I.outer_open I.outer_subset
    (s : ℝ) s.property.1 (s.property.2.trans W.radius_le_one)
    (W.coefficient s) (W.smooth s) (W.jets s) (W.jets_rows s)
    (fun i j ↦ W.graph s (.inr (.inr (i,j))))
    (fun i j ↦ W.lipschitz s (.inr (.inr (i,j))))
    (fun i j ↦ W.lipschitz_spec s _) (fun i j ↦ uniformFamily_graph_base_ae W s _)
    W.floor_pos (W.elliptic s)
    I.outer I.outer_support I.outer_one I.inner I.inner_support I.inner I.inner_support
    I.innerSet I.inner_open I.inner_subset I.inner_one I.inner_one
    W.budget ((n : ℝ) * W.budget) (((n : ℝ) + 1) * W.budget) W.budget
    ‖testFunctionLpTop (n := n) (Ω := Ω) I.outer‖ (nativePartialTopSum Ω I.outer)
    ‖testFunctionLpTop (n := n) (Ω := univ) I.inner‖ (nativePartialTopSum univ I.inner)
    W.budget W.budget_nonneg (mul_nonneg (Nat.cast_nonneg _) W.budget_nonneg)
    (mul_nonneg (by positivity) W.budget_nonneg) W.budget_nonneg
    (norm_nonneg _) (nativePartialTopSum_nonneg _ _) (norm_nonneg _) (nativePartialTopSum_nonneg _ _)
    W.budget_nonneg (fun i j ↦ W.base_bound s _) (fun i j ↦ W.lipschitz_bound s _)
    (fun i j ↦ W.graph_bound s _) (uniformFamily_drift_bound W s Ω)
    (uniformFamily_potential_bound W s Ω) le_rfl (norm_partialTestFunctionLpTop_le_sum _ _)
    le_rfl (norm_partialTestFunctionLpTop_le_sum _ _)
    (fun r (_ : FullLinearCoefficientIndex n) ↦ W.cap r) (fun r _ ↦ W.cap_nonneg r) (W.scaled_jets s) μ k ψ hψ U
  rw [← nativeCompactMultiplier_eq_higherOrderCutoff μ (k + 2) (by omega) ψ] at he
  exact he

end WeightedCalderon.Friedrichs
