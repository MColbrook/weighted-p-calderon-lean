module

public import CappedUniformStructure

/-!
# The positive radial-test energy identity

This exact finite-dimensional identity is the principal energy in the
nonlinear gradient test. It retains the positive rank-one term, so a
nonnegative capped power does not destroy the true ellipticity constant.
The map H is arbitrary; no smooth PDE solution or regularity certificate is
assumed in this algebraic lemma.
Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter
open scoped InnerProductSpace ContDiff

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

theorem radial_tensor_basis_energy_identity {n : ℕ}
    (B H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (a : EuclideanSpace ℝ (Fin n)) (α β : ℝ) :
    (∑ i : Fin n, ⟪B (H (EuclideanSpace.single i 1)),
      H (α • EuclideanSpace.single i 1 + (β * a i) • a)⟫_ℝ) =
      α * (∑ i : Fin n, ⟪B (H (EuclideanSpace.single i 1)),
        H (EuclideanSpace.single i 1)⟫_ℝ) + β * ⟪B (H a), H a⟫_ℝ := by
  classical
  have hsum : ∑ i : Fin n, a i • H (EuclideanSpace.single i 1) = H a := by
    have hvec : (∑ i : Fin n, a i • EuclideanSpace.single i 1) = a := by
      ext j
      simp [EuclideanSpace.single, Pi.single_apply]
    simpa only [map_sum, map_smul] using congrArg H hvec
  have hBsum : ∑ i : Fin n, a i • B (H (EuclideanSpace.single i 1)) = B (H a) := by
    simpa only [map_sum, map_smul] using congrArg B hsum
  have hinner : (∑ i : Fin n, a i * ⟪B (H (EuclideanSpace.single i 1)), H a⟫_ℝ) =
      ⟪B (H a), H a⟫_ℝ := by
    rw [← hBsum, sum_inner]
    simp only [real_inner_smul_left]
  simp only [map_add, map_smul, inner_add_right, inner_smul_right]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  calc
    (∑ i : Fin n, β * a i * ⟪B (H (EuclideanSpace.single i 1)), H a⟫_ℝ) =
        β * (∑ i : Fin n, a i * ⟪B (H (EuclideanSpace.single i 1)), H a⟫_ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [hinner]

theorem capped_radial_test_tensor_basis {n : ℕ}
    (r τ : ℝ) (a : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    cappedRegularizedTensor (r + 2) 1 1 τ a (EuclideanSpace.single i 1) =
      (cappedGradientBase 1 τ a ^ (r / 2)) • EuclideanSpace.single i 1 +
        ((cappedGradientBase 1 τ a ^ (r / 2) * r * τ ^ 2 /
          ((τ + ‖a‖ ^ 2) ^ 2 * cappedGradientBase 1 τ a)) * a i) • a := by
  have he : r + 2 - 2 = r := by ring
  simp only [cappedRegularizedTensor, he, one_mul, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    EuclideanSpace.inner_single_right, conj_trivial, mul_one, one_mul, smul_eq_mul]

theorem capped_gradient_test_principal_energy_lower {n : ℕ}
    (B H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (θ : ℝ) (hθ : 0 ≤ θ)
    (hB : ∀ v, θ * ‖v‖ ^ 2 ≤ ⟪B v, v⟫_ℝ)
    (a : EuclideanSpace ℝ (Fin n)) (r τ : ℝ) (hr : 0 ≤ r) (hτ : 0 < τ) :
    (cappedGradientBase 1 τ a ^ (r / 2)) * θ *
        (∑ i : Fin n, ‖H (EuclideanSpace.single i 1)‖ ^ 2) ≤
      ∑ i : Fin n, ⟪B (H (EuclideanSpace.single i 1)),
        H (cappedRegularizedTensor (r + 2) 1 1 τ a (EuclideanSpace.single i 1))⟫_ℝ := by
  let α : ℝ := cappedGradientBase 1 τ a ^ (r / 2)
  let β : ℝ := α * r * τ ^ 2 / ((τ + ‖a‖ ^ 2) ^ 2 * cappedGradientBase 1 τ a)
  have hbase : 0 < cappedGradientBase 1 τ a := cappedGradientBase_pos 1 τ (by norm_num) hτ a
  have hα : 0 ≤ α := (Real.rpow_pos_of_pos hbase _).le
  have hβ : 0 ≤ β := by dsimp [β]; positivity
  have hdiag : θ * (∑ i : Fin n, ‖H (EuclideanSpace.single i 1)‖ ^ 2) ≤
      ∑ i : Fin n, ⟪B (H (EuclideanSpace.single i 1)), H (EuclideanSpace.single i 1)⟫_ℝ := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hB _
  have hrank : 0 ≤ β * ⟪B (H a), H a⟫_ℝ :=
    mul_nonneg hβ ((mul_nonneg hθ (sq_nonneg _)).trans (hB _))
  have heq : (∑ i : Fin n, ⟪B (H (EuclideanSpace.single i 1)),
      H (cappedRegularizedTensor (r + 2) 1 1 τ a (EuclideanSpace.single i 1))⟫_ℝ) =
      α * (∑ i : Fin n, ⟪B (H (EuclideanSpace.single i 1)),
        H (EuclideanSpace.single i 1)⟫_ℝ) + β * ⟪B (H a), H a⟫_ℝ := by
    simp_rw [capped_radial_test_tensor_basis]
    exact radial_tensor_basis_energy_identity B H a α β
  rw [heq]
  have hbasele : α * θ * (∑ i : Fin n, ‖H (EuclideanSpace.single i 1)‖ ^ 2) ≤
      α * (∑ i : Fin n, ⟪B (H (EuclideanSpace.single i 1)), H (EuclideanSpace.single i 1)⟫_ℝ) := by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hdiag hα
  exact hbasele.trans (le_add_of_nonneg_right hrank)


end WeightedCalderon.CriticalRegularity
