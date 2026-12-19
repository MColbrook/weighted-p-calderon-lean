module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# The exact symmetric/skew commutator energy identity

This verifies the general real inner-product calculation used in source
Section 3.5. Completeness and boundedness of the operators are unnecessary,
so the result applies to a compact-test-function invariant domain. Proving
the actual differential operators have the displayed symmetry and positive
commutator remains an operator-specific obligation.
-/

@[expose] public section

namespace WeightedCalderon.CommutatorEnergy

open scoped InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def IsFormSymmetric (S : V →ₗ[ℝ] V) : Prop :=
  ∀ x y, ⟪S x, y⟫_ℝ = ⟪x, S y⟫_ℝ

def IsFormSkew (A : V →ₗ[ℝ] V) : Prop :=
  ∀ x y, ⟪A x, y⟫_ℝ = -⟪x, A y⟫_ℝ

def commutator (S A : V →ₗ[ℝ] V) : V →ₗ[ℝ] V := S.comp A - A.comp S

theorem commutator_form (S A : V →ₗ[ℝ] V)
    (hS : IsFormSymmetric S) (hA : IsFormSkew A) (v : V) :
    ⟪commutator S A v, v⟫_ℝ = 2 * ⟪S v, A v⟫_ℝ := by
  simp only [commutator, LinearMap.sub_apply, LinearMap.comp_apply, inner_sub_left]
  rw [hS (A v) v, hA (S v) v, real_inner_comm (A v) (S v)]
  ring

theorem norm_sum_sq (S A : V →ₗ[ℝ] V)
    (hS : IsFormSymmetric S) (hA : IsFormSkew A) (v : V) :
    ‖S v + A v‖ ^ 2 = ‖S v‖ ^ 2 + ‖A v‖ ^ 2 + ⟪commutator S A v, v⟫_ℝ := by
  rw [commutator_form S A hS hA v]
  calc
    _ = ⟪S v + A v, S v + A v⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
    _ = _ := by
      simp only [inner_add_left, inner_add_right, real_inner_self_eq_norm_sq]
      rw [real_inner_comm (A v) (S v)]
      ring

theorem coercivity_of_commutator_lower (S A : V →ₗ[ℝ] V)
    (hS : IsFormSymmetric S) (hA : IsFormSkew A) (α : ℝ) (hα : 0 ≤ α)
    (v : V) (hlower : α ^ 2 * ‖v‖ ^ 2 ≤ ⟪commutator S A v, v⟫_ℝ) :
    α * ‖v‖ ≤ ‖S v + A v‖ ∧ ‖S v‖ ≤ ‖S v + A v‖ := by
  have hid := norm_sum_sq S A hS hA v
  have hc : 0 ≤ ⟪commutator S A v, v⟫_ℝ :=
    (mul_nonneg (sq_nonneg α) (sq_nonneg ‖v‖)).trans hlower
  constructor
  · have hs : (α * ‖v‖) ^ 2 ≤ ‖S v + A v‖ ^ 2 := by
      nlinarith [sq_nonneg ‖S v‖, sq_nonneg ‖A v‖]
    exact (sq_le_sq₀ (mul_nonneg hα (norm_nonneg _)) (norm_nonneg _)).mp hs
  · apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    nlinarith [sq_nonneg ‖A v‖]

end WeightedCalderon.CommutatorEnergy
