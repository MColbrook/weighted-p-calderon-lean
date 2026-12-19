module

public import Mathlib
public import NumeralContext

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Pointwise algebra of the weighted p-Laplace tensor

Source: Matthew J. Colbrook, `weighted_p_calderon.tex`, equations
`linearized-tensor` and `background-linearization-identity` (lines 338--348).
This module proves pointwise algebra, not differentiability of the PDE solution
operator, existence of its boundary maps, or the inverse uniqueness theorem.
The reusable Cauchy--Schwarz and real-power facts are from Mathlib (Apache 2.0).
-/

@[expose] public section

namespace WeightedCalderon

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The nonlinear flux vector at a point; real powers use Mathlib's convention. -/
noncomputable def flux (p γ : ℝ) (a : E) : E :=
  (γ * ‖a‖ ^ (p - 2)) • a

/-- Action of the tensor displayed in the manuscript, at a nonzero background. -/
noncomputable def linearizedAction (p γ : ℝ) (a v : E) : E :=
  (γ * ‖a‖ ^ (p - 2)) •
    (v + ((p - 2) * ⟪a, v⟫_ℝ / ‖a‖ ^ 2) • a)

/-- This proves the algebraic flux identity, without presupposing a PDE solution. -/
theorem linearizedAction_background (p γ : ℝ) (a : E) (ha : a ≠ 0) :
    linearizedAction p γ a a = (p - 1) • flux p γ a := by
  have hn : ‖a‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)
  have hsum : a + (p - 2) • a = (p - 1) • a := by
    calc
      a + (p - 2) • a = (1 + (p - 2)) • a := by rw [add_smul, one_smul]
      _ = (p - 1) • a := by congr 1; ring
  simp only [linearizedAction, flux, real_inner_self_eq_norm_sq]
  rw [mul_div_cancel_right₀ _ hn, hsum]
  rw [smul_smul, smul_smul]
  congr 1
  ring

/-- Scalar coercivity estimate underlying the tensor's eigenvalue bounds. -/
theorem scalar_quadratic_bounds (p y t : ℝ) (_hy : 0 ≤ y)
    (ht : 0 ≤ t) (hty : t ≤ y) :
    min 1 (p - 1) * y ≤ y + (p - 2) * t ∧
    y + (p - 2) * t ≤ max 1 (p - 1) * y := by
  by_cases hp : 2 ≤ p
  · rw [min_eq_left (by linarith), max_eq_right (by linarith)]
    constructor
    · nlinarith [mul_nonneg (show 0 ≤ p - 2 by linarith) ht]
    · nlinarith [mul_nonneg (show 0 ≤ p - 2 by linarith) (sub_nonneg.mpr hty)]
  · rw [min_eq_right (by linarith), max_eq_left (by linarith)]
    constructor
    · nlinarith [mul_nonneg (show 0 ≤ 2 - p by linarith) (sub_nonneg.mpr hty)]
    · nlinarith [mul_nonneg (show 0 ≤ 2 - p by linarith) ht]

/-- Cauchy--Schwarz gives the exact interval for the longitudinal quadratic term. -/
theorem longitudinal_bounds (a v : E) (ha : a ≠ 0) :
    0 ≤ ⟪a, v⟫_ℝ ^ 2 / ‖a‖ ^ 2 ∧
    ⟪a, v⟫_ℝ ^ 2 / ‖a‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  have hn : 0 < ‖a‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr ha)
  constructor
  · exact div_nonneg (sq_nonneg _) (le_of_lt hn)
  · apply (div_le_iff₀ hn).mpr
    have hc := real_inner_mul_inner_self_le a v
    rw [real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq] at hc
    nlinarith

/-- The tensor's quadratic form has the stated longitudinal/radial expression. -/
theorem linearizedAction_quadratic (p γ : ℝ) (a v : E) :
    ⟪v, linearizedAction p γ a v⟫_ℝ =
      (γ * ‖a‖ ^ (p - 2)) *
        (‖v‖ ^ 2 + (p - 2) * (⟪a, v⟫_ℝ ^ 2 / ‖a‖ ^ 2)) := by
  simp only [linearizedAction, inner_smul_right, inner_add_right,
    real_inner_self_eq_norm_sq, real_inner_comm v a]
  ring

/-- Exact upper and lower quadratic bounds, for every real p and nonzero a. -/
theorem linearizedAction_bounds (p γ : ℝ) (hγ : 0 ≤ γ) (a v : E) (ha : a ≠ 0) :
    (γ * ‖a‖ ^ (p - 2)) * min 1 (p - 1) * ‖v‖ ^ 2 ≤
      ⟪v, linearizedAction p γ a v⟫_ℝ ∧
    ⟪v, linearizedAction p γ a v⟫_ℝ ≤
      (γ * ‖a‖ ^ (p - 2)) * max 1 (p - 1) * ‖v‖ ^ 2 := by
  have hcoef : 0 ≤ γ * ‖a‖ ^ (p - 2) := mul_nonneg hγ (Real.rpow_nonneg (norm_nonneg _) _)
  obtain ⟨hl, hu⟩ := longitudinal_bounds a v ha
  obtain ⟨hlo, hup⟩ := scalar_quadratic_bounds p (‖v‖ ^ 2)
    (⟪a, v⟫_ℝ ^ 2 / ‖a‖ ^ 2) (sq_nonneg _) hl hu
  simp only [linearizedAction_quadratic]
  constructor
  · simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hlo hcoef
  · simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hup hcoef

/-- Positive definiteness in both the degenerate and singular exponent ranges. -/
theorem linearizedAction_positive (p γ : ℝ) (hp : 1 < p) (hγ : 0 < γ)
    (a v : E) (ha : a ≠ 0) (hv : v ≠ 0) :
    0 < ⟪v, linearizedAction p γ a v⟫_ℝ := by
  have hc : 0 < γ * ‖a‖ ^ (p - 2) :=
    mul_pos hγ (Real.rpow_pos_of_pos (norm_pos_iff.mpr ha) _)
  have hm : 0 < min 1 (p - 1) := lt_min (by norm_num) (sub_pos.mpr hp)
  have hl := (linearizedAction_bounds p γ (le_of_lt hγ) a v ha).1
  exact lt_of_lt_of_le
    (mul_pos (mul_pos hc hm) (sq_pos_of_pos (norm_pos_iff.mpr hv))) hl

/-- Symmetry of the pointwise tensor, including real nonintegral exponents. -/
theorem linearizedAction_symmetric (p γ : ℝ) (a v w : E) :
    ⟪v, linearizedAction p γ a w⟫_ℝ =
      ⟪w, linearizedAction p γ a v⟫_ℝ := by
  simp only [linearizedAction, inner_smul_right, inner_add_right]
  rw [real_inner_comm v w, real_inner_comm v a, real_inner_comm w a]
  ring

end WeightedCalderon
