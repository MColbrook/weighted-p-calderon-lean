module

public import LocalSobolevScaling
public import SemiclassicalHilbert

/-! Literal square-sum semiclassical norms on arbitrary local Sobolev graphs.
The canonical finite rows are all multi-indices through the displayed order.
Author: Codex AI; Mathlib/PDEAtlas reuse Apache-2.0. -/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace WeightedCalderon.Friedrichs

open MeasureTheory Set
open scoped ENNReal Sobolev
open SobolevSpace SobolevSpace.GraphSpace

variable {n k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}

def localScaledHilbertNorm (h : ℝ) (U : WkpSpaceOn n k 2 Ω) : ℝ :=
  Real.sqrt (∑ d : DerivIndex n k, (h ^ d.toList.length * ‖wkpCoordinateCLM d U‖) ^ 2)

theorem localScaledHilbertNorm_eq_source (h : ℝ) (U : WkpSpaceOn n k 2 Ω) :
    localScaledHilbertNorm h U =
      Real.sqrt (∑ d : DerivIndex n k, h ^ (2 * d.toList.length) * ‖wkpCoordinateCLM d U‖ ^ 2) := by
  unfold localScaledHilbertNorm
  congr 1
  apply Finset.sum_congr rfl
  intro d hd
  simp only [mul_pow, ← pow_mul, Nat.mul_comm]

theorem localScaledHilbertNorm_compare_sum {h : ℝ} (hh : 0 ≤ h) (U : WkpSpaceOn n k 2 Ω) :
    localScaledHilbertNorm h U ≤ scaledGraphSum h U ∧
      scaledGraphSum h U ≤ (Fintype.card (DerivIndex n k) : ℝ) * localScaledHilbertNorm h U := by
  constructor
  · have hs := Finset.sum_sq_le_sq_sum_of_nonneg
      (s := (Finset.univ : Finset (DerivIndex n k)))
      (f := fun d ↦ h ^ d.toList.length * ‖wkpCoordinateCLM d U‖)
      (fun d hd ↦ mul_nonneg (pow_nonneg hh _) (norm_nonneg _))
    exact (Real.sqrt_le_sqrt hs).trans_eq (Real.sqrt_sq (scaledGraphSum_nonneg hh U))
  · have ht (d : DerivIndex n k) : h ^ d.toList.length * ‖wkpCoordinateCLM d U‖ ≤ localScaledHilbertNorm h U := by
      apply Real.le_sqrt_of_sq_le
      exact Finset.single_le_sum (fun e he ↦ sq_nonneg (h ^ e.toList.length * ‖wkpCoordinateCLM e U‖))
        (Finset.mem_univ d)
    calc
      _ ≤ ∑ _d : DerivIndex n k, localScaledHilbertNorm h U := Finset.sum_le_sum fun d hd ↦ ht d
      _ = _ := by simp

theorem localScaledHilbertNorm_univ_eq (h : ℝ) (U : WkpSpaceOn n k 2 univ) :
    localScaledHilbertNorm h U = WeightedCalderon.Semiclassical.scaledHilbertNorm h U := rfl

end WeightedCalderon.Friedrichs
