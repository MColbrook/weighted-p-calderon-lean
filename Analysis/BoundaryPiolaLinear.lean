module

public import BoundaryChartDerivative
public import GaugeCoordinates
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! A true boundary Piola row identity. A genuine derivative that fixes the
kernel of the actual boundary covector has rank-one deviation from Id.
The matrix determinant lemma derives its determinant from the true normal
derivative. Invertibility and one-sided interior preservation make that
derivative positive. The resulting exact covector identity retains the
absolute determinant in conductivity conormal pushforward. No conormal
covariance or positive orientation certificate is assumed.
Author: Codex AI. Reuse: pinned Mathlib's proved
matrix determinant lemma and the attributed coordinate matrix calculus. -/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace WeightedCalderon.ConductivityMetric

open WeightedCalderon.WeakProblem
open scoped InnerProductSpace Matrix

variable {n : ℕ} [NeZero n]

set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

 theorem fixed_hyperplane_decomposition (D : Space n →L[ℝ] Space n)
    (ell : Space n →L[ℝ] ℝ) (v : Space n) (hv : ell v = 1)
    (htangent : ∀ z : Space n, ell z = 0 → D z = z) (x : Space n) :
    D x = x + (ell x) • (D v - v) := by
  have hx : ell (x - (ell x) • v) = 0 := by
    simp only [map_sub,map_smul,hv,smul_eq_mul,mul_one,sub_self]
  calc
    _ = D (x - (ell x) • v) + (ell x) • D v := by
      rw [← map_smul,← map_add,sub_add_cancel]
    _ = (x - (ell x) • v) + (ell x) • D v := by rw [htangent _ hx]
    _ = _ := by rw [smul_sub]; abel

 theorem linear_functional_axis_sum (ell : Space n →L[ℝ] ℝ) (x : Space n) :
    (∑ j : Fin n, ell (CalderonN.axis j) * x j) = ell x := by
  have hx : (∑ j : Fin n, (x j) • CalderonN.axis j) = x :=
    CalderonN.vector_eq_sum_axis x
  have he := congrArg ell hx
  simpa only [map_sum,map_smul,smul_eq_mul,mul_comm] using he

 theorem det_eq_normal_of_fixed_hyperplane (D : Space n →L[ℝ] Space n)
    (ell : Space n →L[ℝ] ℝ) (v : Space n) (hv : ell v = 1)
    (htangent : ∀ z : Space n, ell z = 0 → D z = z) :
    (CalderonN.coordinateMatrix D).det = ell (D v) := by
  let d : Space n := D v - v
  have hM : CalderonN.coordinateMatrix D = 1 +
      Matrix.replicateCol Unit (fun j : Fin n ↦ d j) *
        Matrix.replicateRow Unit (fun j : Fin n ↦ ell (CalderonN.axis j)) := by
    ext i j
    rw [CalderonN.coordinateMatrix_apply,fixed_hyperplane_decomposition D ell v hv htangent]
    simp [d,CalderonN.axis,PiLp.single_apply,Matrix.mul_apply,Matrix.one_apply,mul_comm]
  rw [hM,Matrix.det_one_add_replicateCol_mul_replicateRow]
  change 1 + (∑ j : Fin n, ell (CalderonN.axis j) * d j) = ell (D v)
  rw [linear_functional_axis_sum]
  simp only [d,map_sub,hv]
  ring

 theorem boundary_covector_piola (D : Space n →L[ℝ] Space n)
    (ell : Space n →L[ℝ] ℝ) (v : Space n) (hv : ell v = 1)
    (htangent : ∀ z : Space n, ell z = 0 → D z = z)
    (hinward : 0 ≤ ell (D v)) (hdet : (CalderonN.coordinateMatrix D).det ≠ 0) :
    0 < (CalderonN.coordinateMatrix D).det ∧
      ∀ x : Space n, ell (D x) = |(CalderonN.coordinateMatrix D).det| * ell x := by
  have hd := det_eq_normal_of_fixed_hyperplane D ell v hv htangent
  have hp : 0 < (CalderonN.coordinateMatrix D).det :=
    lt_of_le_of_ne (hd.symm ▸ hinward) (Ne.symm hdet)
  refine ⟨hp,fun x ↦ ?_⟩
  rw [abs_of_pos hp,hd,fixed_hyperplane_decomposition D ell v hv htangent,map_add,map_smul,
    smul_eq_mul,map_sub,hv]
  ring

end WeightedCalderon.ConductivityMetric
