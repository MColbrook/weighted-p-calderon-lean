module
public import NativeNormalShearFrozenCross
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic

/-! Positivity of the actual sheared coefficient congruence.
Injectivity of the genuine matrix action is proved from literal native shear
entries; Mathlib's checked positive-definite congruence theorem is then reused.
No transformed ellipticity or invertibility certificate is assumed.
Codex AI; Mathlib matrix proofs (Apache 2.0) attributed.
-/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev Matrix
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance : Fact (0 < m+1) := ⟨by omega⟩

theorem nativeNormalShearMatrix_vecMul_tangent
    (v : EuclideanSpace ℝ (Fin m)) (ξ : Fin (m+1) → ℝ) (j : Fin m) :
    (nativeNormalShearMatrix v).vecMul ξ j.castSucc = ξ j.castSucc := by
  simp [Matrix.vecMul,dotProduct,Fin.sum_univ_castSucc,
    nativeNormalShearMatrix_tangent_block,nativeNormalShearMatrix_last_row]

theorem nativeNormalShearMatrix_vecMul_normal
    (v : EuclideanSpace ℝ (Fin m)) (ξ : Fin (m+1) → ℝ) :
    (nativeNormalShearMatrix v).vecMul ξ (Fin.last m) =
      ξ (Fin.last m) - ∑ i : Fin m, ξ i.castSucc * v i := by
  simp [Matrix.vecMul,dotProduct,Fin.sum_univ_castSucc,
    nativeNormalShearMatrix_normal_column,nativeNormalShearMatrix_last_row,
    Finset.sum_neg_distrib]
  ring

theorem nativeNormalShearMatrix_vecMul_injective
    (v : EuclideanSpace ℝ (Fin m)) :
    Function.Injective (nativeNormalShearMatrix v).vecMul := by
  intro ξ ζ h
  have ht (j : Fin m) : ξ j.castSucc = ζ j.castSucc := by
    have hh := congrFun h j.castSucc
    simpa only [nativeNormalShearMatrix_vecMul_tangent] using hh
  funext j
  refine Fin.lastCases ?_ (fun k => ht k) j
  have hn := congrFun h (Fin.last m)
  simp only [nativeNormalShearMatrix_vecMul_normal] at hn
  have hs : (∑ i : Fin m, ξ i.castSucc * v i) =
      ∑ i : Fin m, ζ i.castSucc * v i :=
    Finset.sum_congr rfl fun i _ => by rw [ht i]
  linarith

theorem nativeNormalShearCongruence_eq_matrix_product
    (v : EuclideanSpace ℝ (Fin m)) (B : Matrix (Fin (m+1)) (Fin (m+1)) ℝ) :
    nativeNormalShearCongruence v B =
      nativeNormalShearMatrix (-v) * B * (nativeNormalShearMatrix (-v))ᴴ := by
  ext i j
  simp only [nativeNormalShearCongruence,Matrix.mul_apply,
    Matrix.conjTranspose_apply,star_trivial,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem nativeNormalShearCongruence_posDef
    (v : EuclideanSpace ℝ (Fin m)) (B : Matrix (Fin (m+1)) (Fin (m+1)) ℝ)
    (hB : B.PosDef) : Matrix.PosDef (nativeNormalShearCongruence v B) := by
  rw [nativeNormalShearCongruence_eq_matrix_product]
  exact hB.mul_mul_conjTranspose_same (nativeNormalShearMatrix_vecMul_injective (-v))

end WeightedCalderon.CriticalRegularity
