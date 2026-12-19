module
public import NativeNormalShearPositivity
public import CompactPositiveMatrixEllipticity
import Mathlib.Tactic

/-! Actual positive frozen shear coefficients have CONSTRUCTED quantitative
ellipticity and entry bounds. The normalizing shear is chosen from the original
SPD matrix, with both mixed blocks cancelled and positivity preserved.
The genuine compact unit-sphere extrema theorem already proved in this project
is reused, together with attributed Mathlib matrix forms and TauCeti inequalities.
Codex AI. Constants are frozen-matrix constants; no uniform boundary-family
or PDE regularity conclusion is asserted by this leaf.
-/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Metric SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.DistributionRegularity
open scoped ENNReal Sobolev Matrix.Norms.Elementwise
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance : Fact (0 < m+1) := ⟨by omega⟩

theorem exists_actual_native_frozen_shear_ellipticity
    (v : EuclideanSpace ℝ (Fin m)) (B : Matrix (Fin (m+1)) (Fin (m+1)) ℝ)
    (hB : B.PosDef) :
    ∃ α Λ : ℝ, 0 < α ∧ 0 ≤ Λ ∧
      (∀ i j, ‖nativeNormalShearCongruence v B i j‖ ≤ Λ) ∧
      ∀ ξ : Fin (m+1) → ℝ,
        α * ∑ i, ξ i * ξ i ≤
          ∑ i, ∑ j, nativeNormalShearCongruence v B i j * ξ j * ξ i := by
  let C : Matrix (Fin (m+1)) (Fin (m+1)) ℝ := nativeNormalShearCongruence v B
  obtain ⟨α,Λ,he⟩ := exists_uniformlyEllipticOn_of_compact_posDef
    ({0} : Set (EuclideanSpace ℝ (Fin (m+1)))) isCompact_singleton
    (fun _ => C) continuous_const.continuousOn
    (fun _ _ => nativeNormalShearCongruence_posDef v B hB)
  have hz : (0 : EuclideanSpace ℝ (Fin (m+1))) ∈ ({0} : Set _) := mem_singleton 0
  refine ⟨α,Λ,he.pos,he.upper_nonneg,?_,?_⟩
  · intro i j
    have h := he.upper_bound hz (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
    simpa [C,dotProduct,Matrix.mulVec] using h
  · intro ξ
    have h := he.lower_bound hz (WithLp.toLp 2 ξ)
    have hnorm : ‖(WithLp.toLp 2 ξ : EuclideanSpace ℝ (Fin (m+1)))‖^2 =
        ∑ i, ξ i * ξ i := by
      simpa only [PiLp.toLp_apply,pow_two] using
        EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 ξ : EuclideanSpace ℝ (Fin (m+1)))
    have hquad : C.toQuadraticForm' (WithLp.toLp 2 ξ) =
        ∑ i, ∑ j, C i j * ξ j * ξ i := by
      simp only [Matrix.toQuadraticForm',LinearMap.BilinMap.toQuadraticMap_apply,
        Matrix.toLinearMap₂'_apply',dotProduct,Matrix.mulVec,PiLp.toLp_apply,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hnorm,hquad] at h
    exact h

theorem exists_actual_normalized_native_frozen_elliptic_matrix
    (B : Matrix (Fin (m+1)) (Fin (m+1)) ℝ) (hB : B.PosDef) :
    ∃ (v : EuclideanSpace ℝ (Fin m)) (α Λ : ℝ),
      0 < α ∧ 0 ≤ Λ ∧
      (∀ i : Fin m,
        nativeNormalShearCongruence v B i.castSucc (Fin.last m) = 0 ∧
        nativeNormalShearCongruence v B (Fin.last m) i.castSucc = 0) ∧
      (∀ i j, ‖nativeNormalShearCongruence v B i j‖ ≤ Λ) ∧
      ∀ ξ : Fin (m+1) → ℝ,
        α * ∑ i, ξ i * ξ i ≤
          ∑ i, ∑ j, nativeNormalShearCongruence v B i j * ξ j * ξ i := by
  have hSym (i j : Fin (m+1)) : B i j = B j i := by
    have hs := hB.isHermitian
    change B.conjTranspose = B at hs
    have h := congrArg (fun M : Matrix (Fin (m+1)) (Fin (m+1)) ℝ => M i j) hs
    simpa only [Matrix.conjTranspose_apply,star_trivial] using h.symm
  have hnn : 0 < B (Fin.last m) (Fin.last m) := by
    have h := hB.dotProduct_mulVec_pos
      (x := Pi.single (Fin.last m) (1 : ℝ)) (by simp)
    simpa [dotProduct,Matrix.mulVec,Pi.single_apply] using h
  obtain ⟨v,hcross,_⟩ := exists_actual_native_frozen_cross_normalization B hSym hnn.ne'
  obtain ⟨α,Λ,hα,hΛ,hBound,hEll⟩ := exists_actual_native_frozen_shear_ellipticity v B hB
  exact ⟨v,α,Λ,hα,hΛ,hcross,hBound,hEll⟩

end WeightedCalderon.CriticalRegularity
