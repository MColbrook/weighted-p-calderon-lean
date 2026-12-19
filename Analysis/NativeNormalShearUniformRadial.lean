module
public import NativeNormalShearRadialGeometry
import Mathlib.Tactic

/-! One genuine transformed radial constant for ALL native coefficient entries
and forcing components. It is chosen from the actual finite shear matrix before
every field, boundary centre and radius. All estimates use the actual smaller
half-ball; no transformed Holder bound is supplied.
Mathlib finite nonnegative sums and the actual pointwise shear formula are reused.
Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Metric SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.Trace.HalfSpace
open scoped ENNReal NNReal Sobolev
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance : Fact (0 < m+1) := ⟨by omega⟩

theorem nativeShearCoefficientWeight_nonneg
    (v : EuclideanSpace ℝ (Fin m)) (i j : Fin (m+1)) :
    0 ≤ nativeShearCoefficientWeight v i j :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem nativeShearCoefficientWeight_le_total
    (v : EuclideanSpace ℝ (Fin m)) (i j : Fin (m+1)) :
    nativeShearCoefficientWeight v i j ≤
      ∑ k : Fin (m+1), ∑ l : Fin (m+1), nativeShearCoefficientWeight v k l := by
  have h1 : nativeShearCoefficientWeight v i j ≤
      ∑ l : Fin (m+1), nativeShearCoefficientWeight v i l :=
    Finset.single_le_sum (fun l _ => nativeShearCoefficientWeight_nonneg v i l)
      (Finset.mem_univ j)
  have h2 : (∑ l : Fin (m+1), nativeShearCoefficientWeight v i l) ≤
      ∑ k : Fin (m+1), ∑ l : Fin (m+1), nativeShearCoefficientWeight v k l :=
    Finset.single_le_sum
      (fun k _ => Finset.sum_nonneg fun l _ => nativeShearCoefficientWeight_nonneg v k l)
      (Finset.mem_univ i)
  exact h1.trans h2

def nativeNormalShearRadialConstant
    (v : EuclideanSpace ℝ (Fin m)) (K a : ℝ≥0) : ℝ≥0 :=
  ⟨(∑ k : Fin (m+1), ∑ l : Fin (m+1), nativeShearCoefficientWeight v k l) *
      (K : ℝ) * nativeNormalShearRadiusFactor v ^ (a : ℝ),
    mul_nonneg
      (mul_nonneg (Finset.sum_nonneg fun k _ =>
        Finset.sum_nonneg fun l _ => nativeShearCoefficientWeight_nonneg v k l)
        K.coe_nonneg)
      (Real.rpow_nonneg (nativeNormalShearRadiusFactor_pos v).le _)⟩

theorem nativeNormalShearPointCoefficients_radial
    (v : EuclideanSpace ℝ (Fin m)) (K a : ℝ≥0)
    (z : EuclideanSpace ℝ (Fin m)) {R : ℝ} (hR : 0 < R)
    (A : Fin (m+1) → Fin (m+1) → EuclideanSpace ℝ (Fin (m+1)) → ℝ)
    (hA : ∀ i j, ∀ y ∈
      {y : EuclideanSpace ℝ (Fin (m+1)) | 0 ≤ y (Fin.last m)} ∩
        ball (joinTangentialNormal (z,0)) R,
      ‖A i j y - A i j (joinTangentialNormal (z,0))‖ ≤
        (K : ℝ) * dist y (joinTangentialNormal (z,0)) ^ (a : ℝ))
    (i j : Fin (m+1)) :
    ∀ x ∈ {y : EuclideanSpace ℝ (Fin (m+1)) | 0 ≤ y (Fin.last m)} ∩
      ball (joinTangentialNormal (z,0)) (R/nativeNormalShearRadiusFactor v),
      ‖nativeNormalShearPointCoefficients v A i j x -
        nativeNormalShearPointCoefficients v A i j (joinTangentialNormal (z,0))‖ ≤
      (nativeNormalShearRadialConstant v K a : ℝ) *
        dist x (joinTangentialNormal (z,0)) ^ (a : ℝ) := by
  intro x hx
  have hh := nativeNormalShearPointCoefficients_radial_weighted v z hR A K a hA i j x hx
  change _ ≤
    ((∑ k : Fin (m+1), ∑ l : Fin (m+1), nativeShearCoefficientWeight v k l) *
      (K : ℝ) * nativeNormalShearRadiusFactor v ^ (a : ℝ)) *
        dist x (joinTangentialNormal (z,0)) ^ (a : ℝ)
  apply hh.trans
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (nativeShearCoefficientWeight_le_total v i j) K.coe_nonneg)
      (Real.rpow_nonneg (nativeNormalShearRadiusFactor_pos v).le _))
    (Real.rpow_nonneg dist_nonneg _)

theorem nativeNormalShearPointForcing_eq_normal_column
    (v : EuclideanSpace ℝ (Fin m))
    (f : Fin (m+1) → EuclideanSpace ℝ (Fin (m+1)) → ℝ)
    (i : Fin (m+1)) (x : EuclideanSpace ℝ (Fin (m+1))) :
    nativeNormalShearPointCoefficients v (fun k _ => f k) i (Fin.last m) x =
      nativeNormalShearPointForcing v f i x := by
  simp [nativeNormalShearPointCoefficients,nativeNormalShearPointForcing,
    nativeNormalShearMatrix_last_row]

theorem nativeNormalShearPointForcing_radial
    (v : EuclideanSpace ℝ (Fin m)) (K a : ℝ≥0)
    (z : EuclideanSpace ℝ (Fin m)) {R : ℝ} (hR : 0 < R)
    (f : Fin (m+1) → EuclideanSpace ℝ (Fin (m+1)) → ℝ)
    (hf : ∀ i, ∀ y ∈
      {y : EuclideanSpace ℝ (Fin (m+1)) | 0 ≤ y (Fin.last m)} ∩
        ball (joinTangentialNormal (z,0)) R,
      ‖f i y - f i (joinTangentialNormal (z,0))‖ ≤
        (K : ℝ) * dist y (joinTangentialNormal (z,0)) ^ (a : ℝ))
    (i : Fin (m+1)) :
    ∀ x ∈ {y : EuclideanSpace ℝ (Fin (m+1)) | 0 ≤ y (Fin.last m)} ∩
      ball (joinTangentialNormal (z,0)) (R/nativeNormalShearRadiusFactor v),
      ‖nativeNormalShearPointForcing v f i x -
        nativeNormalShearPointForcing v f i (joinTangentialNormal (z,0))‖ ≤
      (nativeNormalShearRadialConstant v K a : ℝ) *
        dist x (joinTangentialNormal (z,0)) ^ (a : ℝ) := by
  simpa only [nativeNormalShearPointForcing_eq_normal_column] using
    nativeNormalShearPointCoefficients_radial v K a z hR
      (fun k _ => f k) (fun k _ => hf k) i (Fin.last m)

end WeightedCalderon.CriticalRegularity
