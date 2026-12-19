module
public import NativeNormalShearFrozenCross
public import Mathlib.Topology.MetricSpace.Holder
import Mathlib.Tactic

/-! Genuine geometry and centrewise coefficient bounds for the actual native
shear. The smaller half-ball and every radial constant follow from the actual
linear map and finite coefficient sums; no transformed Holder certificate is
assumed. Reuses Mathlib operator norms, real powers and finite sums and pinned
PDEAtlas tangential/normal coordinates. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Metric SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.Trace.HalfSpace
open scoped ENNReal NNReal Sobolev
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance : Fact (0 < m+1) := ⟨by omega⟩

private theorem norm_finite_scalar_combination_sub_le
    {ι : Type} [Fintype ι] (c f g : ι → ℝ) (δ : ℝ)
    (h : ∀ i, ‖f i - g i‖ ≤ δ) :
    ‖(∑ i, c i * f i) - ∑ i, c i * g i‖ ≤ (∑ i, ‖c i‖) * δ := by
  have he : (∑ i, c i * f i) - ∑ i, c i * g i =
      ∑ i, c i * (f i - g i) := by
    simp only [mul_sub,Finset.sum_sub_distrib]
  rw [he]
  calc
    _ ≤ ∑ i, ‖c i * (f i - g i)‖ := norm_sum_le _ _
    _ ≤ ∑ i, ‖c i‖ * δ := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (h i) (norm_nonneg _)
    _ = _ := (Finset.sum_mul _ _ _).symm

def nativeNormalShearRadiusFactor (v : EuclideanSpace ℝ (Fin m)) : ℝ :=
  max ‖(nativeNormalPointShear v).toContinuousLinearMap‖ 1

theorem nativeNormalShearRadiusFactor_pos (v : EuclideanSpace ℝ (Fin m)) :
    0 < nativeNormalShearRadiusFactor v :=
  zero_lt_one.trans_le (le_max_right _ _)

theorem nativeNormalPointShear_dist_face_le
    (v z : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin (m+1))) :
    dist (nativeNormalPointShear v x) (joinTangentialNormal (z,0)) ≤
      nativeNormalShearRadiusFactor v * dist x (joinTangentialNormal (z,0)) := by
  let P := joinTangentialNormal (z,0)
  have hfix : nativeNormalPointShear v P = P := nativeNormalPointShear_fixes_face v z
  calc
    _ = ‖(nativeNormalPointShear v).toContinuousLinearMap (x-P)‖ := by
      rw [map_sub]
      change dist (nativeNormalPointShear v x) P =
        ‖nativeNormalPointShear v x - nativeNormalPointShear v P‖
      rw [hfix]
      rfl
    _ ≤ ‖(nativeNormalPointShear v).toContinuousLinearMap‖ * ‖x-P‖ :=
      (nativeNormalPointShear v).toContinuousLinearMap.le_opNorm _
    _ ≤ nativeNormalShearRadiusFactor v * dist x P :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)

theorem nativeNormalPointShear_maps_closed_halfball
    (v z : EuclideanSpace ℝ (Fin m)) {R : ℝ} (hR : 0 < R)
    (x : EuclideanSpace ℝ (Fin (m+1)))
    (hx : x ∈ {y : EuclideanSpace ℝ (Fin (m+1)) | 0 ≤ y (Fin.last m)} ∩
      ball (joinTangentialNormal (z,0)) (R/nativeNormalShearRadiusFactor v)) :
    nativeNormalPointShear v x ∈
      {y : EuclideanSpace ℝ (Fin (m+1)) | 0 ≤ y (Fin.last m)} ∩
        ball (joinTangentialNormal (z,0)) R := by
  refine ⟨?_,?_⟩
  · change 0 ≤ nativeNormalPointShear v x (Fin.last m)
    rw [nativeNormalPointShear_height]
    exact hx.1
  · apply lt_of_le_of_lt (nativeNormalPointShear_dist_face_le v z x)
    have hL := nativeNormalShearRadiusFactor_pos v
    have hh := (lt_div_iff₀ hL).mp (mem_ball.mp hx.2)
    nlinarith only [hh]

def nativeShearCoefficientWeight (v : EuclideanSpace ℝ (Fin m))
    (i j : Fin (m+1)) : ℝ :=
  ∑ k : Fin (m+1), ∑ l : Fin (m+1),
    ‖nativeNormalShearMatrix (-v) i k * nativeNormalShearMatrix (-v) j l‖

theorem nativeNormalShearPointCoefficients_radial_weighted
    (v z : EuclideanSpace ℝ (Fin m)) {R : ℝ} (hR : 0 < R)
    (A : Fin (m+1) → Fin (m+1) → EuclideanSpace ℝ (Fin (m+1)) → ℝ)
    (K a : ℝ≥0)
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
      nativeShearCoefficientWeight v i j * (K : ℝ) *
        nativeNormalShearRadiusFactor v ^ (a : ℝ) *
        dist x (joinTangentialNormal (z,0)) ^ (a : ℝ) := by
  intro x hx
  let P := joinTangentialNormal (z,0)
  have hy := nativeNormalPointShear_maps_closed_halfball v z hR x hx
  have hrad (k l : Fin (m+1)) :
      ‖A k l (nativeNormalPointShear v x) - A k l P‖ ≤
        (K : ℝ) * nativeNormalShearRadiusFactor v ^ (a : ℝ) *
          dist x P ^ (a : ℝ) := by
    calc
      _ ≤ (K : ℝ) * dist (nativeNormalPointShear v x) P ^ (a : ℝ) := hA k l _ hy
      _ ≤ (K : ℝ) * (nativeNormalShearRadiusFactor v * dist x P) ^ (a : ℝ) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow dist_nonneg (nativeNormalPointShear_dist_face_le v z x)
            a.coe_nonneg) K.coe_nonneg
      _ = _ := by
        rw [Real.mul_rpow (nativeNormalShearRadiusFactor_pos v).le dist_nonneg]
        ring
  have hh := norm_finite_scalar_combination_sub_le
    (fun q : Fin (m+1) × Fin (m+1) =>
      nativeNormalShearMatrix (-v) i q.1 * nativeNormalShearMatrix (-v) j q.2)
    (fun q => A q.1 q.2 (nativeNormalPointShear v x))
    (fun q => A q.1 q.2 P)
    ((K : ℝ) * nativeNormalShearRadiusFactor v ^ (a : ℝ) * dist x P ^ (a : ℝ))
    (fun q => hrad q.1 q.2)
  simpa only [nativeNormalShearPointCoefficients,nativeNormalPointShear_fixes_face,
    nativeShearCoefficientWeight,Fintype.sum_prod_type,mul_assoc] using hh

end WeightedCalderon.CriticalRegularity
