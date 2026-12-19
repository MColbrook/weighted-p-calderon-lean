module

public import SmoothVectorInputs

/-! # Exact vector linearity and actual convex-path norm control -/

@[expose] public section

namespace WeightedCalderon.Nonlinear

open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev ContDiff Distributions

noncomputable section

variable {n l : ℕ}

theorem smoothVectorValue_add (f g : Fin l → CompactScalar n) :
    smoothVectorValue (f + g) = smoothVectorValue f + smoothVectorValue g := by
  funext x
  apply PiLp.ext
  intro i
  rfl

theorem smoothVectorValue_smul (c : ℝ) (f : Fin l → CompactScalar n) :
    smoothVectorValue (c • f) = c • smoothVectorValue f := by
  funext x
  apply PiLp.ext
  intro i
  rfl

def smoothVectorValueLinear :
    (Fin l → CompactScalar n) →ₗ[ℝ] (ℝ^n → ℝ^l) where
  toFun := smoothVectorValue
  map_add' := smoothVectorValue_add
  map_smul' := smoothVectorValue_smul

theorem smoothVectorSobolev_add (m : ℕ) (f g : Fin l → CompactScalar n) :
    smoothVectorSobolev m (f + g) = smoothVectorSobolev m f + smoothVectorSobolev m g := by
  apply PiLp.ext
  intro i
  exact globalTestFunctionToWkpOn_add (n := n) (k := m) (p := (2 : ℝ≥0∞)) (Ω := univ) (f i) (g i)

theorem smoothVectorSobolev_smul (m : ℕ) (c : ℝ) (f : Fin l → CompactScalar n) :
    smoothVectorSobolev m (c • f) = c • smoothVectorSobolev m f := by
  apply PiLp.ext
  intro i
  exact globalTestFunctionToWkpOn_smul (n := n) (k := m) (p := (2 : ℝ≥0∞)) (Ω := univ) c (f i)

def smoothVectorSobolevLinear (m : ℕ) :
    (Fin l → CompactScalar n) →ₗ[ℝ]
      WithLp (2 : ℝ≥0∞) (Fin l → WkpSpaceOn n m 2 univ) where
  toFun := smoothVectorSobolev m
  map_add' := smoothVectorSobolev_add m
  map_smul' := smoothVectorSobolev_smul m

theorem smoothVectorSobolevNorm_affine_le
    (m : ℕ) (f g : Fin l → CompactScalar n) (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    smoothVectorSobolevNorm m ((1 - t) • g + t • f) ≤
      smoothVectorSobolevNorm m f + smoothVectorSobolevNorm m g := by
  change ‖smoothVectorSobolevLinear m ((1 - t) • g + t • f)‖ ≤
    ‖smoothVectorSobolevLinear m f‖ + ‖smoothVectorSobolevLinear m g‖
  rw [map_add, map_smul, map_smul]
  have hn := norm_add_le ((1 - t) • smoothVectorSobolevLinear m g)
    (t • smoothVectorSobolevLinear m f)
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht,
    abs_of_nonneg (sub_nonneg.mpr ht1)] at hn
  exact hn.trans (by
    nlinarith [mul_nonneg ht (norm_nonneg (smoothVectorSobolevLinear m g)),
      mul_nonneg (sub_nonneg.mpr ht1) (norm_nonneg (smoothVectorSobolevLinear m f))])

theorem smoothVectorValue_lpNorm_affine_le
    (f g : Fin l → CompactScalar n) (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    lpNorm (smoothVectorValue ((1 - t) • g + t • f)) ∞ volume ≤
      lpNorm (smoothVectorValue f) ∞ volume + lpNorm (smoothVectorValue g) ∞ volume := by
  rw [smoothVectorValue_add, smoothVectorValue_smul, smoothVectorValue_smul]
  have hm := (smoothVectorValue_memLp g ∞).const_smul (1 - t)
  have hn := lpNorm_add_le hm (g := t • smoothVectorValue f) (by simp)
  simp only [lpNorm_const_smul, coe_nnnorm, Real.norm_eq_abs, abs_of_nonneg ht,
    abs_of_nonneg (sub_nonneg.mpr ht1)] at hn
  exact hn.trans (by
    nlinarith [mul_nonneg ht (lpNorm_nonneg (f := smoothVectorValue g) (p := ∞) (μ := volume)),
      mul_nonneg (sub_nonneg.mpr ht1) (lpNorm_nonneg (f := smoothVectorValue f) (p := ∞) (μ := volume))])


end

end WeightedCalderon.Nonlinear
