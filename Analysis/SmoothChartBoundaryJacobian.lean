module
public import PhysicalChartSurfaceIntegral
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Smoothness of the actual surface Jacobian in a smooth boundary chart.
The square-root Gram determinant is proved equal to the actual normDet.
Strict positivity comes from the atlas's proved tangential injectivity.
No Jacobian regularity or density certificate is supplied.
New assembly by Codex AI. The Gram determinant
calculation reuses the attributed PDEAtlas Area proof and Mathlib's normDet;
the finite sum/product determinant calculus follows the attributed
CalderonN.MetricCalculus proof. No nonlinear boundary regularity is inferred. -/

@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set SobolevSpace SobolevSpace.Trace.C1
open SobolevSpace.Boundary.Geometry.SurfaceMeasure
open scoped ContDiff InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (m+1)))}
variable [A : Boundary.C1ExtensionAtlas (m+1) Ω]

theorem smooth_chartBoundaryTangentialDerivative (i : Fin A.N)
    (hs : ContDiff ℝ ∞ (fun z => (A.chart i).symm z)) :
    ContDiff ℝ ∞ (chartBoundaryTangentialDerivative (m := m) (Ω := Ω) i) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ (fun z => (A.chart i).symm z)) :=
    hs.fderiv_right (by simp)
  have hc := hd.comp (flatEmbeddingContinuousLinearMap (n := m)).contDiff
  change ContDiff ℝ ∞ (fun y =>
    (fderiv ℝ (fun z => (A.chart i).symm z) (flatEmbedding y)).comp
      (flatEmbeddingContinuousLinearMap (n := m)))
  exact hc.clm_comp contDiff_const

theorem smoothOn_chartBoundaryJacobian (i : Fin A.N)
    (hs : ContDiff ℝ ∞ (fun z => (A.chart i).symm z)) :
    ContDiffOn ℝ ∞ (chartBoundaryJacobian (m := m) (Ω := Ω) i)
      (chartBoundaryParameterDomain (m := m) (Ω := Ω) i) := by
  classical
  let b : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m)) :=
    (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin m))).reindex
      (finCongr finrank_euclideanSpace_fin)
  let D := chartBoundaryTangentialDerivative (m := m) (Ω := Ω) i
  have hD : ContDiff ℝ ∞ D := smooth_chartBoundaryTangentialDerivative i hs
  let g := fun y => Matrix.gram ℝ (fun j : Fin m => (D y).toLinearMap (b j))
  have he (j k : Fin m) : ContDiff ℝ ∞ (fun y => g y j k) := by
    simpa [g, Matrix.gram] using
      (hD.clm_apply contDiff_const).inner ℝ
        (hD.clm_apply contDiff_const : ContDiff ℝ ∞ (fun y => D y (b k)))
  have hdet : ContDiff ℝ ∞ (fun y => (g y).det) := by
    simp_rw [Matrix.det_apply']
    exact ContDiff.sum fun σ _ => contDiff_const.mul
      (contDiff_prod fun j _ => he (σ j) j)
  have hne : ∀ y ∈ chartBoundaryParameterDomain (m := m) (Ω := Ω) i,
      (g y).det ≠ 0 := by
    intro y hy
    rw [show (g y).det = ((D y).toLinearMap.normDet) ^ 2 from
      ((D y).toLinearMap.normDet_sq_eq_det_gram b).symm]
    exact pow_ne_zero 2 (ne_of_gt (chartBoundaryJacobian_pos i hy))
  have hroot := hdet.contDiffOn.sqrt hne
  convert hroot using 1
  funext y
  rw [show (g y).det = ((D y).toLinearMap.normDet) ^ 2 from
    ((D y).toLinearMap.normDet_sq_eq_det_gram b).symm]
  exact (Real.sqrt_sq (D y).toLinearMap.normDet_nonneg).symm

end WeightedCalderon.GreenSource
