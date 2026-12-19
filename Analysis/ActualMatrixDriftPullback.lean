module
public import ActualMatrixInverseMetricDrift
public import PhysicalCollarEnergyCovariance
public import PhysicalChartLaplacianCovariance
/-! Exact local pullback of the explicitly computed matrix drift.
The normal metric is A^{-1}; the additional first-order field is transported
by the actual inverse chart derivative. The result is a genuine identity for
the original conductivity divergence operator in EVERY dimension.
Codex AI; pinned metric Laplacian covariance and actual derivative chain
rules are reused with attribution. No coordinate-PDE certificate is supplied. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set Filter CalderonN CalderonN.Elliptic
open WeightedCalderon.GreenSource
open scoped ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ} [NeZero n]

def pullbackFirstOrderField
    (E : OpenPartialHomeomorph (X n) (X n)) (b : X n → I n → ℝ)
    (z : X n) (k : I n) : ℝ :=
  ∑ j : I n,b (E z) j*coordinateJacobian E.symm (E z) k j

theorem pullbackFirstOrderField_contDiff
    (E : OpenPartialHomeomorph (X n) (X n))
    (hE : ContDiff ℝ ∞ E) (hEi : ContDiff ℝ ∞ E.symm)
    (b : X n → I n → ℝ) (hb : ∀ j,ContDiff ℝ ∞ (fun x => b x j)) (k : I n) :
    ContDiff ℝ ∞ (fun z => pullbackFirstOrderField E b z k) := by
  apply ContDiff.sum
  intro j _
  apply ((hb j).comp hE).mul
  have hJ : ContDiff ℝ ∞ (fun y => coordinateJacobian E.symm y k j) := by
    unfold coordinateJacobian
    exact (EuclideanSpace.proj k).contDiff.comp
      ((hEi.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)
  exact hJ.comp hE

theorem actual_first_order_field_pullback
    (E : OpenPartialHomeomorph (X n) (X n))
    (hE : ContDiff ℝ ∞ E) (hEi : ContDiff ℝ ∞ E.symm)
    (b : X n → I n → ℝ) (f : X n → ℝ) (hf : ContDiff ℝ ∞ f)
    {z : X n} (hz : z∈E.source) :
    (∑ j : I n,b (E z) j*coordDeriv j f (E z))=
      ∑ k : I n,pullbackFirstOrderField E b z k*coordDeriv k (f ∘ E) z := by
  have hGerm : (f ∘ E) ∘ E.symm=ᶠ[𝓝 (E z)] f :=
    Filter.mem_of_superset (E.open_target.mem_nhds (E.map_source hz))
      (fun y hy => congrArg f (E.right_inv hy))
  have hGrad := coordinate_gradient_comp_of_differentiableAt E.symm (f ∘ E) (E z)
    ((hEi.differentiable (by simp)) (E z))
    ((hf.comp hE).differentiable (by simp) (E.symm (E z)))
  have hD (j : I n) : coordDeriv j f (E z)=
      ∑ k : I n,coordinateJacobian E.symm (E z) k j*coordDeriv k (f ∘ E) z := by
    have hRow := congrFun hGrad j
    have hEq : coordDeriv j ((f ∘ E) ∘ E.symm) (E z)=coordDeriv j f (E z) :=
      congrArg (fun D : X n →L[ℝ] ℝ => D (axis j)) hGerm.fderiv_eq
    simpa only [hEq,E.left_inv hz,Matrix.mulVec,Matrix.transpose_apply,dotProduct] using hRow
  simp_rw [hD]
  simp only [pullbackFirstOrderField,Finset.mul_sum,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]

theorem actual_matrix_Lop_pullback_metric_add_drift
    (A : MetricField n) (hA : SmoothMetric univ A)
    (E : OpenPartialHomeomorph (X n) (X n))
    (hE : ContDiff ℝ ∞ E) (hEi : ContDiff ℝ ∞ E.symm)
    (f : X n → ℝ) (hf : ContDiff ℝ ∞ f) {z : X n} (hz : z∈E.source) :
    Lop (fun i j x => A x i j) f (E z)=
      laplace (pullbackMetric (matrixPrincipalMetric A) E) (f ∘ E) z+
        ∑ k : I n,pullbackFirstOrderField E (matrixMetricExtraDrift A) z k*
          coordDeriv k (f ∘ E) z := by
  rw [actual_matrix_Lop_eq_metric_laplace_add_drift A hA f hf (E z)]
  have hCov := physical_laplace_pullback_local_chart E hE.contDiffOn hEi.contDiffOn
    (matrixPrincipalMetric A)
    ⟨fun i j => ((matrixPrincipalMetric_smooth A hA).1 i j).mono (subset_univ _),
      fun x _ => (matrixPrincipalMetric_smooth A hA).2 x (mem_univ _)⟩
    f hf.contDiffOn hz
  rw [hCov,actual_first_order_field_pullback E hE hEi (matrixMetricExtraDrift A) f hf hz]

end WeightedCalderon.DistributionRegularity
