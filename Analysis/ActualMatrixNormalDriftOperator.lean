module
public import ActualMatrixDriftPullback
public import SourceNormalChartInsideOpen
public import NativeNormalDriftParametricLayers
/-! Genuine source normal chart and the exact normal-form conductivity drift
in EVERY dimension n>=2. The inverse-principal metric A^{-1}, true smooth
total forward/inverse chart, principal normal block, and additional drift
are constructed. The literal original conductivity operator is identified,
so the arbitrary-drift layers apply without a desired PDE/symbol premise.
Codex AI; attributed genuine normal geometry and coordinate calculus reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set CalderonN CalderonPatch CalderonPatch.BoundaryLayer
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance : NeZero (m+1) := ⟨by omega⟩

def matrixChartFirstCoefficient
    (A : MetricField (m+1)) (E : OpenPartialHomeomorph (X (m+1)) (X (m+1)))
    (z : X (m+1)) (i : I (m+1)) : ℝ :=
  laplaceFirstCoeff (pullbackMetric (matrixPrincipalMetric A) E) z i+
    pullbackFirstOrderField E (matrixMetricExtraDrift A) z i

theorem matrixChartFirstCoefficient_contDiffOn
    (A : MetricField (m+1)) (hA : SmoothMetric univ A)
    (E : OpenPartialHomeomorph (X (m+1)) (X (m+1)))
    (hE : ContDiff ℝ ∞ E) (hEi : ContDiff ℝ ∞ E.symm)
    (hG : SmoothMetric E.source (pullbackMetric (matrixPrincipalMetric A) E))
    (i : I (m+1)) :
    ContDiffOn ℝ ∞ (fun z => matrixChartFirstCoefficient A E z i) E.source := by
  exact (contDiffOn_laplaceFirstCoeff E.open_source hG i).add
    (pullbackFirstOrderField_contDiff E hE hEi (matrixMetricExtraDrift A)
      (matrixMetricExtraDrift_contDiff A hA) i).contDiffOn

theorem actual_matrix_Lop_chart_principal_and_drift
    (A : MetricField (m+1)) (hA : SmoothMetric univ A)
    (E : OpenPartialHomeomorph (X (m+1)) (X (m+1)))
    (hE : ContDiff ℝ ∞ E) (hEi : ContDiff ℝ ∞ E.symm)
    (f : X (m+1) → ℝ) (hf : ContDiff ℝ ∞ f) {z : X (m+1)} (hz : z∈E.source) :
    CalderonN.Elliptic.Lop (fun i j x => A x i j) f (E z)=
      (∑ i : I (m+1),∑ j : I (m+1),
        (pullbackMetric (matrixPrincipalMetric A) E z)⁻¹ i j*
          coordDeriv i (coordDeriv j (f ∘ E)) z)+
      ∑ i : I (m+1),matrixChartFirstCoefficient A E z i*coordDeriv i (f ∘ E) z := by
  rw [actual_matrix_Lop_pullback_metric_add_drift A hA E hE hEi f hf hz]
  rw [←coordinateElliptic_eq_laplace]
  simp only [coordinateElliptic,Pi.add_apply,Finset.sum_apply,Pi.mul_apply,
    CalderonN.chartDerivativeWord,List.foldr_cons,List.foldr_nil,
    matrixChartFirstCoefficient,add_mul,Finset.sum_add_distrib]
  ring

theorem exists_actual_matrix_source_normal_chart_operator
    (D : SmoothBoundedDomain (m+1))
    (A : MetricField (m+1)) (hA : SmoothMetric univ A)
    (P : X (m+1)) (hP : P∈frontier (D.carrier : Set (X (m+1))))
    (O : Set (X (m+1))) (hO : IsOpen O) (hPO : P∈O) :
    ∃ (E : OpenPartialHomeomorph (X (m+1)) (X (m+1))) (q : X (m+1))
      (hE : ContDiff ℝ ∞ E) (hEi : ContDiff ℝ ∞ E.symm)
      (hG : SmoothMetric E.source (pullbackMetric (matrixPrincipalMetric A) E)),
      q∈E.source ∧ E q=P ∧ P∈E.target ∧ E.target⊆O ∧ q 0=0 ∧
      Bornology.IsBounded E.source ∧ Bornology.IsBounded E.target ∧
      (∀ z∈E.source,E z∈(D.carrier : Set (X (m+1))) ↔ 0<z 0) ∧
      HasNormalMetricBlock 0 (pullbackMetric (matrixPrincipalMetric A) E) E.source ∧
      (∀ i : I (m+1),ContDiffOn ℝ ∞ (fun z => matrixChartFirstCoefficient A E z i) E.source) ∧
      ∀ (f : X (m+1) → ℝ),ContDiff ℝ ∞ f → ∀ z∈E.source,
        CalderonN.Elliptic.Lop (fun i j x => A x i j) f (E z)=
          (∑ i : I (m+1),∑ j : I (m+1),
            (pullbackMetric (matrixPrincipalMetric A) E z)⁻¹ i j*
              coordDeriv i (coordDeriv j (f ∘ E)) z)+
          ∑ i : I (m+1),matrixChartFirstCoefficient A E z i*coordDeriv i (f ∘ E) z := by
  obtain ⟨E,q,hq,hEP,hPT,hEO,hq0,hBs,hBt,hE,hEi,hSide,hG,hNorm⟩ :=
    exists_source_smooth_total_first_normal_chart_inside_open D
      (matrixPrincipalMetric A) (matrixPrincipalMetric_smooth A hA) P hP O hO hPO
  exact ⟨E,q,hE,hEi,hG,hq,hEP,hPT,hEO,hq0,hBs,hBt,hSide,hNorm,
    matrixChartFirstCoefficient_contDiffOn A hA E hE hEi hG,
    fun f hf z hz => actual_matrix_Lop_chart_principal_and_drift A hA E hE hEi f hf hz⟩

end WeightedCalderon.DistributionRegularity
