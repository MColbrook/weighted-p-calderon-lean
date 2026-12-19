module
public import ActualMatrixNormalDriftOperator
public import PhysicalComplexTrialComponents
/-! Exact readout of the original matrix operator for a genuinely matching
local trial. No determinant-power dimension restriction or PDE certificate.
Codex AI; the pinned local differential congruence rules are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set Filter CalderonN CalderonN.Elliptic
open WeightedCalderon.GreenSource
open scoped ContDiff Topology Distributions
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ} [NeZero n]

theorem actual_matrix_Lop_chart_of_eqOn
    (A : MetricField n) (hA : SmoothMetric univ A)
    (E : OpenPartialHomeomorph (X n) (X n))
    (hE : ContDiff ℝ ∞ E) (hEi : ContDiff ℝ ∞ E.symm)
    (f v : X n → ℝ) (hf : ContDiff ℝ ∞ f)
    (hRead : EqOn (f ∘ E) v E.source)
    {z : X n} (hz : z∈E.source) :
    Lop (fun i j x => A x i j) f (E z)=
      laplace (pullbackMetric (matrixPrincipalMetric A) E) v z+
        ∑ k : I n,pullbackFirstOrderField E (matrixMetricExtraDrift A) z k*
          coordDeriv k v z := by
  rw [actual_matrix_Lop_pullback_metric_add_drift A hA E hE hEi f hf hz]
  have hL : laplace (pullbackMetric (matrixPrincipalMetric A) E) (f ∘ E) z=
      laplace (pullbackMetric (matrixPrincipalMetric A) E) v z :=
    laplace_congrOn E.open_source (fun _ _ => rfl) hRead hz
  have hD (i : I n) : coordDeriv i (f ∘ E) z=coordDeriv i v z := by
    exact congrArg (fun D : X n →L[ℝ] ℝ => D (axis i))
      (hRead.eventuallyEq_of_mem (E.open_source.mem_nhds hz)).fderiv_eq
  rw [hL]
  simp_rw [hD]

theorem physicalComplexTrialComponent_matrix_chart
    (A : MetricField n) (hA : SmoothMetric univ A)
    (E : OpenPartialHomeomorph (X n) (X n))
    (hE : ContDiff ℝ ∞ E) (hEi : ContDiff ℝ ∞ E.symm)
    (φ : 𝓓((⊤ : TopologicalSpace.Opens (X n)),ℂ)) (V : X n → ℂ)
    (hRead : EqOn (φ.toFun ∘ E) V E.source)
    (L : ℂ →L[ℝ] ℝ) {z : X n} (hz : z∈E.source) :
    Lop (fun i j x => A x i j) (physicalComplexTrialComponent φ L).toFun (E z)=
      laplace (pullbackMetric (matrixPrincipalMetric A) E) (L ∘ V) z+
        ∑ k : I n,pullbackFirstOrderField E (matrixMetricExtraDrift A) z k*
          coordDeriv k (L ∘ V) z := by
  apply actual_matrix_Lop_chart_of_eqOn A hA E hE hEi
    (physicalComplexTrialComponent φ L).toFun (L ∘ V)
    (physicalComplexTrialComponent φ L).contDiff ?_ hz
  intro x hx
  exact congrArg L (hRead hx)

end WeightedCalderon.DistributionRegularity
