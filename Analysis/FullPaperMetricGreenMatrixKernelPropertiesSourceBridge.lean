module
public import FullPaperSmoothMatrixKernelPropertiesSourceBridge
public import production_contract_full.LocalGreenGaugeVocabulary
/-! Full pure matrix LF properties for the SAME metric Green germ.
The exact density identity converts genuine compact column tests; the
attributed compact matrix forcing and Fubini bridge give BOTH joint laws.
No matrix point/joint equation or inverse certificate is an input.
Codex AI; metric divergence identity from pinned OpenAICalderon
CalderonN.MetricDivergence (BSD-3), and Mathlib LF integrability. -/
@[expose] public noncomputable section
namespace PalomarPaper
open Set MeasureTheory TopologicalSpace
open WeightedCalderon.DistributionRegularity
open scoped ENNReal ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem matrixKernelProperties_of_metric_greenGerm {m : ℕ}
    (T : Opens (Space (m+1))) (g : MatrixField (m+1))
    (hg : SmoothPositiveMatrix (T : Set (Space (m+1))) g)
    (H : Space (m+1)×Space (m+1)→ℝ)
    (hGerm : GreenGerm (T : Set (Space (m+1))) g H)
    (hJoint : LocallyIntegrableOn H
      ((T : Set (Space (m+1)))×ˢ(T : Set (Space (m+1)))) volume) :
    MatrixKernelProperties T (metricConductivity g) H
      (kernelDistribution T H) := by
  have hgN : CalderonN.SmoothMetric (T : Set (Space (m+1))) g := hg
  have hA : ∀ i j,ContDiffOn ℝ ∞
      (fun x => metricConductivity g x i j) (T : Set (Space (m+1))) :=
    fun i j => CalderonN.contDiffOn_divergenceCoeff hgN i j
  apply matrixKernelProperties_of_smooth_columns T (metricConductivity g) hA
    H hGerm.1 hJoint
  · intro x hx y hy
    by_cases hxy : x=y
    · subst y
      rfl
    · exact hGerm.2.1 (x,y) ⟨hx,hy,hxy⟩
  · intro y hy
    exact (hGerm.2.2 y hy).1
  · intro y hy phi
    let F := nativeLocalMatrixOperatorCLM (Nat.succ_pos m) T
      (fun i j z => metricConductivity g z i j) hA phi
    have hF (x : Space (m+1)) :
        F x= -matrixOperator (metricConductivity g) phi x := by
      dsimp only [F]
      rw [nativeLocalMatrixOperatorCLM_apply]
      rfl
    have hi0 : Integrable (fun x => H (x,y)*F x) volume := by
      convert F.integrable_smul (hGerm.2.2 y hy).1 using 1
      funext x
      simp only [smul_eq_mul,mul_comm]
    refine ⟨?_,?_⟩
    · simpa only [hF] using! hi0.restrict (s := (T : Set (Space (m+1))))
    · calc
        (∫ x,H (x,y)*(-matrixOperator (metricConductivity g) phi x)
          ∂domainMeasure T) =
            ∫ x in (T : Set (Space (m+1))),
              H (x,y)*(-coordinateMetricLaplace g phi x)*metricDensity g x := by
          apply setIntegral_congr_fun T.isOpen.measurableSet
          intro x hx
          have hd := CalderonN.chartVolume_mul_laplace_eq_divergence
            T.isOpen hgN phi.contDiff.contDiffOn hx
          change metricDensity g x*coordinateMetricLaplace g phi x =
            matrixOperator (metricConductivity g) phi x at hd
          change H (x,y)*(-matrixOperator (metricConductivity g) phi x) =
            H (x,y)*(-coordinateMetricLaplace g phi x)*metricDensity g x
          rw [←hd]
          ring
        _ = phi y :=
          (hGerm.2.2 y hy).2 phi phi.contDiff phi.hasCompactSupport phi.tsupport_subset

end PalomarPaper
end
