module

public import RootFirstVariableMatrixOperator
public import MetricNativeDistributionOperators

/-! The ORIGINAL metric negative-Laplacian in the FIRST variable is a genuine
continuous linear map on native product tests. The exact tensor identity is
proved by actual first-variable derivative and multiplier constructions.
Codex AI, retaining original metric/LF/tensor attribution. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set TopologicalSpace
open scoped ENNReal ContDiff Distributions
open CalderonN CalderonN.Elliptic
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

def nativeFirstVariableMetricNegativeTestCLM
    (hn : 0 < n) (S U : Opens E) (g : MetricField n)
    (hg : SmoothMetric (S : Set E) g) :
    𝓓(nativeProductDomain S U,ℝ) →L[ℝ] 𝓓(nativeProductDomain S U,ℝ) :=
  (firstVariableTestMultiplier hn S U (fun x => (chartVolume g x)⁻¹)
    ((contDiffOn_metric_volume hg).inv (metricDensity_nonzero S g hg))).comp
    (firstVariableMatrixOperatorCLM hn S U
      (fun i j x => divergenceCoeff g x i j) (contDiffOn_divergenceCoeff hg))

theorem nativeFirstVariableMetricNegativeTestCLM_tensor
    (hn : 0 < n) (S U : Opens E) (g : MetricField n)
    (hg : SmoothMetric (S : Set E) g) (φ : 𝓓(S,ℝ)) (f : 𝓓(U,ℝ)) :
    nativeFirstVariableMetricNegativeTestCLM hn S U g hg (nativeTensorTest S U φ f) =
      nativeTensorTest S U (nativeMetricNegativeTestCLM hn S g hg φ) f := by
  rw [nativeFirstVariableMetricNegativeTestCLM,ContinuousLinearMap.comp_apply,
    firstVariableMatrixOperatorCLM_tensor,firstVariableTestMultiplier_tensor]
  rfl

end WeightedCalderon.DistributionRegularity
end
