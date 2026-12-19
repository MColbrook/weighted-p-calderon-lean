module

public import NativeFirstVariableMetricTest
public import RootFirstVariableMatrixSlice

/-! The genuine first-variable metric CLM equals literal -laplace(g,Psi(.,y))
for EVERY native product test and EVERY ambient point. The proof uses actual
compact slices, not a tensor-only characterization or a continuity certificate.
Codex AI, with existing native metric/LF/calculus attribution. -/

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

theorem nativeFirstVariableMetricNegativeTestCLM_slice
    (hn : 0 < n) (S U : Opens E) (g : MetricField n)
    (hg : SmoothMetric (S : Set E) g)
    (ψ : 𝓓(nativeProductDomain S U,ℝ)) (y : E) :
    firstVariableSliceTest S U (nativeFirstVariableMetricNegativeTestCLM hn S U g hg ψ) y =
      nativeMetricNegativeTestCLM hn S g hg (firstVariableSliceTest S U ψ y) := by
  change firstVariableSliceTest S U
    (firstVariableTestMultiplier hn S U (fun x => (chartVolume g x)⁻¹)
      ((contDiffOn_metric_volume hg).inv (metricDensity_nonzero S g hg))
      (firstVariableMatrixOperatorCLM hn S U
        (fun i j x => divergenceCoeff g x i j) (contDiffOn_divergenceCoeff hg) ψ)) y = _
  rw [firstVariableSliceTest_multiplier,firstVariableMatrixOperatorCLM_slice]
  rfl

theorem nativeFirstVariableMetricNegativeTestCLM_apply
    (hn : 0 < n) (S U : Opens E) (g : MetricField n)
    (hg : SmoothMetric (S : Set E) g)
    (ψ : 𝓓(nativeProductDomain S U,ℝ)) (x y : E) :
    nativeFirstVariableMetricNegativeTestCLM hn S U g hg ψ (x,y) =
      -laplace g (fun t => ψ (t,y)) x := by
  have h := congrArg (fun φ : 𝓓(S,ℝ) => φ x)
    (nativeFirstVariableMetricNegativeTestCLM_slice hn S U g hg ψ y)
  change nativeFirstVariableMetricNegativeTestCLM hn S U g hg ψ (x,y) =
    nativeMetricNegativeTestCLM hn S g hg (firstVariableSliceTest S U ψ y) x at h
  rw [nativeMetricNegativeTestCLM_apply] at h
  exact h

end WeightedCalderon.DistributionRegularity
end
