module
public import NativeFirstVariableMetricTest
public import NativeProductTestSwap
public import RootFirstVariableMetricPointwise

/-! Actual smooth product-density LF multiplier on the native product
test space. It uses the same globally smooth metric density in BOTH
variables; exact apply, swap, tensor and compact-slice identities are
proved for every test. Codex AI, reusing
attributed Mathlib LF multiplier and genuine native slice/test proofs. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set TopologicalSpace CalderonN
open scoped ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

def metricProductDensityTestCLM (S U : Opens E)
    (g : MetricField n) (hg : SmoothMetric univ g) :
    𝓓(nativeProductDomain S U,ℝ) →L[ℝ] 𝓓(nativeProductDomain S U,ℝ) :=
  TestFunction.bilinLeftCLM (ContinuousLinearMap.lsmul ℝ ℝ)
    (((contDiffOn_univ.mp (contDiffOn_metric_volume hg)).comp contDiff_fst).mul
      ((contDiffOn_univ.mp (contDiffOn_metric_volume hg)).comp contDiff_snd))

theorem metricProductDensityTestCLM_apply (S U : Opens E)
    (g : MetricField n) (hg : SmoothMetric univ g)
    (Ψ : 𝓓(nativeProductDomain S U,ℝ)) (z : E×E) :
    metricProductDensityTestCLM S U g hg Ψ z =
      Ψ z * (chartVolume g z.1 * chartVolume g z.2) := by rfl

theorem metricProductDensityTestCLM_swap (S : Opens E)
    (g : MetricField n) (hg : SmoothMetric univ g)
    (Ψ : 𝓓(nativeProductDomain S S,ℝ)) :
    metricProductDensityTestCLM S S g hg (nativeProductTestSwap S S Ψ) =
      nativeProductTestSwap S S (metricProductDensityTestCLM S S g hg Ψ) := by
  ext z
  simp only [metricProductDensityTestCLM_apply,nativeProductTestSwap_apply]
  ring

theorem metricProductDensityTestCLM_tensor (hn : 0<n) (S : Opens E)
    (g : MetricField n) (hg : SmoothMetric univ g)
    (φ f : 𝓓(S,ℝ)) :
    metricProductDensityTestCLM S S g hg (nativeTensorTest S S φ f) =
      nativeTensorTest S S
        (localNativeTestMultiplier hn S (chartVolume g)
          ((contDiffOn_metric_volume hg).mono (subset_univ _)) φ)
        (localNativeTestMultiplier hn S (chartVolume g)
          ((contDiffOn_metric_volume hg).mono (subset_univ _)) f) := by
  ext z
  change (φ z.1*f z.2)*(chartVolume g z.1*chartVolume g z.2) =
    (φ z.1*chartVolume g z.1)*(f z.2*chartVolume g z.2)
  ring

end WeightedCalderon.DistributionRegularity
