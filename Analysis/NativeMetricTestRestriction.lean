module

public import MetricHarmonicDistributionSmooth
public import NativeCompactTestSource

/-! The actual negative metric test operator commutes with genuine open-set
test inclusion. The formula is proved at EVERY ambient point by the literal
negative Laplacian, not an operator-restriction certificate.
Codex AI; attributed native metric test calculus and genuine
test inclusion reused from Codex AI. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set TopologicalSpace
open scoped ContDiff Distributions
open CalderonN
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem nativeMetricNegativeTestCLM_enlarge
    (hn : 0 < n) (O S : Opens E) (hOS : O ≤ S)
    (g : MetricField n) (hgO : SmoothMetric (O : Set E) g)
    (hgS : SmoothMetric (S : Set E) g) (φ : 𝓓(O,ℝ)) :
    nativeMetricNegativeTestCLM hn S g hgS (enlargeNativeTest hOS φ) =
      enlargeNativeTest hOS (nativeMetricNegativeTestCLM hn O g hgO φ) := by
  ext x
  change (nativeMetricNegativeTestCLM hn S g hgS (enlargeNativeTest hOS φ)) x =
    (nativeMetricNegativeTestCLM hn O g hgO φ) x
  rw [nativeMetricNegativeTestCLM_apply, nativeMetricNegativeTestCLM_apply]
  rfl

end WeightedCalderon.DistributionRegularity
end
