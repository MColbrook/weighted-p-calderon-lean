module

public import NativeProductTestSwap
public import RootFirstVariableMetricPointwise

/-! Genuine SECOND-variable native metric test, with literal original
negative-Laplacian on EVERY product test. Symmetry and the true FIRST-variable
product law derive the full second-variable delta law, including diagonal tests.
No tensor-only characterization or second-law certificate is supplied.
Codex AI; root actual all-product metric pointwise
calculus and genuine native swap/support construction reused with attribution. -/

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Distributions
open CalderonN
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

def nativeSecondVariableMetricNegativeTest
    (hn : 0 < n) (S : Opens E) (g : MetricField n)
    (hg : SmoothMetric (S : Set E) g) (Ψ : 𝓓(nativeProductDomain S S,ℝ)) :
    𝓓(nativeProductDomain S S,ℝ) :=
  nativeProductTestSwap S S (nativeFirstVariableMetricNegativeTestCLM hn S S g hg
    (nativeProductTestSwap S S Ψ))

theorem nativeSecondVariableMetricNegativeTest_apply
    (hn : 0 < n) (S : Opens E) (g : MetricField n)
    (hg : SmoothMetric (S : Set E) g) (Ψ : 𝓓(nativeProductDomain S S,ℝ)) (x y : E) :
    nativeSecondVariableMetricNegativeTest hn S g hg Ψ (x,y) =
      -laplace g (fun t => Ψ (x,t)) y := by
  rw [nativeSecondVariableMetricNegativeTest,nativeProductTestSwap_apply,
    nativeFirstVariableMetricNegativeTestCLM_apply]
  rfl

theorem symmetric_native_metric_green_second_law
    (hn : 0 < n) (S : Opens E) (g : MetricField n)
    (hg : SmoothMetric (S : Set E) g) (K : 𝓓'(nativeProductDomain S S,ℝ))
    (hK : ∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),
      K (nativeFirstVariableMetricNegativeTestCLM hn S S g hg Ψ) =
        ∫ x, Ψ (x,x)*chartVolume g x ∂volume.restrict (S : Set E))
    (hSym : ∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),
      K Ψ = K (nativeProductTestSwap S S Ψ)) (Ψ : 𝓓(nativeProductDomain S S,ℝ)) :
    K (nativeSecondVariableMetricNegativeTest hn S g hg Ψ) =
      ∫ x, Ψ (x,x)*chartVolume g x ∂volume.restrict (S : Set E) := by
  rw [nativeSecondVariableMetricNegativeTest,← hSym,hK]
  rfl

end WeightedCalderon.DistributionRegularity
end
