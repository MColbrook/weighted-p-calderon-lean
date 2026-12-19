module

public import NativeTensorDistributionProjection
public import NativeFirstVariableMetricTest
public import MetricPoissonDistributionSmooth

/-! Project a genuine native product-distribution Green equation against a
true compact smooth pole test. The actual first-variable metric operator tensor
identity derives the ORIGINAL metric-volume source law. The proved local Poisson
regularity constructs a smooth reading of the SAME projected distribution with
correct density and classical forcing. No column L1, reference Green, inverse,
representative or desired regularity certificate is supplied.
Codex AI; root's actual first-variable native metric
operator and local Poisson construction are reused with attribution. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Distributions
open CalderonN
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem nativeTensorProjection_metric_green_source
    (hn : 0 < n) (S : Opens E) (g : MetricField n)
    (hg : SmoothMetric (S : Set E) g)
    (K : 𝓓'(nativeProductDomain S S,ℝ))
    (hK : ∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),
      K (nativeFirstVariableMetricNegativeTestCLM hn S S g hg Ψ) =
        ∫ x, Ψ (x,x)*chartVolume g x ∂volume.restrict (S : Set E))
    (f : 𝓓(S,ℝ)) (φ : 𝓓(S,ℝ)) :
    nativeTensorProjection S S K f (nativeMetricNegativeTestCLM hn S g hg φ) =
      ∫ x, (chartVolume g x*f x)*φ x ∂volume.restrict (S : Set E) := by
  rw [nativeTensorProjection_apply,
    ← nativeFirstVariableMetricNegativeTestCLM_tensor]
  simpa only [nativeTensorTest_apply, mul_comm, mul_left_comm, mul_assoc] using
    hK (nativeTensorTest S S φ f)

theorem nativeTensorProjection_metric_green_smooth_near
    (hn : 0 < n) (S : Opens E) (g : MetricField n)
    (hg : SmoothMetric (S : Set E) g)
    (K : 𝓓'(nativeProductDomain S S,ℝ))
    (hK : ∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),
      K (nativeFirstVariableMetricNegativeTestCLM hn S S g hg Ψ) =
        ∫ x, Ψ (x,x)*chartVolume g x ∂volume.restrict (S : Set E))
    (f : 𝓓(S,ℝ)) (q : E) (hq : q ∈ (S : Set E)) :
    ∃ (O : Opens E), q ∈ (O : Set E) ∧ O ≤ S ∧
      ∃ u : E → ℝ, ContDiffOn ℝ ∞ u (O : Set E) ∧
        (∀ x ∈ (O : Set E), -laplace g u x = f x) ∧
        (nativeTensorProjection S S K f).comp
            (TestFunction.monoCLM ℝ : 𝓓(O,ℝ) →L[ℝ] 𝓓(S,ℝ)) =
          Distribution.ofFun O (fun x => chartVolume g x*u x)
            (volume.restrict (O : Set E)) ⊤ := by
  exact metric_poisson_distribution_smooth_near hn S g hg f f.contDiff.contDiffOn
    (nativeTensorProjection S S K f)
    (nativeTensorProjection_metric_green_source hn S g hg K hK f) q hq

end WeightedCalderon.DistributionRegularity
end
