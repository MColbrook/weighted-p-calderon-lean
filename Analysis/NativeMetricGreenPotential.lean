module

public import NativeMetricGreenProjection
public import MetricPoissonDistributionGlobal

/-! ONE actual smooth global compact-source potential for a native metric
product-distribution Green equation. The genuine LF projection, actual tensor
operator identity, metric Poisson regularity and derived compatible gluing
construct the potential. Actual local SAME-T readings and original PDE hold.
No off-source integral, column L1 or source-to-jet continuity is assumed.
Codex AI; separately attributed actual native
projection, root first-variable metric calculus and Poisson construction reused. -/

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

theorem native_metric_green_exists_smooth_source_potential
    (hn : 0 < n) (S : Opens E) (g : MetricField n)
    (hg : SmoothMetric (S : Set E) g)
    (K : 𝓓'(nativeProductDomain S S,ℝ))
    (hK : ∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),
      K (nativeFirstVariableMetricNegativeTestCLM hn S S g hg Ψ) =
        ∫ x, Ψ (x,x)*chartVolume g x ∂volume.restrict (S : Set E))
    (f : 𝓓(S,ℝ)) :
    ∃ u : E → ℝ, ContDiffOn ℝ ∞ u (S : Set E) ∧
      (∀ x ∈ (S : Set E), -laplace g u x = f x) ∧
      ∀ q ∈ (S : Set E), ∃ (O : Opens E), q ∈ (O : Set E) ∧ O ≤ S ∧
        (nativeTensorProjection S S K f).comp
            (TestFunction.monoCLM ℝ : 𝓓(O,ℝ) →L[ℝ] 𝓓(S,ℝ)) =
          Distribution.ofFun O (fun x => chartVolume g x*u x)
            (volume.restrict (O : Set E)) ⊤ := by
  exact metric_poisson_distribution_smooth_global hn S g hg f f.contDiff.contDiffOn
    (nativeTensorProjection S S K f)
    (nativeTensorProjection_metric_green_source hn S g hg K hK f)

end WeightedCalderon.DistributionRegularity
end
