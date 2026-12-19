
module
public import NativeMetricSourceSecondJets

/-! Actual metric-volume Green COLUMN distributions at every pole, constructed from the SAME chosen native compact-source potentials by the genuine LF limitCLM. Fixed-stage continuity is derived by the fixed-stage continuity lemmas; no column integrability or evaluation/inverse certificate. The literal full compact-test point-source law is proved by actual inverse action. Codex AI; Mathlib Apache-2.0 LF CLM/native distribution tools and own attributed genuine source/jet foundations reused. -/
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open MeasureTheory Set TopologicalSpace CalderonN
open scoped ENNReal ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

def nativeMetricGreenPointDistribution
    (hn : 0 < n) (S : Opens E) (g : MetricField n)
    (hg : SmoothMetric (S : Set E) g)
    (T : 𝓓'(nativeProductDomain S S,ℝ))
    (hT : ∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),
      T (nativeFirstVariableMetricNegativeTestCLM hn S S g hg Ψ) =
        ∫ x, Ψ (x,x)*chartVolume g x ∂volume.restrict (S : Set E))
    (q : E) (hq : q ∈ (S : Set E)) : 𝓓'(S,ℝ) := by
  let L : 𝓓(S,ℝ) →L[ℝ] ℝ :=
    TestFunction.limitCLM ℝ
      (fun f => nativeMetricGreenSourcePotential hn S g hg T hT f q)
      (fun H hHS => Classical.choose
        (exists_native_metric_green_source_point_CLM hn S g hg T hT H hHS q hq))
      (fun H hHS f => (Classical.choose_spec
        (exists_native_metric_green_source_point_CLM hn S g hg T hT H hHS q hq) f).symm)
  exact { toLinearMap := L.toLinearMap, cont := L.continuous }

theorem nativeMetricGreenPointDistribution_apply
    (hn : 0 < n) (S : Opens E) (g : MetricField n)
    (hg : SmoothMetric (S : Set E) g)
    (T : 𝓓'(nativeProductDomain S S,ℝ))
    (hT : ∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),
      T (nativeFirstVariableMetricNegativeTestCLM hn S S g hg Ψ) =
        ∫ x, Ψ (x,x)*chartVolume g x ∂volume.restrict (S : Set E))
    (q : E) (hq : q ∈ (S : Set E)) (f : 𝓓(S,ℝ)) :
    nativeMetricGreenPointDistribution hn S g hg T hT q hq f =
      nativeMetricGreenSourcePotential hn S g hg T hT f q := rfl

theorem nativeMetricGreenPointDistribution_negative_test
    (hn : 0 < n) (S : Opens E) (g : MetricField n)
    (hg : SmoothMetric (S : Set E) g)
    (T : 𝓓'(nativeProductDomain S S,ℝ))
    (hT : ∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),
      T (nativeFirstVariableMetricNegativeTestCLM hn S S g hg Ψ) =
        ∫ x, Ψ (x,x)*chartVolume g x ∂volume.restrict (S : Set E))
    (hSym : ∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),T Ψ = T (nativeProductTestSwap S S Ψ))
    (q : E) (hq : q ∈ (S : Set E)) (f : 𝓓(S,ℝ)) :
    nativeMetricGreenPointDistribution hn S g hg T hT q hq
      (nativeMetricNegativeTestCLM hn S g hg f) = f q :=
  nativeMetricGreenSourcePotential_compact_inverse hn S g hg T hT hSym f hq

end WeightedCalderon.DistributionRegularity
end
