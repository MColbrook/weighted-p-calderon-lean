module
public import MetricGreenDensityTransport
/-! BOTH-variable metric laws and literal weighted source/function
readouts for the SAME density-transported Green distribution.
No hidden measure identification: the function reading retains the
given actual measure and both metric factors. Codex AI
Codex AI; attributed native density/tensor and actual
Mathlib product integration proofs reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set TopologicalSpace MeasureTheory CalderonN
open scoped ENNReal ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem metricDensityTransportDistribution_second_variable
    (hn : 0<n) (S : Opens E) (g : MetricField n)
    (hg : SmoothMetric univ g) (hgS : SmoothMetric (S : Set E) g)
    (T : 𝓓'(nativeProductDomain S S,ℝ))
    (hT : ∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),
      T (firstVariableMatrixOperatorCLM hn S S
        (fun i j x => divergenceCoeff g x i j) (contDiffOn_divergenceCoeff hgS) Ψ)=
        ∫ x,Ψ (x,x) ∂volume.restrict (S : Set E))
    (hSym : ∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),T Ψ=T (nativeProductTestSwap S S Ψ))
    (Ψ : 𝓓(nativeProductDomain S S,ℝ)) :
    metricDensityTransportDistribution S g hg T
      (nativeProductTestSwap S S (nativeFirstVariableMetricNegativeTestCLM hn S S g hgS
        (nativeProductTestSwap S S Ψ)))=
      ∫ x,Ψ (x,x)*chartVolume g x ∂volume.restrict (S : Set E) := by
  rw [←metricDensityTransportDistribution_swap S g hg T hSym]
  simpa only [nativeProductTestSwap_apply] using
    metricDensityTransportDistribution_first_variable hn S g hg hgS T hT
      (nativeProductTestSwap S S Ψ)

theorem metricDensityTransportDistribution_tensor
    (hn : 0<n) (S : Opens E) (g : MetricField n) (hg : SmoothMetric univ g)
    (T : 𝓓'(nativeProductDomain S S,ℝ)) (φ f : 𝓓(S,ℝ)) :
    metricDensityTransportDistribution S g hg T (nativeTensorTest S S φ f)=
      T (nativeTensorTest S S
        (localNativeTestMultiplier hn S (chartVolume g)
          ((contDiffOn_metric_volume hg).mono (subset_univ _)) φ)
        (localNativeTestMultiplier hn S (chartVolume g)
          ((contDiffOn_metric_volume hg).mono (subset_univ _)) f)) := by
  change T (metricProductDensityTestCLM S S g hg (nativeTensorTest S S φ f))=_
  rw [metricProductDensityTestCLM_tensor hn]

theorem metricDensityTransportDistribution_function_reading
    (S : Opens E) (g : MetricField n) (hg : SmoothMetric univ g)
    (T : 𝓓'(nativeProductDomain S S,ℝ)) (H : E×E → ℝ)
    (ν : Measure (E×E))
    (hRep : ∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),
      Integrable (fun z => Ψ z*H z) ν ∧ T Ψ=∫ z,Ψ z*H z ∂ν)
    (Ψ : 𝓓(nativeProductDomain S S,ℝ)) :
    Integrable (fun z => Ψ z*((chartVolume g z.1*chartVolume g z.2)*H z)) ν ∧
      metricDensityTransportDistribution S g hg T Ψ=
        ∫ z,Ψ z*((chartVolume g z.1*chartVolume g z.2)*H z) ∂ν := by
  have h := hRep (metricProductDensityTestCLM S S g hg Ψ)
  refine ⟨?_,?_⟩
  · simpa only [metricProductDensityTestCLM_apply,mul_assoc] using h.1
  · change T (metricProductDensityTestCLM S S g hg Ψ)=_
    rw [h.2]
    apply integral_congr_ae
    filter_upwards with z
    rw [metricProductDensityTestCLM_apply,mul_assoc]

end WeightedCalderon.DistributionRegularity
