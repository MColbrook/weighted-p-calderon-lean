module
public import MetricKernelDensityTests
public import NativeMatrixProductRestriction
/-! Exact metric-volume transport: actual second-variable density,
compact slices and native LF linearity cancel the FIRST reciprocal
density. Both density factors and the weighted diagonal are retained.
Abstract matrix-law inputs are discharged in the actual physical
application. Codex AI; attributed metric LF,
matrix slice and Mathlib multiplier constructions reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set TopologicalSpace MeasureTheory CalderonN
open scoped ENNReal ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

def secondVariableMetricDensityTestCLM (S : Opens E)
    (g : MetricField n) (hg : SmoothMetric univ g) :
    𝓓(nativeProductDomain S S,ℝ) →L[ℝ] 𝓓(nativeProductDomain S S,ℝ) :=
  TestFunction.bilinLeftCLM (ContinuousLinearMap.lsmul ℝ ℝ)
    ((contDiffOn_univ.mp (contDiffOn_metric_volume hg)).comp contDiff_snd)

theorem secondVariableMetricDensityTestCLM_apply (S : Opens E)
    (g : MetricField n) (hg : SmoothMetric univ g)
    (Ψ : 𝓓(nativeProductDomain S S,ℝ)) (z : E×E) :
    secondVariableMetricDensityTestCLM S g hg Ψ z=Ψ z*chartVolume g z.2 := rfl

theorem secondVariableMetricDensityTestCLM_slice (S : Opens E)
    (g : MetricField n) (hg : SmoothMetric univ g)
    (Ψ : 𝓓(nativeProductDomain S S,ℝ)) (y : E) :
    firstVariableSliceTest S S (secondVariableMetricDensityTestCLM S g hg Ψ) y=
      chartVolume g y • firstVariableSliceTest S S Ψ y := by
  ext x
  change Ψ (x,y)*chartVolume g y=chartVolume g y*Ψ (x,y)
  ring

theorem metricProductDensityTestCLM_metric_operator
    (hn : 0<n) (S : Opens E) (g : MetricField n)
    (hg : SmoothMetric univ g) (hgS : SmoothMetric (S : Set E) g)
    (Ψ : 𝓓(nativeProductDomain S S,ℝ)) :
    metricProductDensityTestCLM S S g hg
      (nativeFirstVariableMetricNegativeTestCLM hn S S g hgS Ψ)=
    firstVariableMatrixOperatorCLM hn S S
      (fun i j x => divergenceCoeff g x i j) (contDiffOn_divergenceCoeff hgS)
      (secondVariableMetricDensityTestCLM S g hg Ψ) := by
  ext z
  rcases z with ⟨x,y⟩
  rw [metricProductDensityTestCLM_apply]
  let φ := firstVariableSliceTest S S Ψ y
  have hm := congrArg (fun f : 𝓓(S,ℝ) => f x)
    (nativeFirstVariableMetricNegativeTestCLM_slice hn S S g hgS Ψ y)
  change nativeFirstVariableMetricNegativeTestCLM hn S S g hgS Ψ (x,y)=
    nativeLocalMatrixOperatorCLM hn S
      (fun i j x => divergenceCoeff g x i j)
        (contDiffOn_divergenceCoeff hgS) φ x*(chartVolume g x)⁻¹ at hm
  have hs := congrArg (fun f : 𝓓(S,ℝ) => f x)
    (firstVariableMatrixOperatorCLM_slice hn S S
      (fun i j x => divergenceCoeff g x i j) (contDiffOn_divergenceCoeff hgS)
      (secondVariableMetricDensityTestCLM S g hg Ψ) y)
  rw [secondVariableMetricDensityTestCLM_slice,map_smul] at hs
  change firstVariableMatrixOperatorCLM hn S S
    (fun i j x => divergenceCoeff g x i j) (contDiffOn_divergenceCoeff hgS)
      (secondVariableMetricDensityTestCLM S g hg Ψ) (x,y)=
    chartVolume g y*nativeLocalMatrixOperatorCLM hn S
      (fun i j x => divergenceCoeff g x i j) (contDiffOn_divergenceCoeff hgS) φ x at hs
  rw [hm,hs]
  have hnz : chartVolume g x≠0 :=
    (Real.sqrt_pos.mpr (hg.2 x (mem_univ x)).det_pos).ne'
  field_simp [hnz]
  <;> ring

def metricDensityTransportDistribution (S : Opens E)
    (g : MetricField n) (hg : SmoothMetric univ g)
    (T : 𝓓'(nativeProductDomain S S,ℝ)) :
    𝓓'(nativeProductDomain S S,ℝ) :=
  T.comp (metricProductDensityTestCLM S S g hg)

theorem metricDensityTransportDistribution_first_variable
    (hn : 0<n) (S : Opens E) (g : MetricField n)
    (hg : SmoothMetric univ g) (hgS : SmoothMetric (S : Set E) g)
    (T : 𝓓'(nativeProductDomain S S,ℝ))
    (hT : ∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),
      T (firstVariableMatrixOperatorCLM hn S S
        (fun i j x => divergenceCoeff g x i j) (contDiffOn_divergenceCoeff hgS) Ψ)=
        ∫ x,Ψ (x,x) ∂volume.restrict (S : Set E))
    (Ψ : 𝓓(nativeProductDomain S S,ℝ)) :
    metricDensityTransportDistribution S g hg T
      (nativeFirstVariableMetricNegativeTestCLM hn S S g hgS Ψ)=
      ∫ x,Ψ (x,x)*chartVolume g x ∂volume.restrict (S : Set E) := by
  change T (metricProductDensityTestCLM S S g hg
    (nativeFirstVariableMetricNegativeTestCLM hn S S g hgS Ψ))=_
  rw [metricProductDensityTestCLM_metric_operator hn S g hg hgS]
  simpa only [secondVariableMetricDensityTestCLM_apply] using
    hT (secondVariableMetricDensityTestCLM S g hg Ψ)

theorem metricDensityTransportDistribution_swap
    (S : Opens E) (g : MetricField n) (hg : SmoothMetric univ g)
    (T : 𝓓'(nativeProductDomain S S,ℝ))
    (hSym : ∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),T Ψ=T (nativeProductTestSwap S S Ψ))
    (Ψ : 𝓓(nativeProductDomain S S,ℝ)) :
    metricDensityTransportDistribution S g hg T Ψ=
      metricDensityTransportDistribution S g hg T (nativeProductTestSwap S S Ψ) := by
  change T (metricProductDensityTestCLM S S g hg Ψ)=
    T (metricProductDensityTestCLM S S g hg (nativeProductTestSwap S S Ψ))
  rw [metricProductDensityTestCLM_swap]
  exact hSym _

end WeightedCalderon.DistributionRegularity
