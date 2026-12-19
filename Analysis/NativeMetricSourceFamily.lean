module

public import NativeMetricGlobalSourceJets
public import NativeMetricGreenCompactInverse

/-! Choose the ACTUALLY constructed global smooth source potential of the SAME native metric Green distribution; prove its smoothness, original source PDE, actual local SAME-T readings and reading uniqueness. No source-family/regularity certificate. Codex AI. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open MeasureTheory Set TopologicalSpace
open CalderonN
open scoped ENNReal Sobolev ContDiff Distributions
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

def nativeMetricGreenSourcePotential
    (hn : 0 < n) (S : Opens E) (g : MetricField n)
    (hg : SmoothMetric (S : Set E) g)
    (K : 𝓓'(nativeProductDomain S S,ℝ))
    (hK : ∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),
      K (nativeFirstVariableMetricNegativeTestCLM hn S S g hg Ψ) =
        ∫ x, Ψ (x,x)*chartVolume g x ∂volume.restrict (S : Set E))
    (f : 𝓓(S,ℝ)) : E → ℝ :=
  Classical.choose (native_metric_green_exists_smooth_source_potential hn S g hg K hK f)

theorem nativeMetricGreenSourcePotential_smooth
    (hn : 0 < n) (S : Opens E) (g : MetricField n)
    (hg : SmoothMetric (S : Set E) g)
    (K : 𝓓'(nativeProductDomain S S,ℝ))
    (hK : ∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),
      K (nativeFirstVariableMetricNegativeTestCLM hn S S g hg Ψ) =
        ∫ x, Ψ (x,x)*chartVolume g x ∂volume.restrict (S : Set E))
    (f : 𝓓(S,ℝ)) : ContDiffOn ℝ ∞ (nativeMetricGreenSourcePotential hn S g hg K hK f) (S : Set E) :=
  (Classical.choose_spec (native_metric_green_exists_smooth_source_potential hn S g hg K hK f)).1

theorem nativeMetricGreenSourcePotential_poisson
    (hn : 0 < n) (S : Opens E) (g : MetricField n)
    (hg : SmoothMetric (S : Set E) g)
    (K : 𝓓'(nativeProductDomain S S,ℝ))
    (hK : ∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),
      K (nativeFirstVariableMetricNegativeTestCLM hn S S g hg Ψ) =
        ∫ x, Ψ (x,x)*chartVolume g x ∂volume.restrict (S : Set E))
    (f : 𝓓(S,ℝ)) : ∀ x ∈ (S : Set E), -laplace g (nativeMetricGreenSourcePotential hn S g hg K hK f) x = f x :=
  (Classical.choose_spec (native_metric_green_exists_smooth_source_potential hn S g hg K hK f)).2.1

theorem nativeMetricGreenSourcePotential_reading
    (hn : 0 < n) (S : Opens E) (g : MetricField n)
    (hg : SmoothMetric (S : Set E) g)
    (K : 𝓓'(nativeProductDomain S S,ℝ))
    (hK : ∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),
      K (nativeFirstVariableMetricNegativeTestCLM hn S S g hg Ψ) =
        ∫ x, Ψ (x,x)*chartVolume g x ∂volume.restrict (S : Set E))
    (f : 𝓓(S,ℝ)) : ∀ q ∈ (S : Set E), ∃ (O : Opens E), q ∈ (O : Set E) ∧ O ≤ S ∧
      (nativeTensorProjection S S K f).comp
        (TestFunction.monoCLM ℝ : 𝓓(O,ℝ) →L[ℝ] 𝓓(S,ℝ)) =
        Distribution.ofFun O (fun y => chartVolume g y*nativeMetricGreenSourcePotential hn S g hg K hK f y)
          (volume.restrict (O : Set E)) ⊤ :=
  (Classical.choose_spec (native_metric_green_exists_smooth_source_potential hn S g hg K hK f)).2.2

theorem nativeMetricGreenSourcePotential_eqOn_of_reading
    (hn : 0 < n) (S : Opens E) (g : MetricField n)
    (hg : SmoothMetric (S : Set E) g)
    (K : 𝓓'(nativeProductDomain S S,ℝ))
    (hK : ∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),
      K (nativeFirstVariableMetricNegativeTestCLM hn S S g hg Ψ) =
        ∫ x, Ψ (x,x)*chartVolume g x ∂volume.restrict (S : Set E))
    (f : 𝓓(S,ℝ))
    (u : E → ℝ) (hu : ContDiffOn ℝ ∞ u (S : Set E))
    (hread : ∀ q ∈ (S : Set E), ∃ (V : Opens E), q ∈ (V : Set E) ∧ V ≤ S ∧
      (nativeTensorProjection S S K f).comp
        (TestFunction.monoCLM ℝ : 𝓓(V,ℝ) →L[ℝ] 𝓓(S,ℝ)) =
        Distribution.ofFun V (fun y => chartVolume g y*u y)
          (volume.restrict (V : Set E)) ⊤) :
    EqOn (nativeMetricGreenSourcePotential hn S g hg K hK f) u (S : Set E) := by
  intro x hx
  obtain ⟨O,hxO,hOS,hr⟩ := nativeMetricGreenSourcePotential_reading hn S g hg K hK f x hx
  obtain ⟨V,hxV,hVS,hvrep⟩ := hread x hx
  exact native_distribution_density_readings_agree S O V hOS hVS
    (chartVolume g) (contDiffOn_metric_volume hg) (metricDensity_nonzero S g hg)
    (nativeTensorProjection S S K f) (nativeMetricGreenSourcePotential hn S g hg K hK f) u
    ((nativeMetricGreenSourcePotential_smooth hn S g hg K hK f).mono hOS)
    (hu.mono hVS) hr hvrep ⟨hxO,hxV⟩

theorem nativeMetricGreenSourcePotential_compact_inverse
    (hn : 0 < n) (S : Opens E) (g : MetricField n)
    (hg : SmoothMetric (S : Set E) g)
    (K : 𝓓'(nativeProductDomain S S,ℝ))
    (hK : ∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),
      K (nativeFirstVariableMetricNegativeTestCLM hn S S g hg Ψ) =
        ∫ x, Ψ (x,x)*chartVolume g x ∂volume.restrict (S : Set E))
    (hSym : ∀ Ψ : 𝓓(nativeProductDomain S S,ℝ), K Ψ = K (nativeProductTestSwap S S Ψ))
    (φ : 𝓓(S,ℝ)) :
    EqOn (nativeMetricGreenSourcePotential hn S g hg K hK
      (nativeMetricNegativeTestCLM hn S g hg φ)) φ (S : Set E) :=
  native_metric_green_compact_inverse_reading hn S g hg K hK hSym φ _
    (nativeMetricGreenSourcePotential_smooth hn S g hg K hK _)
    (nativeMetricGreenSourcePotential_reading hn S g hg K hK _)

end WeightedCalderon.DistributionRegularity
end
