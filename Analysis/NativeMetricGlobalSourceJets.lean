module

public import NativeMetricSourceJetContinuity
public import NormalizedReadingClassicalWords
public import NativeMetricGreenPotential

/-! GENUINE continuous original classical jets of the actual GLOBAL smooth compact-source potentials of an arbitrary native metric Green distribution. All local source-jet budgets and SAME-T overlap matching are derived. Actual global potentials exist for every source; no hSmooth/jet-continuity/column-L1/inverse certificate. Codex AI. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open MeasureTheory Set TopologicalSpace Filter
open CalderonN
open scoped ENNReal Sobolev ContDiff Distributions Topology
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem exists_native_metric_green_global_source_classical_word_CLM
    (hn : 0 < n) (S : Opens E) (g : MetricField n)
    (hg : SmoothMetric (S : Set E) g)
    (T : 𝓓'(nativeProductDomain S S,ℝ))
    (hT : ∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),
      T (nativeFirstVariableMetricNegativeTestCLM hn S S g hg Ψ) =
        ∫ x, Ψ (x,x)*chartVolume g x ∂volume.restrict (S : Set E))
    (H : Compacts E) (hHS : (H : Set E) ⊆ (S : Set E))
    (b : List (Fin n)) (q : E) (hq : q ∈ (S : Set E)) :
    ∃ J : 𝓓_{H}(E,ℝ) →L[ℝ] ℝ,
      ∀ (f : 𝓓_{H}(E,ℝ)) (u : E → ℝ), ContDiffOn ℝ ∞ u (S : Set E) →
        (∀ x ∈ (S : Set E), ∃ (V : Opens E), x ∈ (V : Set E) ∧ V ≤ S ∧
          (nativeTensorProjection S S T (TestFunction.ofSupportedIn hHS f)).comp
            (TestFunction.monoCLM ℝ : 𝓓(V,ℝ) →L[ℝ] 𝓓(S,ℝ)) =
            Distribution.ofFun V (fun y => chartVolume g y*u y)
              (volume.restrict (V : Set E)) ⊤) →
        J f = PDE.iteratedPartialDeriv b u q := by
  obtain ⟨O,hqO,hOS,J,hall,_hany⟩ :=
    exists_native_metric_green_source_classical_word_CLM hn S g hg T hT H hHS b q hq
  refine ⟨J,?_⟩
  intro f u hu hread
  obtain ⟨v,hv,hr,hJ⟩ := hall f
  obtain ⟨V,hqV,hVS,hVread⟩ := hread q hq
  exact hJ.trans (normalized_native_reading_classical_word_eq_density_reading
    hn S O V hOS hVS (chartVolume g) (contDiffOn_metric_volume hg)
      (metricDensity_nonzero S g hg) _ v u hv (hu.mono hVS) hr hVread b q hqO hqV)

theorem exists_native_metric_green_global_source_classical_word_CLM_and_potentials
    (hn : 0 < n) (S : Opens E) (g : MetricField n)
    (hg : SmoothMetric (S : Set E) g)
    (T : 𝓓'(nativeProductDomain S S,ℝ))
    (hT : ∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),
      T (nativeFirstVariableMetricNegativeTestCLM hn S S g hg Ψ) =
        ∫ x, Ψ (x,x)*chartVolume g x ∂volume.restrict (S : Set E))
    (H : Compacts E) (hHS : (H : Set E) ⊆ (S : Set E))
    (b : List (Fin n)) (q : E) (hq : q ∈ (S : Set E)) :
    ∃ J : 𝓓_{H}(E,ℝ) →L[ℝ] ℝ,
      ∀ f : 𝓓_{H}(E,ℝ), ∃ u : E → ℝ, ContDiffOn ℝ ∞ u (S : Set E) ∧
        (∀ x ∈ (S : Set E), -laplace g u x = f x) ∧
        (∀ x ∈ (S : Set E), ∃ (V : Opens E), x ∈ (V : Set E) ∧ V ≤ S ∧
          (nativeTensorProjection S S T (TestFunction.ofSupportedIn hHS f)).comp
            (TestFunction.monoCLM ℝ : 𝓓(V,ℝ) →L[ℝ] 𝓓(S,ℝ)) =
            Distribution.ofFun V (fun y => chartVolume g y*u y)
              (volume.restrict (V : Set E)) ⊤) ∧
        J f = PDE.iteratedPartialDeriv b u q := by
  obtain ⟨J,hJ⟩ := exists_native_metric_green_global_source_classical_word_CLM
    hn S g hg T hT H hHS b q hq
  refine ⟨J,?_⟩
  intro f
  obtain ⟨u,hu,hpu,hr⟩ := native_metric_green_exists_smooth_source_potential
    hn S g hg T hT (TestFunction.ofSupportedIn hHS f)
  exact ⟨u,hu,hpu,hr,hJ f u hu hr⟩

end WeightedCalderon.DistributionRegularity
end
