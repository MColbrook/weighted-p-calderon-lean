module

public import NativeDistributionReadingUniqueness
public import NativeDensityNormalization

/-! True original classical words of normalized local readings equal those of genuine metric-density readings on an overlapping native domain. Derived SAME-T restriction, density recovery and true open germs; no derivative matching certificate. Codex AI. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open MeasureTheory Set TopologicalSpace Filter
open scoped ENNReal ContDiff Distributions Topology
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem normalized_native_reading_classical_word_eq_density_reading
    (hn : 0 < n) (S O V : Opens E) (hOS : O ≤ S) (hVS : V ≤ S)
    (ρ : E → ℝ) (hρ : ContDiffOn ℝ ∞ ρ (S : Set E))
    (hρne : ∀ x ∈ (S : Set E), ρ x ≠ 0) (T : 𝓓'(S,ℝ))
    (u v : E → ℝ) (hu : ContDiffOn ℝ ∞ u (O : Set E))
    (hv : ContDiffOn ℝ ∞ v (V : Set E))
    (hTu : (densityNormalizeDistribution hn S ρ hρ hρne T).comp
      (TestFunction.monoCLM ℝ : 𝓓(O,ℝ) →L[ℝ] 𝓓(S,ℝ)) =
      Distribution.ofFun O u (volume.restrict (O : Set E)) ⊤)
    (hTv : T.comp (TestFunction.monoCLM ℝ : 𝓓(V,ℝ) →L[ℝ] 𝓓(S,ℝ)) =
      Distribution.ofFun V (fun y => ρ y*v y) (volume.restrict (V : Set E)) ⊤)
    (b : List (Fin n)) (x : E) (hxO : x ∈ (O : Set E)) (hxV : x ∈ (V : Set E)) :
    PDE.iteratedPartialDeriv b u x = PDE.iteratedPartialDeriv b v x := by
  have hnO : densityNormalizeDistribution hn O ρ (hρ.mono hOS)
      (fun y hy => hρne y (hOS hy))
      (T.comp (TestFunction.monoCLM ℝ : 𝓓(O,ℝ) →L[ℝ] 𝓓(S,ℝ))) =
      Distribution.ofFun O u (volume.restrict (O : Set E)) ⊤ :=
    (densityNormalizeDistribution_restrict hn O S hOS ρ hρ hρne T).symm.trans hTu
  have hOu := densityNormalizeDistribution_reading hn O ρ (hρ.mono hOS)
    (fun y hy => hρne y (hOS hy)) _ u hu hnO
  have he := native_distribution_density_readings_agree S O V hOS hVS
    ρ hρ hρne T u v hu hv hOu hTv
  have heg : u =ᶠ[nhds x] v := by
    filter_upwards [(O.isOpen.inter V.isOpen).mem_nhds ⟨hxO,hxV⟩] with y hy
    exact he hy
  exact (heg.iteratedPartialDeriv b).eq_of_nhds

end WeightedCalderon.DistributionRegularity
end
