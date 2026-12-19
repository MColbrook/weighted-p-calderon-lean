module

public import PairedSourceChartAgreement
public import CompactGreenGermCoordinates
public import CompactKernelHarmonicCoordinates

/-! Actual two-background harmonic Green charts on a common target, constructed
from the same ordinary physical compact sources and explicit regional physical
agreement. All chart metrics, harmonic coordinate laws, complete local Green
germs, all-source harmonicity and regional pullback agreement are conclusions.
No measured-DN matching, paired Hessian frame or local/global continuation is
assumed or claimed by this assembly. Author: Codex AI primary Codex AI. -/

@[expose] public section
noncomputable section
namespace WeightedCalderon.GreenSource

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions Topology
set_option autoImplicit false
set_option maxHeartbeats 2400000
variable {m : ℕ}
local notation "Y" => CalderonN.X (m+1)

theorem exists_paired_compact_kernel_harmonic_green_charts_of_regional_agreement
    (hn : 2 ≤ m+1) {Ω W : Set Y} (hΩ : IsOpen Ω) (hConn : IsConnected Ω)
    (hW : IsOpen W)
    {g₁ g₂ : CalderonN.MetricField (m+1)}
    (hg₁ : CalderonN.SmoothMetric Ω g₁) (hg₂ : CalderonN.SmoothMetric Ω g₂)
    {G₁ G₂ : Y × Y → ℝ}
    (hG₁ : CalderonN.GreenGerm Ω g₁ G₁) (hG₂ : CalderonN.GreenGerm Ω g₂ G₂)
    (P : Y) (hP : P ∈ Ω) (hPW : P ∈ closure W)
    (Kcap Kobs : Compacts Y)
    (hKcapΩ : (Kcap : Set Y) ⊆ Ω) (hKobsΩ : (Kobs : Set Y) ⊆ Ω)
    (hKobsP : (Kobs : Set Y) ∈ 𝓝 P) (hPKcap : P ∉ (Kcap : Set Y))
    {V : Set Y} (hV : IsOpen V) (hVne : V.Nonempty)
    (hVKcap : V ⊆ (Kcap : Set Y))
    (hSmooth₁ : ∀ (K : Compacts Y), (K : Set Y) ⊆ Ω →
      ∀ f : 𝓓_{K}(Y,ℝ), ContDiffOn ℝ ∞ (compactKernelPotential K G₁ f) Ω)
    (hSmooth₂ : ∀ (K : Compacts Y), (K : Set Y) ⊆ Ω →
      ∀ f : 𝓓_{K}(Y,ℝ), ContDiffOn ℝ ∞ (compactKernelPotential K G₂ f) Ω)
    (hEq : ∀ f : 𝓓_{Kcap}(Y,ℝ),
      EqOn (compactKernelPotential Kcap G₁ f) (compactKernelPotential Kcap G₂ f) W)
    (hMetricEq : EqOn g₁ g₂ W)
    (hGreenEq : EqOn G₁ G₂ (CalderonN.OffDiagonal W)) :
    ∃ (f : Fin (m+1) → 𝓓_{Kcap}(Y,ℝ)) (e₁ e₂ : OpenPartialHomeomorph Y Y),
      P ∈ e₁.source ∧ P ∈ e₂.source ∧
      e₁.source ⊆ Ω \ (Kcap : Set Y) ∧ e₂.source ⊆ Ω \ (Kcap : Set Y) ∧
      e₁.target = e₂.target ∧ e₁ P = e₂ P ∧
      (∀ x ∈ e₁.source, ∀ i, e₁ x i = compactKernelPotential Kcap G₁ (f i) x) ∧
      (∀ x ∈ e₂.source, ∀ i, e₂ x i = compactKernelPotential Kcap G₂ (f i) x) ∧
      ContDiffOn ℝ ∞ e₁ e₁.source ∧ ContDiffOn ℝ ∞ e₁.symm e₁.target ∧
      ContDiffOn ℝ ∞ e₂ e₂.source ∧ ContDiffOn ℝ ∞ e₂.symm e₂.target ∧
      CalderonN.SmoothMetric e₁.target (CalderonN.pullbackMetric g₁ e₁.symm) ∧
      CalderonN.SmoothMetric e₁.target (CalderonN.pullbackMetric g₂ e₂.symm) ∧
      CalderonN.HarmonicCoordinates e₁.target (CalderonN.pullbackMetric g₁ e₁.symm) ∧
      CalderonN.HarmonicCoordinates e₁.target (CalderonN.pullbackMetric g₂ e₂.symm) ∧
      CalderonN.GreenGerm e₁.target (CalderonN.pullbackMetric g₁ e₁.symm)
        (fun p => G₁ (e₁.symm p.1,e₁.symm p.2)) ∧
      CalderonN.GreenGerm e₁.target (CalderonN.pullbackMetric g₂ e₂.symm)
        (fun p => G₂ (e₂.symm p.1,e₂.symm p.2)) ∧
      (∀ a : 𝓓_{Kcap}(Y,ℝ),
        CalderonN.Harmonic e₁.target (CalderonN.pullbackMetric g₁ e₁.symm)
          (compactKernelPotential Kcap G₁ a ∘ e₁.symm) ∧
        CalderonN.Harmonic e₁.target (CalderonN.pullbackMetric g₂ e₂.symm)
          (compactKernelPotential Kcap G₂ a ∘ e₂.symm) ∧
        EqOn (compactKernelPotential Kcap G₁ a ∘ e₁.symm)
          (compactKernelPotential Kcap G₂ a ∘ e₂.symm)
          (e₁ '' (W ∩ (e₁.source ∩ e₂.source)))) ∧
      (let T := e₁ '' (W ∩ (e₁.source ∩ e₂.source))
       IsOpen T ∧ T ⊆ e₁.target ∧ e₁ P ∈ closure T ∧ EqOn e₁.symm e₂.symm T ∧
         EqOn (CalderonN.pullbackMetric g₁ e₁.symm) (CalderonN.pullbackMetric g₂ e₂.symm) T ∧
         EqOn (fun p => G₁ (e₁.symm p.1,e₁.symm p.2))
           (fun p => G₂ (e₂.symm p.1,e₂.symm p.2)) (CalderonN.OffDiagonal T)) := by
  obtain ⟨f,e₁,e₂,hP₁,hP₂,hΩ₁,hΩ₂,ht,hc,hCoord₁,hCoord₂,he₁,hes₁,he₂,hes₂,
    hHarm₁,hHarm₂,hOverlap⟩ :=
    exists_paired_compact_kernel_source_coordinates_of_source_agreement
      hn hΩ hConn hW hg₁ hg₂ hG₁ hG₂ P hP hPW Kcap Kobs
      hKcapΩ hKobsΩ hKobsP hPKcap hV hVne hVKcap hSmooth₁ hSmooth₂ hEq
  have hd₁ := compact_kernel_source_chart_harmonic hΩ hg₁ hG₁ Kcap hKcapΩ
    (hSmooth₁ Kcap hKcapΩ) f e₁ hΩ₁ hCoord₁ he₁ hes₁
  have hd₂ := compact_kernel_source_chart_harmonic hΩ hg₂ hG₂ Kcap hKcapΩ
    (hSmooth₂ Kcap hKcapΩ) f e₂ hΩ₂ hCoord₂ he₂ hes₂
  have hgChart₁ := greenGerm_in_smooth_source_chart hg₁ hG₁ e₁
    (hΩ₁.trans sdiff_subset) he₁ hes₁
  have hgChart₂ := greenGerm_in_smooth_source_chart hg₂ hG₂ e₂
    (hΩ₂.trans sdiff_subset) he₂ hes₂
  have hEqCharts : EqOn e₁ e₂ (W ∩ (e₁.source ∩ e₂.source)) := by
    intro x hx
    ext i
    exact (hCoord₁ x hx.2.1 i).trans
      ((hEq (f i) hx.1).trans (hCoord₂ x hx.2.2 i).symm)
  refine ⟨f,e₁,e₂,hP₁,hP₂,hΩ₁,hΩ₂,ht,hc,hCoord₁,hCoord₂,he₁,hes₁,he₂,hes₂,
    hd₁.1,ht.symm ▸ hd₂.1,hd₁.2.1,ht.symm ▸ hd₂.2.1,
    hgChart₁,ht.symm ▸ hgChart₂,?_,?_⟩
  · intro a
    exact ⟨hd₁.2.2 a,ht.symm ▸ hd₂.2.2 a,
      paired_chart_source_agreement e₁ e₂ W hEqCharts (hEq a)⟩
  · exact ⟨hOverlap.1,fun x hx => (hOverlap.2.1 hx).1,hOverlap.2.2.1,hOverlap.2.2.2,
      paired_chart_metric_agreement e₁ e₂ hW hEqCharts hMetricEq,
      paired_chart_green_agreement e₁ e₂ W hEqCharts hGreenEq⟩

end WeightedCalderon.GreenSource
end
