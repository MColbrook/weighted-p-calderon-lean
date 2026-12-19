module

public import PairedHarmonicGreenCharts
public import CompactSourceChartHessianFrame

/-! Actual paired harmonic Green charts and one fixed paired physical source
family whose FIRST-side Hessians span at every point of one open neighborhood.
All coordinate, Green, harmonicity and regional agreement conclusions are
retained. The finite family and its neighborhood are constructed from the
actual first-side source range, not supplied as a spanning certificate.
This is the regional two-background construction; DN initial matching and the
local metric extension application remain separate. Author: Codex AI. -/

@[expose] public section
noncomputable section
namespace WeightedCalderon.GreenSource

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions Topology
set_option autoImplicit false
set_option maxHeartbeats 2600000
variable {m : ℕ}
local notation "Y" => CalderonN.X (m+1)

theorem exists_paired_compact_kernel_hessian_green_charts_of_regional_agreement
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
    ∃ (f : Fin (m+1) → 𝓓_{Kcap}(Y,ℝ)) (e₁ e₂ : OpenPartialHomeomorph Y Y)
      (k : ℕ) (a : Fin k → 𝓓_{Kcap}(Y,ℝ)) (B : Set Y),
      (P ∈ e₁.source ∧ P ∈ e₂.source ∧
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
           (fun p => G₂ (e₂.symm p.1,e₂.symm p.2)) (CalderonN.OffDiagonal T))) ∧
      LinearIndependent ℝ
        (fun i => CalderonN.hessian (compactKernelPotential Kcap G₁ (a i) ∘ e₁.symm) (e₁ P)) ∧
      IsOpen B ∧ e₁ P ∈ B ∧ B ⊆ e₁.target ∧
      (∀ x ∈ B, ∀ H : CalderonN.Mat (m+1),
        H ∈ Submodule.span ℝ (range fun i =>
          CalderonN.hessian (compactKernelPotential Kcap G₁ (a i) ∘ e₁.symm) x) ↔
          H.transpose = H ∧
            (((CalderonN.pullbackMetric g₁ e₁.symm) x)⁻¹ * H).trace = 0) ∧
      e₁ P ∈ closure ((e₁ '' (W ∩ (e₁.source ∩ e₂.source))) ∩ B) := by
  obtain ⟨f,e₁,e₂,hData⟩ :=
    exists_paired_compact_kernel_harmonic_green_charts_of_regional_agreement
      hn hΩ hConn hW hg₁ hg₂ hG₁ hG₂ P hP hPW Kcap Kobs
      hKcapΩ hKobsΩ hKobsP hPKcap hV hVne hVKcap hSmooth₁ hSmooth₂ hEq hMetricEq hGreenEq
  have hKeep := hData
  rcases hData with ⟨hP₁,hP₂,hΩ₁,hΩ₂,ht,hc,hCoord₁,hCoord₂,he₁,hes₁,he₂,hes₂,
    hMetric₁,hMetric₂,hHC₁,hHC₂,hGreen₁,hGreen₂,hSource,hOverlap⟩
  obtain ⟨k,a,B,hLI,hB,hz,hBt,hSpan⟩ :=
    exists_compact_kernel_hessian_neighborhood_in_actual_chart
      hn hΩ hConn hg₁ hG₁ P hP Kcap Kobs hKcapΩ hKobsΩ hKobsP hPKcap
      hV hVne hVKcap hSmooth₁ e₁ hP₁ hΩ₁ he₁ hes₁ hHC₁
  exact ⟨f,e₁,e₂,k,a,B,hKeep,hLI,hB,hz,hBt,hSpan,
    sourceContact_mem_closure_inter hOverlap.2.2.1 (hB.mem_nhds hz)⟩

end WeightedCalderon.GreenSource
end
