module

public import CompactKernelLocalMetricPullback

/-! The finite chart constructed from actual ordinary compact-source potentials
is a genuine harmonic coordinate chart for its actual pulled-back metric.
Every source in the SAME ordinary source space is harmonic in this chart.
All coordinate, inverse, metric, PDE and source-label identities are proved;
no native inverse regularity or harmonic-coordinate premise is introduced.
Reuses the independently reviewed local covariance proof and pinned
BSD-3-Clause OpenAICalderon metric pullback/Laplace germ calculus.
Author: Codex AI. -/

@[expose] public section
noncomputable section
namespace WeightedCalderon.GreenSource

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions Topology
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {m : ℕ}
local notation "Y" => CalderonN.X (m+1)

theorem compact_kernel_source_chart_harmonic
    {Ω : Set Y} (hΩ : IsOpen Ω)
    {g : CalderonN.MetricField (m+1)} (hg : CalderonN.SmoothMetric Ω g)
    {G : Y × Y → ℝ} (hG : CalderonN.GreenGerm Ω g G)
    (K : Compacts Y) (hKΩ : (K : Set Y) ⊆ Ω)
    (hSmooth : ∀ f : 𝓓_{K}(Y,ℝ), ContDiffOn ℝ ∞ (compactKernelPotential K G f) Ω)
    (f : Fin (m+1) → 𝓓_{K}(Y,ℝ)) (e : OpenPartialHomeomorph Y Y)
    (heΩ : e.source ⊆ Ω \ (K : Set Y))
    (hEq : ∀ x ∈ e.source, ∀ i, e x i = compactKernelPotential K G (f i) x)
    (he : ContDiffOn ℝ ∞ e e.source) (hes : ContDiffOn ℝ ∞ e.symm e.target) :
    CalderonN.SmoothMetric e.target (CalderonN.pullbackMetric g e.symm) ∧
    CalderonN.HarmonicCoordinates e.target (CalderonN.pullbackMetric g e.symm) ∧
    (∀ a : 𝓓_{K}(Y,ℝ), CalderonN.Harmonic e.target
      (CalderonN.pullbackMetric g e.symm)
      (compactKernelPotential K G a ∘ e.symm)) := by
  have heΩ' : e.source ⊆ Ω := heΩ.trans sdiff_subset
  have hgs : CalderonN.SmoothMetric e.source g :=
    ⟨fun i j => (hg.1 i j).mono heΩ',fun x hx => hg.2 x (heΩ' hx)⟩
  have hJac : ∀ x ∈ e.target, (CalderonN.coordinateJacobian e.symm x).det ≠ 0 :=
    fun x hx => CalderonN.coordinateJacobian_det_ne_zero
      (fderiv_bijective_of_smooth_local_chart hes he hx)
  have hMetric := smoothMetric_pullbackMetric_of_contDiffOn
    e.open_target hg hes (fun x hx => heΩ' (e.map_target hx)) hJac
  have hSource (a : 𝓓_{K}(Y,ℝ)) :
      CalderonN.Harmonic e.target (CalderonN.pullbackMetric g e.symm)
        (compactKernelPotential K G a ∘ e.symm) := by
    have ha := ordinary_compactPotential_harmonic_off_compact
      hΩ hg hG K hKΩ a (hSmooth a)
    have has : CalderonN.Harmonic e.source g (compactKernelPotential K G a) :=
      ⟨ha.1.mono heΩ,fun x hx => ha.2 x (heΩ hx)⟩
    exact WeightedCalderon.ConductivityMetric.harmonic_pullback_of_contDiffOn
      e.open_source e.open_target g hgs e.symm hes
      (fun x hx => e.map_target hx) hJac _ has
  refine ⟨hMetric,?_,hSource⟩
  intro i
  have hi := hSource (f i)
  have hCoord : EqOn (fun x : Y => x i)
      (compactKernelPotential K G (f i) ∘ e.symm) e.target := by
    intro x hx
    have h := hEq (e.symm x) (e.map_target hx) i
    rwa [e.right_inv hx] at h
  exact ⟨hi.1.congr hCoord,fun x hx =>
    (CalderonN.laplace_congrOn e.open_target (fun _ _ => rfl) hCoord hx).trans
      (hi.2 x hx)⟩

theorem exists_compact_kernel_harmonic_coordinates
    (hn : 2 ≤ m+1) {Ω : Set Y} (hΩ : IsOpen Ω) (hConn : IsConnected Ω)
    {g : CalderonN.MetricField (m+1)} (hg : CalderonN.SmoothMetric Ω g)
    {G : Y × Y → ℝ} (hG : CalderonN.GreenGerm Ω g G)
    (P : Y) (hP : P ∈ Ω)
    (Kcap Kobs : Compacts Y)
    (hKcapΩ : (Kcap : Set Y) ⊆ Ω) (hKobsΩ : (Kobs : Set Y) ⊆ Ω)
    (hKobsP : (Kobs : Set Y) ∈ 𝓝 P) (hPKcap : P ∉ (Kcap : Set Y))
    {V : Set Y} (hV : IsOpen V) (hVne : V.Nonempty)
    (hVKcap : V ⊆ (Kcap : Set Y))
    (hSmooth : ∀ (K : Compacts Y), (K : Set Y) ⊆ Ω →
      ∀ a : 𝓓_{K}(Y,ℝ), ContDiffOn ℝ ∞ (compactKernelPotential K G a) Ω) :
    ∃ (f : Fin (m+1) → 𝓓_{Kcap}(Y,ℝ)) (e : OpenPartialHomeomorph Y Y),
      P ∈ e.source ∧ e.source ⊆ Ω \ (Kcap : Set Y) ∧
      (∀ x ∈ e.source, ∀ i, e x i = compactKernelPotential Kcap G (f i) x) ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      CalderonN.SmoothMetric e.target (CalderonN.pullbackMetric g e.symm) ∧
      CalderonN.HarmonicCoordinates e.target (CalderonN.pullbackMetric g e.symm) ∧
      (∀ a : 𝓓_{Kcap}(Y,ℝ), CalderonN.Harmonic e.target
        (CalderonN.pullbackMetric g e.symm)
        (compactKernelPotential Kcap G a ∘ e.symm)) := by
  obtain ⟨f,e,hPe,heΩ,hEq,he,hes,_⟩ := exists_compact_kernel_source_coordinates
    hn hΩ hConn hg hG P hP Kcap Kobs hKcapΩ hKobsΩ hKobsP hPKcap hV hVne hVKcap hSmooth
  obtain ⟨hg',hH,hS⟩ := compact_kernel_source_chart_harmonic hΩ hg hG Kcap hKcapΩ
    (hSmooth Kcap hKcapΩ) f e heΩ hEq he hes
  exact ⟨f,e,hPe,heΩ,hEq,he,hes,hg',hH,hS⟩

end WeightedCalderon.GreenSource
end
