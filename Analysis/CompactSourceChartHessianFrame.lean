module

public import CompactKernelHessianFrame
public import Proof.CalderonPatch.HessianRank

/-! The actual ordinary compact-source full jet range yields a finite Hessian
frame in ANY genuine smooth harmonic chart. The paired source chart construction
supplies that chart and its harmonic coordinate law. The SAME finite source
family spans on one constructed open neighborhood, by true rank persistence.
This abstracts the already checked single-chart proof without altering it.
Reuse: actual ordinary Green jet range, source jet transport and pinned
BSD-3-Clause OpenAICalderon HessianRank. Author: Codex AI primary Codex AI. -/

@[expose] public section
noncomputable section
namespace WeightedCalderon.GreenSource

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions Topology
set_option autoImplicit false
set_option maxHeartbeats 2400000
variable {m : ℕ}
local notation "Y" => CalderonN.X (m+1)

theorem exists_compact_kernel_hessian_frame_in_actual_chart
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
      ∀ a : 𝓓_{K}(Y,ℝ), ContDiffOn ℝ ∞ (compactKernelPotential K G a) Ω)
    (e : OpenPartialHomeomorph Y Y) (hPe : P ∈ e.source)
    (heΩ : e.source ⊆ Ω \ (Kcap : Set Y))
    (he : ContDiffOn ℝ ∞ e e.source) (hes : ContDiffOn ℝ ∞ e.symm e.target)
    (hCoord : CalderonN.HarmonicCoordinates e.target (CalderonN.pullbackMetric g e.symm)) :
    ∃ (k : ℕ) (a : Fin k → 𝓓_{Kcap}(Y,ℝ)),
      LinearIndependent ℝ
        (fun i => CalderonN.hessian (compactKernelPotential Kcap G (a i) ∘ e.symm) (e P)) ∧
      (∀ H : CalderonN.Mat (m+1),
        H ∈ Submodule.span ℝ (range fun i =>
          CalderonN.hessian (compactKernelPotential Kcap G (a i) ∘ e.symm) (e P)) ↔
          H.transpose = H ∧
            (((CalderonN.pullbackMetric g e.symm) (e P))⁻¹ * H).trace = 0) := by
  have heΩ' : e.source ⊆ Ω := heΩ.trans sdiff_subset
  let rows := fun x hx => greenGerm_row_integrable_on_compact hG Kcap hKcapΩ x hx
  let u := compactKernelSourceLinear Kcap G rows
  have hu : ∀ a : 𝓓_{Kcap}(Y,ℝ), ContDiffOn ℝ ∞ (u a) Ω :=
    compactKernelSourceLinear_smooth Kcap G rows (hSmooth Kcap hKcapΩ)
  obtain ⟨J,hJ,hRangeJ⟩ := exists_ordinary_cap_full_secondJet_range_at_point
    hn hΩ hConn hg hG P hP Kcap Kobs hKcapΩ hKobsΩ hKobsP hPKcap hV hVne hVKcap hSmooth
  have hJetEq : CalderonPatch.sourceSecondJet hΩ hP u hu = J.toLinearMap := by
    apply LinearMap.ext
    intro b
    rw [compactKernelSourceLinear_secondJet]
    exact (hJ b).symm
  have hRange : (CalderonPatch.sourceSecondJet hΩ hP u hu).range =
      (CalderonPatch.laplaceOnSecondJet g P).ker := by
    rw [hJetEq]
    exact hRangeJ
  obtain ⟨k,a,hLI,hSpan⟩ := exists_finite_source_hessian_frame_in_smooth_chart
    hΩ hg u hu e heΩ' he hes hPe hRange hCoord
  have hHess (b : 𝓓_{Kcap}(Y,ℝ)) :
      CalderonN.hessian (u b ∘ e.symm) (e P) =
        CalderonN.hessian (compactKernelPotential Kcap G b ∘ e.symm) (e P) := by
    have hJet :
        CalderonPatch.smoothSecondJet e.open_target (e.map_source hPe)
          (u b ∘ e.symm) ((hu b).comp hes (fun x hx => heΩ' (e.map_target hx))) =
        CalderonPatch.smoothSecondJet e.open_target (e.map_source hPe)
          (compactKernelPotential Kcap G b ∘ e.symm)
          ((hSmooth Kcap hKcapΩ b).comp hes (fun x hx => heΩ' (e.map_target hx))) := by
      apply CalderonPatch.smoothSecondJet_congr_germ
      exact Filter.mem_of_superset (e.open_target.mem_nhds (e.map_source hPe))
        (fun x hx => compactKernelSourceLinear_apply Kcap G rows b (e.symm x)
          (heΩ' (e.map_target hx)))
    exact congrArg CalderonPatch.secondJetHessian hJet
  simp only [hHess] at hLI hSpan
  exact ⟨k,a,hLI,hSpan⟩

theorem exists_compact_kernel_hessian_neighborhood_in_actual_chart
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
      ∀ a : 𝓓_{K}(Y,ℝ), ContDiffOn ℝ ∞ (compactKernelPotential K G a) Ω)
    (e : OpenPartialHomeomorph Y Y) (hPe : P ∈ e.source)
    (heΩ : e.source ⊆ Ω \ (Kcap : Set Y))
    (he : ContDiffOn ℝ ∞ e e.source) (hes : ContDiffOn ℝ ∞ e.symm e.target)
    (hCoord : CalderonN.HarmonicCoordinates e.target (CalderonN.pullbackMetric g e.symm)) :
    ∃ (k : ℕ) (a : Fin k → 𝓓_{Kcap}(Y,ℝ)) (B : Set Y),
      LinearIndependent ℝ
        (fun i => CalderonN.hessian (compactKernelPotential Kcap G (a i) ∘ e.symm) (e P)) ∧
      IsOpen B ∧ e P ∈ B ∧ B ⊆ e.target ∧
      (∀ x ∈ B, ∀ H : CalderonN.Mat (m+1),
        H ∈ Submodule.span ℝ (range fun i =>
          CalderonN.hessian (compactKernelPotential Kcap G (a i) ∘ e.symm) x) ↔
          H.transpose = H ∧
            (((CalderonN.pullbackMetric g e.symm) x)⁻¹ * H).trace = 0) := by
  obtain ⟨k,a,hLI,hSpan⟩ := exists_compact_kernel_hessian_frame_in_actual_chart
    hn hΩ hConn hg hG P hP Kcap Kobs hKcapΩ hKobsΩ hKobsP hPKcap
      hV hVne hVKcap hSmooth e hPe heΩ he hes hCoord
  have heΩ' : e.source ⊆ Ω := heΩ.trans sdiff_subset
  have hgs : CalderonN.SmoothMetric e.source g :=
    ⟨fun i j => (hg.1 i j).mono heΩ',fun x hx => hg.2 x (heΩ' hx)⟩
  have hJac : ∀ x ∈ e.target, (CalderonN.coordinateJacobian e.symm x).det ≠ 0 :=
    fun x hx => CalderonN.coordinateJacobian_det_ne_zero
      (fderiv_bijective_of_smooth_local_chart hes he hx)
  have hMetric := smoothMetric_pullbackMetric_of_contDiffOn
    e.open_target hg hes (fun x hx => heΩ' (e.map_target hx)) hJac
  have hSource (b : 𝓓_{Kcap}(Y,ℝ)) :
      CalderonN.Harmonic e.target (CalderonN.pullbackMetric g e.symm)
        (compactKernelPotential Kcap G b ∘ e.symm) := by
    have hh := ordinary_compactPotential_harmonic_off_compact
      hΩ hg hG Kcap hKcapΩ b (hSmooth Kcap hKcapΩ b)
    have has : CalderonN.Harmonic e.source g (compactKernelPotential Kcap G b) :=
      ⟨hh.1.mono heΩ,fun x hx => hh.2 x (heΩ hx)⟩
    exact WeightedCalderon.ConductivityMetric.harmonic_pullback_of_contDiffOn
      e.open_source e.open_target g hgs e.symm hes
      (fun x hx => e.map_target hx) hJac _ has
  obtain ⟨B,hB,hz,hBt,hSpanB⟩ :=
    CalderonPatch.exists_harmonic_hessianSpanning_neighborhood e.open_target (e.map_source hPe)
      hMetric hCoord (fun i => hSource (a i)) hLI hSpan
  exact ⟨k,a,B,hLI,hB,hz,hBt,hSpanB⟩

end WeightedCalderon.GreenSource
end
