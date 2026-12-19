module

public import SourceChartSecondJetRange
public import CompactKernelHarmonicCoordinates

/-! Actual finite compact-source harmonic coordinates and a genuine full
trace-free Hessian basis for one Green background. Original ordinary
physical source labels are retained. The coordinate chart, metric, PDE,
original jet range, coordinate jet transport and finite frame are all
constructed from genuine metric/Green/source-smoothness data.
No harmonic chart, Hessian-span or native inverse certificate is assumed.
Reuses pinned BSD-3-Clause OpenAICalderon source-jet/Hessian calculus and
the separately checked actual ordinary Green range.
Author: Codex AI. -/

@[expose] public section
noncomputable section
namespace WeightedCalderon.GreenSource

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions Topology
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {m : ℕ}
local notation "Y" => CalderonN.X (m+1)

theorem exists_compact_kernel_harmonic_hessian_frame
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
    ∃ (f : Fin (m+1) → 𝓓_{Kcap}(Y,ℝ)) (e : OpenPartialHomeomorph Y Y)
      (k : ℕ) (a : Fin k → 𝓓_{Kcap}(Y,ℝ)),
      P ∈ e.source ∧ e.source ⊆ Ω \ (Kcap : Set Y) ∧
      (∀ x ∈ e.source, ∀ i, e x i = compactKernelPotential Kcap G (f i) x) ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      CalderonN.SmoothMetric e.target (CalderonN.pullbackMetric g e.symm) ∧
      CalderonN.HarmonicCoordinates e.target (CalderonN.pullbackMetric g e.symm) ∧
      (∀ b : 𝓓_{Kcap}(Y,ℝ), CalderonN.Harmonic e.target
        (CalderonN.pullbackMetric g e.symm)
        (compactKernelPotential Kcap G b ∘ e.symm)) ∧
      LinearIndependent ℝ
        (fun i => CalderonN.hessian (compactKernelPotential Kcap G (a i) ∘ e.symm) (e P)) ∧
      (∀ H : CalderonN.Mat (m+1),
        H ∈ Submodule.span ℝ (range fun i =>
          CalderonN.hessian (compactKernelPotential Kcap G (a i) ∘ e.symm) (e P)) ↔
          H.transpose = H ∧
            (((CalderonN.pullbackMetric g e.symm) (e P))⁻¹ * H).trace = 0) := by
  obtain ⟨f,e,hPe,heΩ,hEq,he,hes,hMetric,hCoord,hSource⟩ :=
    exists_compact_kernel_harmonic_coordinates hn hΩ hConn hg hG P hP
      Kcap Kobs hKcapΩ hKobsΩ hKobsP hPKcap hV hVne hVKcap hSmooth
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
  exact ⟨f,e,k,a,hPe,heΩ,hEq,he,hes,hMetric,hCoord,hSource,hLI,hSpan⟩

end WeightedCalderon.GreenSource
end
