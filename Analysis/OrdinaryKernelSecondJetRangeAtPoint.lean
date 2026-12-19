module

public import MetricDensitySourceEquiv
public import MetricKernelSecondJetRangeAtPoint

/-! Full second-jet range for the ORDINARY Lebesgue-source kernel family.
Actual metric-density multiplication is an invertible operation on genuine
compact smooth sources, so it leaves the source jet range unchanged.
The ordinary-source jet CLM is constructed independently by genuine row L1
and the proved derivative uniform-boundedness theorem; continuity of the
source equivalence is not assumed.

This preserves the common physical source labels needed for paired
backgrounds. Reuses pinned BSD-3-Clause OpenAICalderon source-jet calculus,
Mathlib compact local integrability and the separately reviewed actual
kernel/metric/translation proofs. New assembly: Codex AI. -/

@[expose] public section
noncomputable section
namespace WeightedCalderon.GreenSource

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions Topology
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {m : ℕ}
local notation "Y" => CalderonN.X (m+1)

theorem greenGerm_row_integrable_on_compact
    {Ω : Set Y} {g : CalderonN.MetricField (m+1)} {G : Y × Y → ℝ}
    (hG : CalderonN.GreenGerm Ω g G)
    (K : Compacts Y) (hKΩ : (K : Set Y) ⊆ Ω)
    (P : Y) (hP : P ∈ Ω) :
    IntegrableOn (fun y => G (P,y)) (K : Set Y) := by
  have hi := (hG.2.2 P hP).1.integrableOn_compact_subset hKΩ K.isCompact
  apply hi.congr
  filter_upwards [ae_restrict_mem K.isCompact.isClosed.measurableSet] with y hy
  by_cases he : y = P
  · rw [he]
  · exact hG.2.1 (y,P) ⟨hKΩ hy,hP,he⟩

theorem exists_ordinary_cap_full_secondJet_range_at_point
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
      ∀ f : 𝓓_{K}(Y,ℝ), ContDiffOn ℝ ∞ (compactKernelPotential K G f) Ω) :
    ∃ J : 𝓓_{Kcap}(Y,ℝ) →L[ℝ] CalderonPatch.ScalarSecondJet (m+1),
      (∀ f, J f = CalderonPatch.smoothSecondJet hΩ hP
        (compactKernelPotential Kcap G f) (hSmooth Kcap hKcapΩ f)) ∧
      J.toLinearMap.range = (CalderonPatch.laplaceOnSecondJet g P).ker := by
  have hMetric : ∀ (K : Compacts Y), (K : Set Y) ⊆ Ω →
      ∀ f : 𝓓_{K}(Y,ℝ), ContDiffOn ℝ ∞
        (compactKernelPotential K (metricVolumeTransposeKernel g G) f) Ω :=
    fun K hK f => metric_compact_kernel_potential_smooth_of_unweighted
      hΩ hg hG K hK (hSmooth K hK) f
  obtain ⟨Jm,hJm,hRm⟩ := exists_metric_cap_full_secondJet_range_at_point
    hn hΩ hConn hg hG P hP Kcap Kobs hKcapΩ hKobsΩ hKobsP hPKcap hV hVne hVKcap
    hMetric
  obtain ⟨J,hJ⟩ := exists_compact_kernel_second_jet_evaluation Kcap G hΩ
    (fun x hx => greenGerm_row_integrable_on_compact hG Kcap hKcapΩ x hx)
    (hSmooth Kcap hKcapΩ) hP
  let E := metricDensitySourceEquiv hΩ hg Kcap hKcapΩ
  have hComp (f : 𝓓_{Kcap}(Y,ℝ)) : Jm f = J (E f) := by
    rw [hJm,hJ]
    apply CalderonPatch.smoothSecondJet_congr_germ hΩ hΩ hP hP
    exact Filter.mem_of_superset (hΩ.mem_nhds hP) (fun x hx =>
      metric_compact_kernel_potential_eq_density_source hΩ hg hG Kcap hKcapΩ f x hx)
  refine ⟨J,hJ,?_⟩
  have hRanges : J.toLinearMap.range = Jm.toLinearMap.range := by
    ext v
    constructor
    · rintro ⟨f,hf⟩
      refine ⟨E.symm f,?_⟩
      change Jm (E.symm f) = v
      rw [hComp,E.apply_symm_apply]
      exact hf
    · rintro ⟨f,hf⟩
      refine ⟨E f,?_⟩
      change J (E f) = v
      rw [← hComp]
      exact hf
  exact hRanges.trans hRm

end WeightedCalderon.GreenSource
end
