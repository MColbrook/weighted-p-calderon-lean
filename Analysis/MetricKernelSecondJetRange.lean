module

public import MetricKernelJetPointSupport
public import LocalGreenPotentialHarmonic

/-! The ACTUAL metric-volume compact-source kernel jets span the full
harmonic second-jet hyperplane. This uses the genuine local Green germ,
actual smooth source potentials and the proved compact-source continuity,
off-pole pairing, scalar unique continuation and point-supported elliptic
order calculation. Neither a jet-range/span certificate nor a native
global inverse-regularity record is assumed.

The actual compact supports, nonempty source cap, connected regular observation
region and coordinate point 0 are displayed. Original-weight applications
discharge metric/kernel/potential hypotheses from their actual source results.
Attribution: pinned BSD-3-Clause OpenAICalderon PointLaplaceOrder and
PointwiseSmoothFamilyJets, through separately checked local kernel proofs.
New local assembly: Codex AI. -/

@[expose] public section
noncomputable section
namespace WeightedCalderon.GreenSource

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions Topology
set_option autoImplicit false
set_option maxHeartbeats 600000
variable {m : ℕ}
local notation "Y" => CalderonN.X (m+1)

theorem exists_metric_cap_full_secondJet_range
    (hn : 2 ≤ m+1) {Ω : Set Y} (hΩ : IsOpen Ω) (hConn : IsConnected Ω)
    {g : CalderonN.MetricField (m+1)} (hg : CalderonN.SmoothMetric Ω g)
    {G : Y × Y → ℝ} (hG : CalderonN.GreenGerm Ω g G)
    (h0 : (0 : Y) ∈ Ω)
    (Kcap Kobs : Compacts Y)
    (hKcapΩ : (Kcap : Set Y) ⊆ Ω) (hKobsΩ : (Kobs : Set Y) ⊆ Ω)
    (hKobs0 : (Kobs : Set Y) ∈ 𝓝 0)
    (h0Kcap : (0 : Y) ∉ (Kcap : Set Y))
    {V : Set Y} (hV : IsOpen V) (hVne : V.Nonempty)
    (hVKcap : V ⊆ (Kcap : Set Y))
    (hScap : ∀ f : 𝓓_{Kcap}(Y,ℝ), ContDiffOn ℝ ∞
      (compactKernelPotential Kcap (metricVolumeTransposeKernel g G) f) Ω)
    (hSobs : ∀ f : 𝓓_{Kobs}(Y,ℝ), ContDiffOn ℝ ∞
      (compactKernelPotential Kobs (metricVolumeTransposeKernel g G) f) Ω) :
    ∃ J : 𝓓_{Kcap}(Y,ℝ) →L[ℝ] CalderonPatch.ScalarSecondJet (m+1),
      (∀ f, J f = CalderonPatch.smoothSecondJet hΩ h0
        (compactKernelPotential Kcap (metricVolumeTransposeKernel g G) f)
        (hScap f)) ∧
      J.toLinearMap.range = (CalderonPatch.laplaceOnSecondJet g 0).ker := by
  obtain ⟨J,hJ⟩ := exists_compact_kernel_second_jet_evaluation
    Kcap (metricVolumeTransposeKernel g G) hΩ
    (fun x hx => metric_compact_kernel_integrable hg hG Kcap hKcapΩ x hx)
    hScap h0
  refine ⟨J,hJ,?_⟩
  apply CalderonPatch.range_sourceSecondJet_of_pointSupported_inverses
    hΩ hKobsΩ hKobs0 hg J.toLinearMap
  · intro f
    change CalderonPatch.laplaceOnSecondJet g 0 (J f) = 0
    rw [hJ,CalderonPatch.smoothSecondJet_laplace]
    exact localGreen_compactPotential_laplace_zero_off_compact
      hΩ hg hG Kcap hKcapΩ 0 h0 h0Kcap f
  · intro D hAnn
    exact exists_metric_cap_annihilator_pointSupported_inverse
      hn hΩ hConn hg hG h0 Kcap Kobs hKcapΩ hKobsΩ h0Kcap
      hV hVne hVKcap hScap hSobs D (fun f => by
        rw [← hJ f]
        exact hAnn f)

end WeightedCalderon.GreenSource
end
