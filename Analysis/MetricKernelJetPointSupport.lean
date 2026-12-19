module

public import LocalGreenJetPairingSupport
public import EuclideanPuncturedContinuation
public import MetricGreenCompactInverse
public import Proof.CalderonPatch.CapGreenAgreement

/-! A true cap-annihilating kernel jet has a genuinely point-supported
continuous transposed inverse. The source pairings are actual metric-volume
integrals of the SAME local GreenGerm. Smoothness of the actual compact
potentials is explicit here and is discharged by the original-weight
source theorems in applications. Neither point support, parameter harmonicity,
unique continuation nor an inverse-regularity record is supplied.

Proof reuse: pinned BSD-3-Clause OpenAICalderon PointLaplaceOrder,
PuncturedJetContinuation and weighted test separation. The local Euclidean
assembly uses the separately authored actual Green parameter-jet and compact
pairing proofs and the actual constructed continuous transpose.
Author: Codex AI. -/

@[expose] public section
noncomputable section
namespace WeightedCalderon.GreenSource

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions Topology
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {m : ℕ}
local notation "Y" => CalderonN.X (m+1)

theorem exists_metric_cap_annihilator_pointSupported_inverse
    (hn : 2 ≤ m+1) {Ω : Set Y} (hΩ : IsOpen Ω) (hConn : IsConnected Ω)
    {g : CalderonN.MetricField (m+1)} (hg : CalderonN.SmoothMetric Ω g)
    {G : Y × Y → ℝ} (hG : CalderonN.GreenGerm Ω g G)
    (h0 : (0 : Y) ∈ Ω)
    (Kcap Kobs : Compacts Y)
    (hKcapΩ : (Kcap : Set Y) ⊆ Ω) (hKobsΩ : (Kobs : Set Y) ⊆ Ω)
    (h0Kcap : (0 : Y) ∉ (Kcap : Set Y))
    {V : Set Y} (hV : IsOpen V) (hVne : V.Nonempty)
    (hVKcap : V ⊆ (Kcap : Set Y))
    (hScap : ∀ f : 𝓓_{Kcap}(Y,ℝ), ContDiffOn ℝ ∞
      (compactKernelPotential Kcap (metricVolumeTransposeKernel g G) f) Ω)
    (hSobs : ∀ f : 𝓓_{Kobs}(Y,ℝ), ContDiffOn ℝ ∞
      (compactKernelPotential Kobs (metricVolumeTransposeKernel g G) f) Ω)
    (D : CalderonPatch.ScalarSecondJet (m+1) →ₗ[ℝ] ℝ)
    (hAnn : ∀ f : 𝓓_{Kcap}(Y,ℝ),
      D (CalderonPatch.smoothSecondJet hΩ h0
        (compactKernelPotential Kcap (metricVolumeTransposeKernel g G) f)
        (hScap f)) = 0) :
    ∃ W : 𝓓_{Kobs}(Y,ℝ) →L[ℝ] ℝ,
      (∀ f : 𝓓_{Kobs}(Y,ℝ), (f : Y → ℝ) =ᶠ[𝓝 0] 0 → W f = 0) ∧
      ∀ f, W (CalderonPatch.compactLaplace hΩ hKobsΩ hg f) =
        D (CalderonPatch.compactSecondJet f) := by
  let w : Y → ℝ := localGreenParameterJet hΩ hg hG 0 h0 (-D)
  have hw : CalderonN.Harmonic (Ω \ {0}) g w :=
    greenGerm_harmonic_localGreenParameterJet hΩ hg hG 0 h0 (-D)
  have hVp : V ⊆ Ω \ {0} := by
    intro x hx
    refine ⟨hKcapΩ (hVKcap hx),?_⟩
    intro he
    exact h0Kcap ((mem_singleton_iff.mp he) ▸ hVKcap hx)
  have hzV : EqOn w 0 V := by
    apply CalderonPatch.eqOn_of_weighted_test_pairings
      (ρ := CalderonN.chartVolume g) (a := w) (b := (0 : Y → ℝ))
      hV (subset_univ V)
      ((CalderonN.contDiffOn_metric_volume hg).continuousOn.mono
        (hVKcap.trans hKcapΩ))
      (fun x hx => Real.sqrt_pos.mpr (hg.2 x (hKcapΩ (hVKcap hx))).det_pos)
      (hw.1.continuousOn.mono hVp) continuousOn_const
    intro φ hφ hφc hφV
    let f : 𝓓_{Kcap}(Y,ℝ) :=
      ⟨φ,hφ,fun x hx => image_eq_zero_of_notMem_tsupport
        (fun ht => hx (hVKcap (hφV ht)))⟩
    obtain ⟨O,hO,h0O,_hOΩ,hP,_hI,hPair⟩ :=
      localGreen_jetFunctional_integral_off_pole
        hΩ hg hG Kcap hKcapΩ 0 h0 h0Kcap f (-D)
    have hJet :
        CalderonPatch.smoothSecondJet hO h0O
          (compactKernelPotential Kcap (metricVolumeTransposeKernel g G) f) hP =
        CalderonPatch.smoothSecondJet hΩ h0
          (compactKernelPotential Kcap (metricVolumeTransposeKernel g G) f)
          (hScap f) :=
      CalderonPatch.smoothSecondJet_congr_germ hO hΩ h0O h0 hP (hScap f)
        Filter.EventuallyEq.rfl
    have hInt : (∫ x, (CalderonN.chartVolume g x * f x) * w x) = 0 := by
      rw [← hPair,hJet,LinearMap.neg_apply,hAnn f,neg_zero]
    simpa only [Measure.restrict_univ,Pi.zero_apply,mul_zero,zero_mul,integral_zero] using
      (show (∫ x, φ x * w x * CalderonN.chartVolume g x) = 0 from
        (integral_congr_ae (Eventually.of_forall fun x => by
          change φ x * w x * CalderonN.chartVolume g x =
            (CalderonN.chartVolume g x * φ x) * w x
          ring)).trans hInt)
  have hz : EqOn w 0 (Ω \ {0}) :=
    metric_harmonic_zero_on_punctured_of_open
      hn hΩ hConn 0 hV hVne hVp hg hw hzV
  obtain ⟨W,hW,hInverse⟩ := exists_metric_compact_kernel_transposed_jet
    hΩ hg hG Kobs hKobsΩ h0 hSobs D
  refine ⟨W,?_,hInverse⟩
  intro f hf
  have h0f : (0 : Y) ∉ tsupport (f : Y → ℝ) :=
    notMem_tsupport_iff_eventuallyEq.mpr hf
  obtain ⟨O,hO,h0O,_hOΩ,hP,_hI,hPair⟩ :=
    localGreen_jetFunctional_integral_of_pole_not_support
      hΩ hg hG Kobs hKobsΩ 0 h0 f h0f (-D)
  have hJet :
      CalderonPatch.smoothSecondJet hO h0O
        (compactKernelPotential Kobs (metricVolumeTransposeKernel g G) f) hP =
      CalderonPatch.smoothSecondJet hΩ h0
        (compactKernelPotential Kobs (metricVolumeTransposeKernel g G) f)
        (hSobs f) :=
    CalderonPatch.smoothSecondJet_congr_germ hO hΩ h0O h0 hP (hSobs f)
      Filter.EventuallyEq.rfl
  calc
    W f = -D (CalderonPatch.smoothSecondJet hΩ h0
        (compactKernelPotential Kobs (metricVolumeTransposeKernel g G) f)
        (hSobs f)) := hW f
    _ = (-D) (CalderonPatch.smoothSecondJet hO h0O
        (compactKernelPotential Kobs (metricVolumeTransposeKernel g G) f) hP) := by
      rw [hJet]
      rfl
    _ = ∫ x, (CalderonN.chartVolume g x * f x) * w x := hPair
    _ = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards with x
      change (CalderonN.chartVolume g x * f x) * w x = 0
      by_cases hx : x ∈ tsupport (f : Y → ℝ)
      · have hxp : x ∈ Ω \ {0} :=
          ⟨hKobsΩ (f.tsupport_subset hx),fun he =>
            h0f ((mem_singleton_iff.mp he) ▸ hx)⟩
        have hzero : w x = 0 := hz hxp
        rw [hzero,mul_zero]
      · rw [image_eq_zero_of_notMem_tsupport hx,mul_zero,zero_mul]

end WeightedCalderon.GreenSource
end
