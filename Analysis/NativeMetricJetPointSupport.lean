module

public import NativeMetricCompactLaplaceInverse
public import NativeMetricSourceOffDiagonalPairing
public import EuclideanPuncturedContinuation
public import Proof.CalderonPatch.CapGreenAgreement
public import Proof.CalderonPatch.PointLaplaceOrder
public import NativeMetricGreenOffDiagonalPotential
public import NativeMetricGreenHarmonic
public import OffDiagonalJetPairingSupport

/-! Actual native cap annihilators have point-supported continuous transposed inverses. The actual canonical source pairing, derived parameter harmonicity and genuine punctured scalar UCP construct point support; actual compact-Laplace inverse action is retained. No column L1, GreenGerm, source-smoothness, inverse or point-support premise. New AI assembly Codex AI adapts root MetricKernelJetPointSupport (root author disclosed) to native distribution sources; pinned OpenAICalderon BSD-3-Clause CapGreenAgreement and PointLaplaceOrder reused. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open MeasureTheory Set TopologicalSpace Filter
open CalderonN WeightedCalderon.GreenSource
open scoped ENNReal Sobolev ContDiff Distributions Topology
variable {m : ℕ}
local notation "Y" => EuclideanSpace ℝ (Fin (m+1))


theorem exists_native_metric_cap_annihilator_pointSupported_inverse
    (hn : 2 ≤ m+1)
    (S : Opens Y) (g : MetricField (m+1)) (hg : SmoothMetric (S : Set Y) g)
    (T : 𝓓'(nativeProductDomain S S,ℝ))
    (hT : ∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),
      T (nativeFirstVariableMetricNegativeTestCLM (Nat.succ_pos m) S S g hg Ψ) =
        ∫ x, Ψ (x,x)*chartVolume g x ∂volume.restrict (S : Set Y))
    (hSym : ∀ Ψ : 𝓓(nativeProductDomain S S,ℝ), T Ψ = T (nativeProductTestSwap S S Ψ))
    (G : Y × Y → ℝ) (hG : ContDiffOn ℝ ∞ G (OffDiagonal (S : Set Y)))
    (hToff : T.comp (TestFunction.monoCLM ℝ :
        𝓓(nativeOffDiagonalDomain S,ℝ) →L[ℝ] 𝓓(nativeProductDomain S S,ℝ)) =
      Distribution.ofFun (nativeOffDiagonalDomain S)
        (fun z : Y × Y => chartVolume g z.1*G z*chartVolume g z.2)
        (volume.restrict (nativeOffDiagonalDomain S : Set (Y × Y))) ⊤)

    (hConn : IsConnected (S : Set Y)) (h0 : (0 : Y) ∈ (S : Set Y))
    (Kcap Kobs : Compacts Y)
    (hKcapS : (Kcap : Set Y) ⊆ (S : Set Y))
    (hKobsS : (Kobs : Set Y) ⊆ (S : Set Y))
    (h0Kcap : (0 : Y) ∉ (Kcap : Set Y))
    {V : Set Y} (hV : IsOpen V) (hVne : V.Nonempty)
    (hVKcap : V ⊆ (Kcap : Set Y))
    (D : CalderonPatch.ScalarSecondJet (m+1) →ₗ[ℝ] ℝ)
    (hAnn : ∀ f : 𝓓_{Kcap}(Y,ℝ),
      D (CalderonPatch.smoothSecondJet S.isOpen h0
        (nativeMetricGreenSourcePotential (Nat.succ_pos m) S g hg T hT
          (TestFunction.ofSupportedIn hKcapS f))
        (nativeMetricGreenSourcePotential_smooth (Nat.succ_pos m) S g hg T hT _)) = 0) :
    ∃ W : 𝓓_{Kobs}(Y,ℝ) →L[ℝ] ℝ,
      (∀ f : 𝓓_{Kobs}(Y,ℝ), (f : Y → ℝ) =ᶠ[𝓝 0] 0 → W f = 0) ∧
      ∀ f, W (CalderonPatch.compactLaplace S.isOpen hKobsS hg f) =
        D (CalderonPatch.compactSecondJet f) := by
  let hHK := native_metric_green_offDiagonal_harmonic_kernel
    (Nat.succ_pos m) S g hg T hT hSym G hG hToff
  let w : Y → ℝ := offDiagonalParameterJet S.isOpen hg hHK 0 h0 (-D)
  have hw : Harmonic ((S : Set Y) \ {0}) g w :=
    offDiagonal_harmonic_parameterJet S.isOpen hg hHK 0 h0 (-D)
  have hVp : V ⊆ (S : Set Y) \ {0} := by
    intro x hx
    refine ⟨hKcapS (hVKcap hx),?_⟩
    intro he
    exact h0Kcap ((mem_singleton_iff.mp he) ▸ hVKcap hx)
  have hzV : EqOn w 0 V := by
    apply CalderonPatch.eqOn_of_weighted_test_pairings
      (ρ := chartVolume g) (a := w) (b := (0 : Y → ℝ))
      hV (subset_univ V)
      ((contDiffOn_metric_volume hg).continuousOn.mono
        (hVKcap.trans hKcapS))
      (fun x hx => Real.sqrt_pos.mpr (hg.2 x (hKcapS (hVKcap hx))).det_pos)
      (hw.1.continuousOn.mono hVp) continuousOn_const
    intro φ hφ hφc hφV
    let f : 𝓓_{Kcap}(Y,ℝ) :=
      ⟨φ,hφ,fun x hx => image_eq_zero_of_notMem_tsupport
        (fun ht => hx (hVKcap (hφV ht)))⟩
    have h0f : (0 : Y) ∉ tsupport (f : Y → ℝ) :=
      fun h => h0Kcap (f.tsupport_subset h)
    obtain ⟨_hI,hPair⟩ := native_metric_source_secondJet_integral_off_support
      S g hg T hT hSym G hG hToff Kcap hKcapS 0 h0 f h0f (-D)
    have hInt : (∫ x, (chartVolume g x*f x)*w x) = 0 := by
      rw [← hPair,LinearMap.neg_apply,hAnn f,neg_zero]
    simpa only [Measure.restrict_univ,Pi.zero_apply,mul_zero,zero_mul,integral_zero] using
      (show (∫ x, φ x*w x*chartVolume g x) = 0 from
        (integral_congr_ae (Eventually.of_forall fun x => by
          change φ x*w x*chartVolume g x = (chartVolume g x*φ x)*w x
          ring)).trans hInt)
  have hz : EqOn w 0 ((S : Set Y) \ {0}) :=
    metric_harmonic_zero_on_punctured_of_open
      hn S.isOpen hConn 0 hV hVne hVp hg hw hzV
  obtain ⟨W,hW,hInverse⟩ := exists_native_metric_source_transposed_jet
    S g hg T hT Kobs hKobsS hSym h0 D
  refine ⟨W,?_,hInverse⟩
  intro f hf
  have h0f : (0 : Y) ∉ tsupport (f : Y → ℝ) :=
    notMem_tsupport_iff_eventuallyEq.mpr hf
  obtain ⟨_hI,hPair⟩ := native_metric_source_secondJet_integral_off_support
    S g hg T hT hSym G hG hToff Kobs hKobsS 0 h0 f h0f (-D)
  calc
    W f = -D (CalderonPatch.smoothSecondJet S.isOpen h0
      (nativeMetricGreenSourcePotential (Nat.succ_pos m) S g hg T hT
        (TestFunction.ofSupportedIn hKobsS f))
      (nativeMetricGreenSourcePotential_smooth (Nat.succ_pos m) S g hg T hT _)) := hW f
    _ = ∫ x, (chartVolume g x*f x)*w x := hPair
    _ = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards with x
      change (chartVolume g x*f x)*w x = 0
      by_cases hx : x ∈ tsupport (f : Y → ℝ)
      · have hxp : x ∈ (S : Set Y) \ {0} :=
          ⟨hKobsS (f.tsupport_subset hx),fun he =>
            h0f ((mem_singleton_iff.mp he) ▸ hx)⟩
        rw [show w x = 0 from hz hxp,mul_zero]
      · rw [image_eq_zero_of_notMem_tsupport hx,mul_zero,zero_mul]

end WeightedCalderon.DistributionRegularity
end
