module

public import NativeMetricSourceFamily
public import NativeMetricGreenOffDiagonalPotential
public import NativeMetricGreenHarmonic
public import OffDiagonalJetPairingSupport

/-! The ACTUAL canonical native Green source potential equals the literal transpose compact kernel potential off its ACTUAL support; genuine native-derived symmetry, off-diagonal representation and true local germs prove the exact jet/source pairing. No column L1 or integral/jet certificate. Codex AI; separately root-authored off-diagonal parameter/integral support and actual transport reused. -/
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

theorem native_metric_source_eq_transpose_compact_potential_off_support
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
    (H : Compacts Y) (hHS : (H : Set Y) ⊆ (S : Set Y)) (f : 𝓓_{H}(Y,ℝ)) :
    EqOn (nativeMetricGreenSourcePotential (Nat.succ_pos m) S g hg T hT (TestFunction.ofSupportedIn hHS f))
      (compactKernelPotential H (metricVolumeTransposeKernel g G) f)
      ((S : Set Y) \ tsupport (f : Y → ℝ)) := by
  have hI := native_metric_kernel_source_integral_off_support S g hg T G hG hToff
    (TestFunction.ofSupportedIn hHS f) _
    (nativeMetricGreenSourcePotential_smooth (Nat.succ_pos m) S g hg T hT _)
    (nativeMetricGreenSourcePotential_reading (Nat.succ_pos m) S g hg T hT _)
  change EqOn _ (fun x => ∫ y, G (x,y)*f y*chartVolume g y)
    ((S : Set Y) \ tsupport (f : Y → ℝ)) at hI
  intro x hx
  rw [hI hx,compact_kernel_potential_eq_integral]
  apply integral_congr_ae
  filter_upwards with y
  change G (x,y)*f y*chartVolume g y = (G (y,x)*chartVolume g y)*f y
  by_cases hy : y ∈ tsupport (f : Y → ℝ)
  · have hyS := hHS (f.tsupport_subset hy)
    have hxy : x ≠ y := fun he => hx.2 (he.symm ▸ hy)
    rw [native_metric_green_offDiagonal_symmetry S g hg T hSym G hG hToff x hx.1 y hyS hxy]
    ring
  · rw [image_eq_zero_of_notMem_tsupport hy,mul_zero,mul_zero,zero_mul]

theorem native_metric_source_secondJet_integral_off_support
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
    (H : Compacts Y) (hHS : (H : Set Y) ⊆ (S : Set Y))
    (q : Y) (hq : q ∈ (S : Set Y)) (f : 𝓓_{H}(Y,ℝ))
    (hqf : q ∉ tsupport (f : Y → ℝ))
    (D : CalderonPatch.ScalarSecondJet (m+1) →ₗ[ℝ] ℝ) :
    let hHK := native_metric_green_offDiagonal_harmonic_kernel
      (Nat.succ_pos m) S g hg T hT hSym G hG hToff
    Integrable (fun y => (chartVolume g y*f y) *
      offDiagonalParameterJet S.isOpen hg hHK q hq D y) ∧
    D (CalderonPatch.smoothSecondJet S.isOpen hq
      (nativeMetricGreenSourcePotential (Nat.succ_pos m) S g hg T hT
        (TestFunction.ofSupportedIn hHS f))
      (nativeMetricGreenSourcePotential_smooth (Nat.succ_pos m) S g hg T hT _)) =
      ∫ y, (chartVolume g y*f y) *
        offDiagonalParameterJet S.isOpen hg hHK q hq D y := by
  dsimp only
  let hHK := native_metric_green_offDiagonal_harmonic_kernel
    (Nat.succ_pos m) S g hg T hT hSym G hG hToff
  obtain ⟨V,hV,hqV,hVS,hP,hInt,hPair⟩ :=
    offDiagonal_jetFunctional_integral_of_pole_not_support S.isOpen hg hHK
      H hHS q hq f hqf D
  refine ⟨hInt,?_⟩
  have heq := native_metric_source_eq_transpose_compact_potential_off_support
    S g hg T hT hSym G hG hToff H hHS f
  have hnear :
      nativeMetricGreenSourcePotential (Nat.succ_pos m) S g hg T hT
        (TestFunction.ofSupportedIn hHS f) =ᶠ[𝓝 q]
        compactKernelPotential H (metricVolumeTransposeKernel g G) f := by
    filter_upwards [(S.isOpen.sdiff (isClosed_tsupport (f : Y → ℝ))).mem_nhds
      ⟨hq,hqf⟩] with x hx
    exact heq hx
  have hj := CalderonPatch.smoothSecondJet_congr_germ S.isOpen hV hq hqV
    (nativeMetricGreenSourcePotential_smooth (Nat.succ_pos m) S g hg T hT
      (TestFunction.ofSupportedIn hHS f)) hP hnear
  exact (congrArg D hj).trans hPair

end WeightedCalderon.DistributionRegularity
end
