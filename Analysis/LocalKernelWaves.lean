module

public import SupportedSmoothExtension
public import RealKernelWaves

/-!
# Actual smooth chart kernels on compactly supported waves

Only smoothness on the open chart and actual vanishing outside a compact
subset of that chart are required. Local zero germs give genuine global
smoothness of the joint integrands, and hence integrability and Fourier
decay. No extension-regularity, DN representation or kernel-existence
certificate is included. Author: Codex AI; reuses
the attributed Mathlib Fourier, Fubini and compact-support proofs.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace WeightedCalderon.BoundaryRapid

open MeasureTheory Set
open scoped ContDiff InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

set_option backward.isDefEq.respectTransparency false

theorem localizedComplexKernel_smooth_compact_of_local
    (U K : Set E) (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (κ : E × E → ℂ) (hκ : ContDiffOn ℝ ∞ κ (U ×ˢ U))
    (a : E → ℂ) (ha : ContDiffOn ℝ ∞ a U) (hz : ∀ x ∉ K, a x = 0) :
    ContDiff ℝ ∞ (localizedComplexKernel κ a) ∧
      HasCompactSupport (localizedComplexKernel κ a) := by
  have ha1 : ContDiffOn ℝ ∞ (fun q : E × E ↦ a q.1) (U ×ˢ U) :=
    ha.comp contDiff_fst.contDiffOn (fun _ hq ↦ hq.1)
  have ha2 : ContDiffOn ℝ ∞ (fun q : E × E ↦ a q.2) (U ×ˢ U) :=
    ha.comp contDiff_snd.contDiffOn (fun _ hq ↦ hq.2)
  have hstar : ContDiffOn ℝ ∞ (fun q : E × E ↦ star (a q.1)) (U ×ˢ U) :=
    RCLike.conjCLE.contDiff.comp_contDiffOn ha1
  have hloc : ContDiffOn ℝ ∞ (localizedComplexKernel κ a) (U ×ˢ U) :=
    (hκ.mul ha2).mul hstar
  apply smooth_compact_of_smoothOn_zero_off_compact (U ×ˢ U) (K ×ˢ K)
    (hU.prod hU) (hK.prod hK) (fun _ hq ↦ ⟨hKU hq.1,hKU hq.2⟩)
    (localizedComplexKernel κ a) hloc
  intro q hq
  by_cases hx : q.1 ∈ K
  · have hy : q.2 ∉ K := fun hy ↦ hq ⟨hx,hy⟩
    simp [localizedComplexKernel,hz q.2 hy]
  · simp [localizedComplexKernel,hz q.1 hx]

theorem local_smoothing_wave_quadratic_rapid
    (U K : Set E) (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (κ : E × E → ℂ) (hκ : ContDiffOn ℝ ∞ κ (U ×ˢ U))
    (a : E → ℂ) (ha : ContDiffOn ℝ ∞ a U) (hz : ∀ x ∉ K, a x = 0)
    (ξ : E) (hξ : ξ ≠ 0) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h →
      ‖complexKernelQuadratic κ (complexBoundaryWave a ξ h)‖ ≤ C * h ^ N := by
  obtain ⟨hs,hc⟩ := localizedComplexKernel_smooth_compact_of_local U K hU hK hKU κ hκ a ha hz
  obtain ⟨C,hC,hbound⟩ := smooth_compact_double_oscillatory_rapid
    (localizedComplexKernel κ a) hs hc ξ hξ N
  refine ⟨C,hC,fun h hh ↦ ?_⟩
  rw [complexKernelQuadratic_wave_eq_pairedKernelIntegral]
  exact hbound h hh

theorem local_real_kernel_product_integrable
    (U K : Set E) (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (κ : E × E → ℝ) (hκ : ContDiffOn ℝ ∞ κ (U ×ˢ U))
    (f : E → ℝ) (hf : ContDiffOn ℝ ∞ f U) (hz : ∀ x ∉ K, f x = 0) :
    Integrable (fun q : E × E ↦ κ q * f q.2 * f q.1) (volume.prod volume) := by
  have hf1 : ContDiffOn ℝ ∞ (fun q : E × E ↦ f q.1) (U ×ˢ U) :=
    hf.comp contDiff_fst.contDiffOn (fun _ hq ↦ hq.1)
  have hf2 : ContDiffOn ℝ ∞ (fun q : E × E ↦ f q.2) (U ×ˢ U) :=
    hf.comp contDiff_snd.contDiffOn (fun _ hq ↦ hq.2)
  have hloc : ContDiffOn ℝ ∞ (fun q : E × E ↦ κ q * f q.2 * f q.1) (U ×ˢ U) :=
    (hκ.mul hf2).mul hf1
  have hzero : ∀ q ∉ K ×ˢ K, κ q * f q.2 * f q.1 = 0 := by
    intro q hq
    by_cases hx : q.1 ∈ K
    · have hy : q.2 ∉ K := fun hy ↦ hq ⟨hx,hy⟩
      simp [hz q.2 hy]
    · simp [hz q.1 hx]
  obtain ⟨hs,hc⟩ := smooth_compact_of_smoothOn_zero_off_compact (U ×ˢ U) (K ×ˢ K)
    (hU.prod hU) (hK.prod hK) (fun _ hq ↦ ⟨hKU hq.1,hKU hq.2⟩)
    (fun q : E × E ↦ κ q * f q.2 * f q.1) hloc hzero
  exact hs.continuous.integrable_of_hasCompactSupport hc

theorem realKernelQuadratic_re_im_of_integrable (κ : E × E → ℝ) (f : E → ℂ)
    (hR : Integrable (fun q : E × E ↦ κ q * (f q.2).re * (f q.1).re) (volume.prod volume))
    (hI : Integrable (fun q : E × E ↦ κ q * (f q.2).im * (f q.1).im) (volume.prod volume))
    (hJ : Integrable (localizedComplexKernel (fun q ↦ (κ q : ℂ)) f) (volume.prod volume)) :
    realKernelQuadratic κ (fun x ↦ (f x).re) + realKernelQuadratic κ (fun x ↦ (f x).im) =
      (complexKernelQuadratic (fun q ↦ (κ q : ℂ)) f).re := by
  have hCQ : complexKernelQuadratic (fun q ↦ (κ q : ℂ)) f =
      ∫ q : E × E, localizedComplexKernel (fun q ↦ (κ q : ℂ)) f q ∂(volume.prod volume) :=
    (integral_prod (localizedComplexKernel (fun q ↦ (κ q : ℂ)) f) hJ).symm
  change (∫ x, ∫ y, κ (x,y) * (f y).re * (f x).re) +
    (∫ x, ∫ y, κ (x,y) * (f y).im * (f x).im) = _
  rw [← integral_prod _ hR, ← integral_prod _ hI,hCQ]
  have hre : (∫ q : E × E, localizedComplexKernel (fun z ↦ (κ z : ℂ)) f q ∂(volume.prod volume)).re =
      ∫ q : E × E, (localizedComplexKernel (fun z ↦ (κ z : ℂ)) f q).re ∂(volume.prod volume) :=
    (Complex.reCLM.integral_comp_comm hJ).symm
  rw [hre, ← integral_add hR hI]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro q
  simp [localizedComplexKernel,Complex.mul_re,Complex.mul_im]

theorem local_real_smoothing_wave_quadratic_rapid
    (U K : Set E) (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (κ : E × E → ℝ) (hκ : ContDiffOn ℝ ∞ κ (U ×ˢ U))
    (a : E → ℂ) (ha : ContDiffOn ℝ ∞ a U) (hz : ∀ x ∉ K, a x = 0)
    (ξ : E) (hξ : ξ ≠ 0) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h →
      |realKernelQuadratic κ (fun x ↦ (complexBoundaryWave a ξ h x).re) +
        realKernelQuadratic κ (fun x ↦ (complexBoundaryWave a ξ h x).im)| ≤ C * h ^ N := by
  have hκC : ContDiffOn ℝ ∞ (fun q ↦ (κ q : ℂ)) (U ×ˢ U) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn hκ
  obtain ⟨C,hC,hbound⟩ := local_smoothing_wave_quadratic_rapid U K hU hK hKU
    (fun q ↦ (κ q : ℂ)) hκC a ha hz ξ hξ N
  obtain ⟨has,hac⟩ := smooth_compact_of_smoothOn_zero_off_compact U K hU hK hKU a ha hz
  refine ⟨C,hC,fun h hh ↦ ?_⟩
  let w := complexBoundaryWave a ξ h
  have hws : ContDiff ℝ ∞ w := complexBoundaryWave_smooth a has ξ h
  have hwz : ∀ x ∉ K, w x = 0 := by
    intro x hx
    simp [w,complexBoundaryWave,hz x hx]
  have hR := local_real_kernel_product_integrable U K hU hK hKU κ hκ
    (fun x ↦ (w x).re) (Complex.reCLM.contDiff.comp hws).contDiffOn
    (fun x hx ↦ by simp [hwz x hx])
  have hI := local_real_kernel_product_integrable U K hU hK hKU κ hκ
    (fun x ↦ (w x).im) (Complex.imCLM.contDiff.comp hws).contDiffOn
    (fun x hx ↦ by simp [hwz x hx])
  obtain ⟨hjs,hjc⟩ := localizedComplexKernel_smooth_compact_of_local U K hU hK hKU
    (fun q ↦ (κ q : ℂ)) hκC w hws.contDiffOn hwz
  have hJ : Integrable (localizedComplexKernel (fun q ↦ (κ q : ℂ)) w) (volume.prod volume) :=
    hjs.continuous.integrable_of_hasCompactSupport hjc
  rw [realKernelQuadratic_re_im_of_integrable κ w hR hI hJ]
  exact (Complex.abs_re_le_norm _).trans (hbound h hh)

end WeightedCalderon.BoundaryRapid
