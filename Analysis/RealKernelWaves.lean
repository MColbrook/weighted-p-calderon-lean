module

public import SmoothKernelWaves

/-!
# Real smoothing quadratic forms on the two real parts of a complex wave

Every Fubini/real-part/additivity passage is justified by actual integrability
from genuine smooth compact amplitudes. The final bound is for the literal
sum of the two real kernel quadratic forms, as in measured native waves.
No physical DN/kernel identification or smoothing-kernel existence is assumed
by the integral algebra. Author: Codex AI. Reuses
Mathlib Bochner real-part transport and the attributed preceding kernel proofs.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace WeightedCalderon.BoundaryRapid

open MeasureTheory
open scoped ContDiff InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

set_option backward.isDefEq.respectTransparency false

def realKernelQuadratic (κ : E × E → ℝ) (f : E → ℝ) : ℝ :=
  ∫ x, ∫ y, κ (x,y) * f y * f x

theorem complexKernelIntegrand_integrable (κ : E × E → ℂ) (hκ : ContDiff ℝ ∞ κ)
    (f : E → ℂ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    Integrable (localizedComplexKernel κ f) (volume.prod volume) :=
  (localizedComplexKernel_smooth κ hκ f hf).continuous.integrable_of_hasCompactSupport
    (localizedComplexKernel_compact κ f hc)

theorem complexKernelQuadratic_eq_integral (κ : E × E → ℂ) (hκ : ContDiff ℝ ∞ κ)
    (f : E → ℂ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    complexKernelQuadratic κ f = ∫ q : E × E, localizedComplexKernel κ f q ∂(volume.prod volume) :=
  (integral_prod (localizedComplexKernel κ f) (complexKernelIntegrand_integrable κ hκ f hf hc)).symm

theorem realKernelIntegrand_integrable (κ : E × E → ℝ) (hκ : ContDiff ℝ ∞ κ)
    (f : E → ℝ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    Integrable (fun q : E × E ↦ κ q * f q.2 * f q.1) (volume.prod volume) := by
  let κC : E × E → ℂ := fun q ↦ κ q
  let fC : E → ℂ := fun x ↦ f x
  have hκC : ContDiff ℝ ∞ κC := Complex.ofRealCLM.contDiff.comp hκ
  have hfC : ContDiff ℝ ∞ fC := Complex.ofRealCLM.contDiff.comp hf
  have hcC : HasCompactSupport fC := hc.comp_left (show ((0 : ℝ) : ℂ) = 0 from rfl)
  have hJ := complexKernelIntegrand_integrable κC hκC fC hfC hcC
  apply hJ.re.congr
  apply Filter.Eventually.of_forall
  intro q
  simp [localizedComplexKernel,κC,fC]

theorem realKernelQuadratic_re_im (κ : E × E → ℝ) (hκ : ContDiff ℝ ∞ κ)
    (f : E → ℂ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    realKernelQuadratic κ (fun x ↦ (f x).re) + realKernelQuadratic κ (fun x ↦ (f x).im) =
      (complexKernelQuadratic (fun q ↦ (κ q : ℂ)) f).re := by
  have hκC : ContDiff ℝ ∞ (fun q ↦ (κ q : ℂ)) := Complex.ofRealCLM.contDiff.comp hκ
  have hRe : ContDiff ℝ ∞ (fun x ↦ (f x).re) := Complex.reCLM.contDiff.comp hf
  have hIm : ContDiff ℝ ∞ (fun x ↦ (f x).im) := Complex.imCLM.contDiff.comp hf
  have hcRe : HasCompactSupport (fun x ↦ (f x).re) := hc.comp_left (show (0 : ℂ).re = 0 from rfl)
  have hcIm : HasCompactSupport (fun x ↦ (f x).im) := hc.comp_left (show (0 : ℂ).im = 0 from rfl)
  have hR := realKernelIntegrand_integrable κ hκ (fun x ↦ (f x).re) hRe hcRe
  have hI := realKernelIntegrand_integrable κ hκ (fun x ↦ (f x).im) hIm hcIm
  have hJ := complexKernelIntegrand_integrable (fun q ↦ (κ q : ℂ)) hκC f hf hc
  change (∫ x, ∫ y, κ (x,y) * (f y).re * (f x).re) +
    (∫ x, ∫ y, κ (x,y) * (f y).im * (f x).im) = _
  rw [← integral_prod _ hR, ← integral_prod _ hI,
    complexKernelQuadratic_eq_integral _ hκC f hf hc]
  have hre : (∫ q : E × E, localizedComplexKernel (fun z ↦ (κ z : ℂ)) f q ∂(volume.prod volume)).re =
      ∫ q : E × E, (localizedComplexKernel (fun z ↦ (κ z : ℂ)) f q).re ∂(volume.prod volume) :=
    (Complex.reCLM.integral_comp_comm hJ).symm
  rw [hre, ← integral_add hR hI]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro q
  simp [localizedComplexKernel, Complex.mul_re, Complex.mul_im]
  <;> ring

theorem complexBoundaryWave_smooth (a : E → ℂ) (ha : ContDiff ℝ ∞ a) (ξ : E) (h : ℝ) :
    ContDiff ℝ ∞ (complexBoundaryWave a ξ h) := by
  have hphase : ContDiff ℝ ∞ (fun x : E ↦
      Complex.exp (((⟪x,ξ⟫_ℝ / h : ℝ) : ℂ) * Complex.I)) := by
    have hr : ContDiff ℝ ∞ (fun x : E ↦ ⟪x,ξ⟫_ℝ / h) :=
      (contDiff_id.inner ℝ contDiff_const).div_const h
    exact ((Complex.ofRealCLM.contDiff.comp hr).mul contDiff_const).cexp
  exact hphase.mul ha

theorem complexBoundaryWave_compact (a : E → ℂ) (hc : HasCompactSupport a) (ξ : E) (h : ℝ) :
    HasCompactSupport (complexBoundaryWave a ξ h) := hc.mul_left

theorem real_smoothing_wave_quadratic_rapid (κ : E × E → ℝ) (hκ : ContDiff ℝ ∞ κ)
    (a : E → ℂ) (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) (ξ : E) (hξ : ξ ≠ 0) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h →
      |realKernelQuadratic κ (fun x ↦ (complexBoundaryWave a ξ h x).re) +
        realKernelQuadratic κ (fun x ↦ (complexBoundaryWave a ξ h x).im)| ≤ C * h ^ N := by
  have hκC : ContDiff ℝ ∞ (fun q ↦ (κ q : ℂ)) := Complex.ofRealCLM.contDiff.comp hκ
  obtain ⟨C,hC,hbound⟩ := smooth_kernel_compact_wave_quadratic_rapid (fun q ↦ (κ q : ℂ)) hκC a ha hc ξ hξ N
  refine ⟨C,hC,fun h hh ↦ ?_⟩
  rw [realKernelQuadratic_re_im κ hκ (complexBoundaryWave a ξ h)
    (complexBoundaryWave_smooth a ha ξ h) (complexBoundaryWave_compact a hc ξ h)]
  exact (Complex.abs_re_le_norm _).trans (hbound h hh)

end WeightedCalderon.BoundaryRapid
