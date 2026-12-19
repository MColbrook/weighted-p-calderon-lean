module
public import CompactParametricSmoothIntegral
public import SchwartzSliceUniformBounds
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Actual differentiation in the physical variable commutes with the partial
Fourier transform of a smooth compact kernel. Both compact support and the
derivative integral identity are proved from the actual kernel. This supplies
the derivative step for genuine uniform mixed symbol estimates.
Codex AI; pinned Mathlib Schwartz Fourier and dominated
differentiation are attributed and reused through the imported modules. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PartialFourierKernel
open Set MeasureTheory Filter
open WeightedCalderon.CompactParameterIntegral
open scoped SchwartzMap FourierTransform ContDiff
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {P E F : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

def physicalKernelDerivative (K : P × E → F) (q : P × E) : P →L[ℝ] F :=
  (fderiv ℝ K q).comp (ContinuousLinearMap.inl ℝ P E)

theorem physicalKernelDerivative_smooth (K : P × E → F)
    (hKs : ContDiff ℝ ∞ K) : ContDiff ℝ ∞ (physicalKernelDerivative K) := by
  exact (hKs.fderiv_right (m := ∞) (by simp)).clm_comp contDiff_const

theorem physicalKernelDerivative_support_subset (K : P × E → F) :
    Function.support (physicalKernelDerivative K) ⊆ tsupport K := by
  intro q hq
  by_contra hn
  have hzero : fderiv ℝ K q = 0 := by
    by_contra hd
    exact hn ((support_fderiv_subset ℝ) hd)
  exact hq (by simp [physicalKernelDerivative,hzero])

theorem physicalKernelDerivative_hasCompactSupport (K : P × E → F)
    (hKc : HasCompactSupport K) : HasCompactSupport (physicalKernelDerivative K) :=
  hKc.mono' (physicalKernelDerivative_support_subset K)

def partialFourier (K : P × E → F) (hKc : HasCompactSupport K)
    (hKs : ContDiff ℝ ∞ K) (x : P) : 𝓢(E,F) :=
  𝓕 (SchwartzSlices.slice (hKc.toSchwartzMap hKs) x)

theorem partialFourier_integral (K : P × E → F) (hKc : HasCompactSupport K)
    (hKs : ContDiff ℝ ∞ K) (x : P) (ξ : E) :
    partialFourier K hKc hKs x ξ =
      ∫ y : E, Complex.exp (((-2 * Real.pi * inner ℝ y ξ : ℝ) : ℂ) * Complex.I) • K (x,y) := by
  rw [partialFourier,SchwartzMap.fourier_coe,Real.fourier_eq']
  rfl

theorem partialFourier_setIntegral (K : P × E → F) (hKc : HasCompactSupport K)
    (hKs : ContDiff ℝ ∞ K) (C : Set E)
    (hzero : ∀ x y, y ∉ C → K (x,y) = 0) (x : P) (ξ : E) :
    (∫ y in C, Complex.exp (((-2 * Real.pi * inner ℝ y ξ : ℝ) : ℂ) * Complex.I) • K (x,y)) =
      partialFourier K hKc hKs x ξ := by
  rw [partialFourier_integral]
  have hz : ∀ y ∈ (univ : Set E) \ C,
      Complex.exp (((-2 * Real.pi * inner ℝ y ξ : ℝ) : ℂ) * Complex.I) • K (x,y) = 0 := by
    intro y hy
    rw [hzero x y hy.2,smul_zero]
  simpa only [setIntegral_univ] using
    (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (μ := (volume : Measure E)) MeasurableSet.univ (subset_univ C) hz).symm

theorem partialFourier_hasFDerivAt (K : P × E → F) (hKc : HasCompactSupport K)
    (hKs : ContDiff ℝ ∞ K) (x : P) (ξ : E) :
    HasFDerivAt (fun v : P => partialFourier K hKc hKs v ξ)
      (partialFourier (physicalKernelDerivative K)
        (physicalKernelDerivative_hasCompactSupport K hKc)
        (physicalKernelDerivative_smooth K hKs) x ξ) x := by
  let C : Set E := Prod.snd '' tsupport K
  have hC : IsCompact C := hKc.image continuous_snd
  let phase : E → ℂ := fun y =>
    Complex.exp (((-2 * Real.pi * inner ℝ y ξ : ℝ) : ℂ) * Complex.I)
  have hphase : ContDiff ℝ ∞ phase := by
    have hr : ContDiff ℝ ∞ (fun y : E => -2 * Real.pi * inner ℝ y ξ) :=
      contDiff_const.mul (contDiff_id.inner ℝ contDiff_const)
    exact ((Complex.ofRealCLM.contDiff.comp hr).mul contDiff_const).cexp
  let f : P → E → F := fun v y => phase y • K (v,y)
  have hf : ContDiff ℝ ∞ (Function.uncurry f) :=
    (hphase.comp contDiff_snd).smul hKs
  have hzero : ∀ v y, y ∉ C → K (v,y) = 0 := by
    intro v y hy
    apply image_eq_zero_of_notMem_tsupport
    exact fun hq => hy ⟨(v,y),hq,rfl⟩
  have hzeroD : ∀ v y, y ∉ C → physicalKernelDerivative K (v,y) = 0 := by
    intro v y hy
    by_contra hd
    exact hy ⟨(v,y),physicalKernelDerivative_support_subset K hd,rfl⟩
  have hvalue : (fun v : P => ∫ y in C, f v y) =
      (fun v : P => partialFourier K hKc hKs v ξ) := by
    funext v
    exact partialFourier_setIntegral K hKc hKs C hzero v ξ
  have hD : ∀ v y, parameterDerivative f v y = phase y • physicalKernelDerivative K (v,y) := by
    intro v y
    apply (parameterDerivative_hasFDerivAt f hf v y).unique
    exact (parameterDerivative_hasFDerivAt
      (fun v y => K (v,y)) hKs v y).const_smul (phase y)
  have hderivative : (∫ y in C, parameterDerivative f x y) =
      partialFourier (physicalKernelDerivative K)
        (physicalKernelDerivative_hasCompactSupport K hKc)
        (physicalKernelDerivative_smooth K hKs) x ξ := by
    simp_rw [hD]
    exact partialFourier_setIntegral (physicalKernelDerivative K)
      (physicalKernelDerivative_hasCompactSupport K hKc)
      (physicalKernelDerivative_smooth K hKs) C hzeroD x ξ
  have hi := compact_parametric_integral_hasFDerivAt f hf C hC x
  rw [hvalue,hderivative] at hi
  exact hi

end WeightedCalderon.PartialFourierKernel
