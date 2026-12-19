module
public import PhysicalSymbolQuantizationRegularity
public import SmoothKernelSmoothingSymbol

/-! Literal 2*pi Fourier normalization and actual Bochner addition for
the comparison classical symbol plus its smoothing correction.
No integral is manipulated without genuine frequency integrability. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set MeasureTheory CalderonN CalderonPaper
open scoped ContDiff SchwartzMap FourierTransform InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}

theorem smoothing_quantization_frequency_integrable
    (a : X n × X n → ℂ) (ha : OscillatoryKernel.IsSmoothingSymbol a)
    (f : 𝓢(X n,ℂ)) (y : X n) :
    Integrable (fun ξ : X n =>
      Complex.exp (((2*Real.pi*inner ℝ ξ y:ℝ):ℂ)*Complex.I)*
        (a (y,ξ)*(𝓕 f) ξ)) := by
  let g : 𝓢(X n,ℂ) := 𝓕 f
  obtain ⟨C,hC,hB⟩ := ha.2 0 0 0
  have hBound (ξ : X n) : ‖a (y,ξ)‖ ≤ C := by
    simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using hB y ξ
  have hCont : Continuous (fun ξ : X n =>
      Complex.exp (((2*Real.pi*inner ℝ ξ y:ℝ):ℂ)*Complex.I)*
        (a (y,ξ)*g ξ)) := by
    have hp : Continuous (fun ξ : X n =>
      Complex.exp (((2*Real.pi*inner ℝ ξ y:ℝ):ℂ)*Complex.I)) := by fun_prop
    exact hp.mul ((ha.1.continuous.comp
      (continuous_const.prodMk continuous_id)).mul g.continuous)
  apply (g.integrable.norm.const_mul C).mono' hCont.aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun ξ => by
    have hp : ‖Complex.exp (((2*Real.pi*inner ℝ ξ y:ℝ):ℂ)*Complex.I)‖=1 := by
      rw [Complex.norm_exp]
      simp
    change ‖Complex.exp (((2*Real.pi*inner ℝ ξ y:ℝ):ℂ)*Complex.I)*
      (a (y,ξ)*g ξ)‖ ≤ C*‖g ξ‖
    rw [norm_mul,hp,one_mul,norm_mul]
    exact mul_le_mul_of_nonneg_right (hBound ξ) (norm_nonneg _))

theorem physical_quantization_add_smoothing
    (s : X n → X n → ℂ) (a : X n × X n → ℂ)
    (ha : OscillatoryKernel.IsSmoothingSymbol a)
    (f : 𝓢(X n,ℂ)) (y : X n)
    (hS : Integrable (fun ξ : X n =>
      Complex.exp (Complex.I*(inner ℝ ξ ((2*Real.pi) • y):ℂ))*
        s y ((2*Real.pi) • ξ)*(𝓕 f) ξ)) :
    physicalSymbolQuantization
      (fun y ν => s y ν+a (y,(2*Real.pi)⁻¹ • ν)) f y =
      physicalSymbolQuantization s f y+OscillatoryKernel.quantization a f y := by
  have hA := smoothing_quantization_frequency_integrable a ha f y
  have hc : 2*Real.pi ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
  have hPhase (ξ : X n) :
      Complex.exp (Complex.I*(inner ℝ ξ ((2*Real.pi) • y):ℂ))=
      Complex.exp (((2*Real.pi*inner ℝ ξ y:ℝ):ℂ)*Complex.I) := by
    congr 1
    rw [inner_smul_right]
    push_cast
    ring
  unfold physicalSymbolQuantization OscillatoryKernel.quantization
  rw [←integral_add hS hA]
  apply integral_congr_ae
  filter_upwards with ξ
  rw [inv_smul_smul₀ hc,hPhase]
  ring

end WeightedCalderon.GreenSource
