module
public import SchwartzRealPairBochner

/-! Literal Schwartz Fourier inversion in the actual plane-phase convention.
The factor 2*pi is displayed in the covector; it is not suppressed in a DN
symbol constant. Codex AI; Mathlib Fourier inversion. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open MeasureTheory FourierTransform
open scoped ContDiff SchwartzMap FourierTransform InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {n : ℕ}

theorem schwartz_actual_plane_reconstruction (f : 𝓢(EuclideanSpace ℝ (Fin n),ℂ))
    (x : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin n) =>
      Complex.exp (Complex.I*(⟪ξ,(2*Real.pi) • x⟫_ℝ : ℂ))*(𝓕 f) ξ) ∧
    (∫ ξ : EuclideanSpace ℝ (Fin n),
      Complex.exp (Complex.I*(⟪ξ,(2*Real.pi) • x⟫_ℝ : ℂ))*(𝓕 f) ξ)=f x := by
  have heq : (fun ξ : EuclideanSpace ℝ (Fin n) =>
      Complex.exp (Complex.I*(⟪ξ,(2*Real.pi) • x⟫_ℝ : ℂ))*(𝓕 f) ξ)=
      (fun ξ : EuclideanSpace ℝ (Fin n) =>
        Complex.exp (((2*Real.pi*⟪ξ,x⟫_ℝ:ℝ):ℂ)*Complex.I) • (𝓕 f) ξ) := by
    funext ξ
    simp only [inner_smul_right,Complex.ofReal_mul,Complex.real_smul,smul_eq_mul]
    congr 2
    ring
  rw [heq]
  have hI : Integrable (fun ξ : EuclideanSpace ℝ (Fin n) =>
      Complex.exp (((2*Real.pi*⟪ξ,x⟫_ℝ:ℝ):ℂ)*Complex.I) • (𝓕 f) ξ) := by
    have hF : Integrable (fun ξ : EuclideanSpace ℝ (Fin n) => (𝓕 f) ξ) := (𝓕 f).integrable
    apply hF.norm.mono'
    · exact ((Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_const.mul (continuous_id.inner continuous_const))).mul continuous_const)).smul
        (𝓕 f).continuous).aestronglyMeasurable
    · exact Filter.Eventually.of_forall (fun ξ => by
        simp only [norm_smul,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,
          Complex.I_re,mul_zero,Complex.ofReal_im,Complex.I_im,zero_mul,sub_self,Real.exp_zero,one_mul,le_refl])
  refine ⟨hI,?_⟩
  have H := congrArg (fun g : 𝓢(EuclideanSpace ℝ (Fin n),ℂ) => g x)
    (fourierInv_fourier_eq (F := 𝓢(EuclideanSpace ℝ (Fin n),ℂ)) f)
  simpa only [SchwartzMap.fourierInv_coe,Real.fourierInv_eq'] using H

end WeightedCalderon.GreenSource
