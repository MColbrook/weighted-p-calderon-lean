module
public import CompactPhysicalPlaneClosedJets
public import ClosedJetSobolevValue
public import SchwartzActualPlaneInversion

/-! A constructed closed-jet Bochner lift of EVERY Schwartz boundary datum.
The literal Fourier integral is identified by actual bounded value evaluations,
then can pass through the genuine Sobolev and weak-DN continuous linear maps.
The standard 2*pi Fourier frequency is explicit. No Fourier/response or point-
evaluation-on-L2 certificate is assumed. Codex AI;
actual compact plane jets and Mathlib Fourier/Bochner results reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set MeasureTheory CalderonN CalderonN.BallDirichlet FourierTransform
open WeightedCalderon.WeakProblem WeightedCalderon.DistributionRegularity
open scoped ContDiff SchwartzMap FourierTransform InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n d : ℕ} [NeZero d]

theorem exists_actual_schwartz_closed_plane_lift
    (b : Space d → ℂ) (hb : ContDiff ℝ ∞ b) (hbc : HasCompactSupport b)
    (r : Space d → X n) (hr : ContDiff ℝ ∞ r) :
    ∃ Jr Ji : X n → ClosedCoefficientJets d 1,
      ContDiff ℝ ∞ Jr ∧ ContDiff ℝ ∞ Ji ∧
      (∀ ξ x,closedCoefficientValueAtL 1 x (Jr ξ)=
        (b x*Complex.exp (Complex.I*(⟪ξ,(2*Real.pi) • r x⟫_ℝ : ℂ))).re) ∧
      (∀ ξ x,closedCoefficientValueAtL 1 x (Ji ξ)=
        (b x*Complex.exp (Complex.I*(⟪ξ,(2*Real.pi) • r x⟫_ℝ : ℂ))).im) ∧
      ∀ f : 𝓢(X n,ℂ),
        Integrable (fun ξ => complexRealWeight ((𝓕 f) ξ) (Jr ξ) (Ji ξ)) ∧
        Integrable (fun ξ => complexRealWeight ((𝓕 f) ξ) (Ji ξ) (-Jr ξ)) ∧
        (∀ x,closedCoefficientValueAtL 1 x
          (∫ ξ,complexRealWeight ((𝓕 f) ξ) (Jr ξ) (Ji ξ))=(b x*f (r x)).re) ∧
        (∀ x,closedCoefficientValueAtL 1 x
          (∫ ξ,complexRealWeight ((𝓕 f) ξ) (Ji ξ) (-Jr ξ))=(b x*f (r x)).im) := by
  let r2 := fun x => (2*Real.pi) • r x
  have hr2 : ContDiff ℝ ∞ r2 := hr.const_smul _
  obtain ⟨Jr,hJr,hJrJets,Cr,hCr,hJrNorm⟩ :=
    exists_actual_compact_plane_closed_first_jets b hb hbc r2 hr2 Complex.reCLM
  obtain ⟨Ji,hJi,hJiJets,Ci,hCi,hJiNorm⟩ :=
    exists_actual_compact_plane_closed_first_jets b hb hbc r2 hr2 Complex.imCLM
  have hValr (ξ : X n) (x : Space d) : closedCoefficientValueAtL 1 x (Jr ξ)=
      (b x*Complex.exp (Complex.I*(⟪ξ,(2*Real.pi) • r x⟫_ℝ : ℂ))).re := by
    unfold closedCoefficientValueAtL
    rw [ContinuousLinearMap.comp_apply,ContinuousMultilinearMap.apply_apply,
      closedCoefficientJetEvaluationL_apply,hJrJets,iteratedFDeriv_zero_apply]
    rfl
  have hVali (ξ : X n) (x : Space d) : closedCoefficientValueAtL 1 x (Ji ξ)=
      (b x*Complex.exp (Complex.I*(⟪ξ,(2*Real.pi) • r x⟫_ℝ : ℂ))).im := by
    unfold closedCoefficientValueAtL
    rw [ContinuousLinearMap.comp_apply,ContinuousMultilinearMap.apply_apply,
      closedCoefficientJetEvaluationL_apply,hJiJets,iteratedFDeriv_zero_apply]
    rfl
  have hrNorm (ξ : X n) : ‖Jr ξ‖≤(Cr+Ci)*(1+‖ξ‖) :=
    (hJrNorm ξ).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hCi) (by positivity))
  have hiNorm (ξ : X n) : ‖Ji ξ‖≤(Cr+Ci)*(1+‖ξ‖) :=
    (hJiNorm ξ).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hCr) (by positivity))
  refine ⟨Jr,Ji,hJr,hJi,hValr,hVali,?_⟩
  intro f
  have hI := integrable_schwartz_complexRealWeight (𝓕 f) Jr Ji hJr.continuous hJi.continuous
    (Cr+Ci) (add_nonneg hCr hCi) hrNorm hiNorm
  have hII := integrable_schwartz_complexRealWeight (𝓕 f) Ji (fun ξ => -Jr ξ)
    hJi.continuous hJr.continuous.neg (Cr+Ci) (add_nonneg hCr hCi) hiNorm
      (fun ξ => by simpa only [norm_neg] using hrNorm ξ)
  refine ⟨hI,hII,?_,?_⟩
  · intro x
    have hp := schwartz_actual_plane_reconstruction f (r x)
    have hProd : Integrable (fun ξ : X n =>
        b x*(Complex.exp (Complex.I*(⟪ξ,(2*Real.pi) • r x⟫_ℝ : ℂ))*(𝓕 f) ξ)) := hp.1.const_mul _
    have hInt : (∫ ξ : X n,b x*(Complex.exp (Complex.I*(⟪ξ,(2*Real.pi) • r x⟫_ℝ : ℂ))*(𝓕 f) ξ))=b x*f (r x) := by
      rw [integral_const_mul,hp.2]
    rw [integral_complexRealWeight_readout (closedCoefficientValueAtL 1 x) _ _ _ hI]
    have heq : (fun ξ : X n => complexRealWeight ((𝓕 f) ξ)
        (closedCoefficientValueAtL 1 x (Jr ξ)) (closedCoefficientValueAtL 1 x (Ji ξ)))=
      (fun ξ => (b x*(Complex.exp (Complex.I*(⟪ξ,(2*Real.pi) • r x⟫_ℝ : ℂ))*(𝓕 f) ξ)).re) := by
      funext ξ
      rw [hValr,hVali]
      simp only [complexRealWeight,smul_eq_mul,Complex.mul_re,Complex.mul_im]
      ring
    rw [heq]
    change (∫ ξ : X n,Complex.reCLM
      (b x*(Complex.exp (Complex.I*(⟪ξ,(2*Real.pi) • r x⟫_ℝ : ℂ))*(𝓕 f) ξ)))=
      Complex.reCLM (b x*f (r x))
    rw [Complex.reCLM.integral_comp_comm hProd,hInt]
  · intro x
    have hp := schwartz_actual_plane_reconstruction f (r x)
    have hProd : Integrable (fun ξ : X n =>
        b x*(Complex.exp (Complex.I*(⟪ξ,(2*Real.pi) • r x⟫_ℝ : ℂ))*(𝓕 f) ξ)) := hp.1.const_mul _
    have hInt : (∫ ξ : X n,b x*(Complex.exp (Complex.I*(⟪ξ,(2*Real.pi) • r x⟫_ℝ : ℂ))*(𝓕 f) ξ))=b x*f (r x) := by
      rw [integral_const_mul,hp.2]
    rw [integral_complexRealWeight_readout (closedCoefficientValueAtL 1 x) _ _ _ hII]
    have heq : (fun ξ : X n => complexRealWeight ((𝓕 f) ξ)
        (closedCoefficientValueAtL 1 x (Ji ξ)) (closedCoefficientValueAtL 1 x (-Jr ξ)))=
      (fun ξ => (b x*(Complex.exp (Complex.I*(⟪ξ,(2*Real.pi) • r x⟫_ℝ : ℂ))*(𝓕 f) ξ)).im) := by
      funext ξ
      rw [(closedCoefficientValueAtL 1 x).map_neg (Jr ξ),hValr,hVali]
      simp only [complexRealWeight,smul_eq_mul,Complex.mul_re,Complex.mul_im]
      ring
    rw [heq]
    change (∫ ξ : X n,Complex.imCLM
      (b x*(Complex.exp (Complex.I*(⟪ξ,(2*Real.pi) • r x⟫_ℝ : ℂ))*(𝓕 f) ξ)))=
      Complex.imCLM (b x*f (r x))
    rw [Complex.imCLM.integral_comp_comm hProd,hInt]

end WeightedCalderon.GreenSource
