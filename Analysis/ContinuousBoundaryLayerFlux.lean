module

public import BoundaryLayerVanishing

/-! A genuine continuous weak flux tested against the constructed ambient
boundary layers gives an EXACT normalized thin-slab identity at every
positive thickness. Both separated terms are proved integrable from true
continuity and compact support before splitting their real integrals.
No boundary normal trace or desired limit is assumed.
Author: Codex AI; the actual smooth probe, support,
calculus, Lebesgue integral and graph-collar attributions are retained. -/

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace WeightedCalderon.WeakProblem

open MeasureTheory Set Filter
open scoped ContDiff Topology

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

 theorem integrable_smoothTest_mul_continuous
    {n : ℕ} (R : TopologicalSpace.Opens (Space n)) (η : SmoothTest R)
    (f : Space n → ℝ) (hf : Continuous f) : Integrable (fun x ↦ η x * f x) :=
  (η.contDiff.continuous.mul hf).integrable_of_hasCompactSupport η.hasCompactSupport.mul_right

 theorem normalized_transition_integral_eq_boundary_remainder
    {n : ℕ} (Ω R : TopologicalSpace.Opens (Space n))
    (b : Space n → ℝ) (hb : ContDiff ℝ ∞ b)
    (F : Space n → Space n) (hF : Continuous F)
    (hside : ∀ x ∈ R, x ∈ Ω ↔ 0 < b x)
    (hweak : ∀ φ : SmoothTest R,
      (∫ x, fderiv ℝ (φ : Space n → ℝ) x (F x) ∂domainMeasure Ω) = 0)
    (η : SmoothTest R) (h : ℝ) (hh : 0 < h) :
    h⁻¹ * (∫ x in {x | b x ∈ Ioo 0 h}, deriv Real.smoothTransition (b x / h) *
      (η x * fderiv ℝ b x (F x))) =
      ∫ x, boundaryLayerCutoff h (b x) * fderiv ℝ (η : Space n → ℝ) x (F x) ∂domainMeasure Ω := by
  let I0 : Space n → ℝ := fun x ↦ boundaryLayerCutoff h (b x) * fderiv ℝ (η : Space n → ℝ) x (F x)
  let J0 : Space n → ℝ := fun x ↦ deriv Real.smoothTransition (b x / h) * (η x * fderiv ℝ b x (F x))
  have hI : Integrable I0 (domainMeasure Ω) := by
    have hi := integrable_smoothTest_fderiv_continuous R η
      (fun x ↦ boundaryLayerCutoff h (b x) • F x)
      ((((boundaryLayerCutoff_contDiff h).continuous.comp hb.continuous)).smul hF)
    simpa only [I0,map_smul,smul_eq_mul,domainMeasure,IntegrableOn] using hi.integrableOn (s := (Ω : Set (Space n)))
  have hw : Continuous (deriv Real.smoothTransition) :=
    (show ContDiff ℝ ∞ Real.smoothTransition from Real.smoothTransition.contDiff).continuous_deriv (by simp)
  have hdf : Continuous (fun x ↦ fderiv ℝ b x (F x)) :=
    (hb.continuous_fderiv (by simp)).clm_apply hF
  have hJall : Integrable J0 := by
    have hj := integrable_smoothTest_mul_continuous R η _
      ((hw.comp (hb.continuous.div_const h)).mul hdf)
    exact hj.congr (Filter.Eventually.of_forall (fun x ↦ by dsimp only [J0,Pi.mul_apply,Function.comp_apply]; ring))
  have hJ : Integrable J0 (domainMeasure Ω) := by
    simpa only [domainMeasure,IntegrableOn] using hJall.integrableOn (s := (Ω : Set (Space n)))
  have hsplit :
      (∫ x, fderiv ℝ (boundaryLayerProbe R b hb η h : Space n → ℝ) x (F x) ∂domainMeasure Ω) =
        (∫ x, I0 x ∂domainMeasure Ω) - h⁻¹ * (∫ x, J0 x ∂domainMeasure Ω) := by
    calc
      _ = ∫ x, (I0 x - h⁻¹ * J0 x) ∂domainMeasure Ω := by
        apply integral_congr_ae
        filter_upwards [] with x
        rw [boundaryLayerProbe_fderiv]
        dsimp only [I0,J0]
        ring
      _ = _ := by rw [integral_sub hI (hJ.const_mul h⁻¹),integral_const_mul]
  have hzero : (∫ x, I0 x ∂domainMeasure Ω) - h⁻¹ * (∫ x, J0 x ∂domainMeasure Ω) = 0 :=
    hsplit.symm.trans (hweak (boundaryLayerProbe R b hb η h))
  have hsupport : ∀ x ∉ (R : Set (Space n)), η x * fderiv ℝ b x (F x) = 0 := by
    intro x hxR
    have hout : x ∉ tsupport (η : Space n → ℝ) := fun hx ↦ hxR (η.tsupport_subset hx)
    rw [image_eq_zero_of_notMem_tsupport hout,zero_mul]
  have hrestrict : (∫ x, J0 x ∂domainMeasure Ω) = ∫ x in {x | b x ∈ Ioo 0 h}, J0 x :=
    integral_transition_derivative_domain_eq_slab Ω R b hb.continuous hside
      (fun x ↦ η x * fderiv ℝ b x (F x)) hsupport h hh
  rw [hrestrict] at hzero
  exact (sub_eq_zero.mp hzero).symm

end WeightedCalderon.WeakProblem
