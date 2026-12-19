module
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Actual Bochner integrability for Schwartz-weighted real/imaginary Banach
families with a polynomial frequency bound. Continuous linear readouts commute
with these integrals. No point evaluation on a Sobolev quotient is asserted.
Codex AI; Mathlib Schwartz moments and Bochner calculus. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open MeasureTheory Set FourierTransform
open scoped SchwartzMap FourierTransform
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {E V W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

def complexRealWeight (c : ℂ) (u v : V) : V := c.re • u-c.im • v

theorem norm_complexRealWeight_le (c : ℂ) (u v : V) :
    ‖complexRealWeight c u v‖≤‖c‖*(‖u‖+‖v‖) := by
  calc
    _ ≤ ‖c.re • u‖+‖c.im • v‖ := norm_sub_le _ _
    _ = |c.re| *‖u‖+|c.im| *‖v‖ := by rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
    _ ≤ ‖c‖*‖u‖+‖c‖*‖v‖ := add_le_add
      (mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm c) (norm_nonneg u))
      (mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm c) (norm_nonneg v))
    _ = _ := by ring

theorem integrable_schwartz_complexRealWeight
    (c : 𝓢(E,ℂ)) (u v : E → V) (hu : Continuous u) (hv : Continuous v)
    (C : ℝ) (hC : 0≤C)
    (hU : ∀ ξ,‖u ξ‖≤C*(1+‖ξ‖)) (hV : ∀ ξ,‖v ξ‖≤C*(1+‖ξ‖)) :
    Integrable (fun ξ => complexRealWeight (c ξ) (u ξ) (v ξ)) := by
  have h0 : Integrable (fun ξ : E => ‖c ξ‖) := by
    simpa only [pow_zero,one_mul] using c.integrable_pow_mul volume 0
  have h1 : Integrable (fun ξ : E => ‖ξ‖*‖c ξ‖) := by
    simpa only [pow_one] using c.integrable_pow_mul volume 1
  have hMajor : Integrable (fun ξ : E => (2*C)*(‖c ξ‖+‖ξ‖*‖c ξ‖)) :=
    (h0.add h1).const_mul (2*C)
  apply hMajor.mono'
    (((Complex.continuous_re.comp c.continuous).smul hu).sub
      ((Complex.continuous_im.comp c.continuous).smul hv)).aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun ξ =>
    (norm_complexRealWeight_le (c ξ) (u ξ) (v ξ)).trans
      ((mul_le_mul_of_nonneg_left (add_le_add (hU ξ) (hV ξ)) (norm_nonneg _)).trans_eq (by ring)))

theorem integral_complexRealWeight_readout [CompleteSpace V] [CompleteSpace W]
    (T : V →L[ℝ] W) (c : E → ℂ) (u v : E → V)
    (hI : Integrable (fun ξ => complexRealWeight (c ξ) (u ξ) (v ξ))) :
    T (∫ ξ,complexRealWeight (c ξ) (u ξ) (v ξ))=
      ∫ ξ,complexRealWeight (c ξ) (T (u ξ)) (T (v ξ)) := by
  rw [←T.integral_comp_comm hI]
  congr 1
  funext ξ
  simp only [complexRealWeight,map_sub,map_smul]

end WeightedCalderon.GreenSource
