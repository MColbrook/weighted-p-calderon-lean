module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-! True product L1 integrability of a nonnegative measurable kernel
from actual row integrability and a uniform row-integral bound. Tonelli
proves the finite norm integral. This is a general tool; the actual local
Green kernel application derives all row hypotheses from its Fatou bound.
New proof: Codex AI. -/

@[expose] public section
set_option maxHeartbeats 2400000
noncomputable section

namespace WeightedCalderon.GreenSource
open MeasureTheory Filter Set
open scoped ENNReal

 theorem integrable_positive_kernel_of_row_bound
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [SFinite ν]
    (F : X × Y → ℝ) (hF : Measurable F) (hpos : ∀ q, 0 ≤ F q)
    (hrows : ∀ᵐ x ∂μ, Integrable (fun y => F (x,y)) ν)
    (M : ℝ) (hbound : ∀ᵐ x ∂μ, (∫ y, F (x,y) ∂ν) ≤ M) :
    Integrable F (μ.prod ν) := by
  refine ⟨hF.aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_norm]
  change (∫⁻ q, ENNReal.ofReal ‖F q‖ ∂μ.prod ν) < (∞ : ENNReal)
  simp_rw [Real.norm_eq_abs,abs_of_nonneg (hpos _)]
  rw [lintegral_prod _ hF.ennreal_ofReal.aemeasurable]
  have hrowBound : ∀ᵐ x ∂μ, (∫⁻ y, ENNReal.ofReal (F (x,y)) ∂ν) ≤ ENNReal.ofReal M := by
    filter_upwards [hrows,hbound] with x hx hb
    rw [← ofReal_integral_eq_lintegral_ofReal hx (Eventually.of_forall fun y => hpos (x,y))]
    exact ENNReal.ofReal_le_ofReal hb
  have hle := lintegral_mono_ae hrowBound
  refine hle.trans_lt ?_
  rw [lintegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ univ)

end WeightedCalderon.GreenSource
end
