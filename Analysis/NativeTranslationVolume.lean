module
public import NativeMetricTranslationTests
public import NativeDilationVolume
public import OffDiagonalNativeTensor
public import Proof.CalderonN.MetricVolumeDifferential
public import Mathlib.MeasureTheory.Group.Integral
/-! Actual unit-Jacobian Lebesgue transport on translated domains and the full
off-diagonal product. No change-of-variables premise. Codex AI,
using Mathlib Apache-2.0 additive Haar invariance. -/
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open MeasureTheory Set TopologicalSpace CalderonN
open scoped ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 2400000

theorem native_translation_preimage_integral {F : Type} [NormedAddCommGroup F]
    [MeasurableSpace F] [BorelSpace F] (μ : Measure F) [μ.IsAddRightInvariant]
    (O : Set F) (hO : MeasurableSet O) (a : F) (f : F → ℝ) :
    (∫ x in (fun z : F => z+a) ⁻¹' O,f (x+a) ∂μ) = ∫ y in O,f y ∂μ := by
  have hm : MeasurableSet ((fun z : F => z+a) ⁻¹' O) :=
    hO.preimage (show Continuous (fun z : F => z+a) from continuous_id.add continuous_const).measurable
  rw [← integral_indicator hm,
    ← integral_indicator hO]
  have he : ((fun z : F => z+a) ⁻¹' O).indicator (fun x => f (x+a)) =
      fun x => O.indicator f (x+a) := by
    funext x
    by_cases hx : x+a ∈ O <;> simp [hx]
  rw [he]
  exact integral_add_right_eq_self _ a

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem native_translated_domain_integral (S : Opens E) (a : E) (F : E → ℝ) :
    (∫ x in (nativeTranslatedDomain S a : Set E),F (x+a)) =
      ∫ y in (S : Set E),F y :=
  native_translation_preimage_integral volume (S : Set E) S.isOpen.measurableSet a F

theorem native_metric_diagonal_translation_integral (S : Opens E) (a : E)
    (g : MetricField n) (Ψ : E × E → ℝ) :
    (∫ x in (nativeTranslatedDomain S a : Set E),
      Ψ (x,x)*chartVolume (nativeTranslatedMetric g a) x) =
      ∫ y in (S : Set E),Ψ (y-a,y-a)*chartVolume g y := by
  have h := native_translated_domain_integral S a
    (fun y => Ψ (y-a,y-a)*chartVolume g y)
  simpa only [add_sub_cancel_right,chartVolume,nativeTranslatedMetric] using h

theorem native_offDiagonal_translation_integral (S : Opens E) (a : E) (F : E × E → ℝ) :
    (∫ z in (nativeOffDiagonalDomain (nativeTranslatedDomain S a) : Set (E × E)),
      F (z+(a,a))) = ∫ z in (nativeOffDiagonalDomain S : Set (E × E)),F z := by
  letI : (volume : Measure (E × E)).IsAddHaarMeasure := by
    change ((volume : Measure E).prod (volume : Measure E)).IsAddHaarMeasure
    infer_instance
  have he : (fun z : E × E => z+(a,a)) ⁻¹'
      (nativeOffDiagonalDomain S : Set (E × E)) =
      (nativeOffDiagonalDomain (nativeTranslatedDomain S a) : Set (E × E)) := by
    ext z
    change (z.1+a ∈ (S : Set E) ∧ z.2+a ∈ (S : Set E) ∧ z.1+a ≠ z.2+a) ↔
      (z.1+a ∈ (S : Set E) ∧ z.2+a ∈ (S : Set E) ∧ z.1 ≠ z.2)
    simp only [ne_eq,add_left_inj]
  rw [← he]
  exact native_translation_preimage_integral volume (nativeOffDiagonalDomain S : Set (E × E))
    (nativeOffDiagonalDomain S).isOpen.measurableSet (a,a) F

end WeightedCalderon.DistributionRegularity
end
