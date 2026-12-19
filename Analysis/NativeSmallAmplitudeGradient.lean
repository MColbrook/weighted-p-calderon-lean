module

public import NativeLocalizedGradientClass

/-!
# Actual ambient weak-gradient bound from its true local component amplitude

A proved H1 restriction and actual infinity-class representative identify
the ambient weak gradient. The genuine pointwise max-component bound
therefore gives the Euclidean sqrt(n) amplitude budget, also on smaller
measures. No gradient representative or norm certificate is supplied.
Author: Codex AI; reuse the actual component class
construction by Codex AI and native graph restriction identities.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

theorem native_ambient_gradient_bound_of_component_amplitude
    {n : ℕ} {Ω V : Set (EuclideanSpace ℝ (Fin n))}
    (hV : MeasurableSet V) (hVΩ : V ⊆ Ω)
    (U : WkpSpaceOn n 1 2 Ω) (W : WkpSpaceOn n 2 2 V)
    (hW : lowerOrderCLM (by omega : 1 ≤ 2) W=restrictCLM hV hVΩ U)
    (Q : Lp (EuclideanSpace ℝ (Fin n)) ∞ (domainMeasure n V))
    (hQ : (Q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[domainMeasure n V]
      wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W))
    {η : ℝ} (hA : nativeMaximumComponentAmplitude (domainMeasure n V) Q ≤ η) :
    ∀ᵐ x ∂domainMeasure n V,‖wkpGradientCLM U x‖ ≤ Real.sqrt (n : ℝ)*η := by
  have hAmbient := native_actual_local_gradient_class_ambient_ae hV hVΩ U W hW Q hQ
  filter_upwards [hAmbient,native_maximum_component_pointwise_bound (domainMeasure n V) Q]
    with x hx hb
  rw [hx] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left hA (Real.sqrt_nonneg _))


end WeightedCalderon.CriticalRegularity
