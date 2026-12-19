module

public import NativeMaximumComponentAmplitude
public import NativeEquationScaling

/-!
# Actual signed-gradient normalization by the maximum component

The scalar amplitude is the genuine finite maximum constructed from the
actual vector L-infinity class. Coordinate bounds and rescaled source
bounds are derived from true representatives. The sqrt(n) loss is kept
explicit; normalizing by the Euclidean vector amplitude and silently
contracting it coordinatewise would not justify amplitude contraction.
Author: Codex AI. Reuses the actual maximum-component
construction by Codex AI and pinned Mathlib native Lp operations.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}

theorem native_partial_base_ae_maximum_component_class
    (W : WkpSpaceOn n 2 2 Ω)
    (Q : Lp (EuclideanSpace ℝ (Fin n)) ∞ (domainMeasure n Ω))
    (hQ : (Q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[domainMeasure n Ω]
      wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W)) (i : Fin n) :
    (wkpBaseCoordinateCLM (partialDerivCLM i W) : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n Ω] nativeMaximumComponentClasses (domainMeasure n Ω) Q i := by
  have hbase : wkpBaseCoordinateCLM (partialDerivCLM i W) =
      wkpCoordinateCLM (singleDerivIndex n i) (lowerOrderCLM (by omega : 1 ≤ 2) W) := by
    simp only [wkpBaseCoordinateCLM_apply,partialDerivCLM,derivativeWordCLM_apply,
      derivativeWordIndex_baseIndex,wkpCoordinateCLM_apply,lowerOrderCLM_apply,
      DerivIndex.castOrder_singleDerivIndex]
    rfl
  rw [hbase]
  filter_upwards [hQ,wkpGradientCLM_apply_ae (lowerOrderCLM (by omega : 1 ≤ 2) W),
    native_maximum_component_classes_ae (domainMeasure n Ω) Q i] with x hx hrow hc
  rw [hc,hx,hrow i]
  rfl

theorem native_partial_base_maximum_component_bound
    (W : WkpSpaceOn n 2 2 Ω)
    (Q : Lp (EuclideanSpace ℝ (Fin n)) ∞ (domainMeasure n Ω))
    (hQ : (Q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[domainMeasure n Ω]
      wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W)) (i : Fin n) :
    ∀ᵐ x ∂domainMeasure n Ω,|wkpBaseCoordinateCLM (partialDerivCLM i W) x| ≤
      nativeMaximumComponentAmplitude (domainMeasure n Ω) Q := by
  filter_upwards [native_partial_base_ae_maximum_component_class W Q hQ i,
    native_top_class_ae_norm_bound (domainMeasure n Ω)
      (nativeMaximumComponentClasses (domainMeasure n Ω) Q i)] with x hx hc
  rw [hx,← Real.norm_eq_abs]
  exact hc.trans (native_maximum_component_scalar_norm_le (domainMeasure n Ω) Q i)

theorem native_signed_partial_maximum_component_normalized_bound
    (W : WkpSpaceOn n 2 2 Ω)
    (Q : Lp (EuclideanSpace ℝ (Fin n)) ∞ (domainMeasure n Ω))
    (hQ : (Q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[domainMeasure n Ω]
      wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W))
    (hM : 0 < nativeMaximumComponentAmplitude (domainMeasure n Ω) Q)
    (s : ℝ) (hs : |s| ≤ 1) (i : Fin n) :
    ∀ᵐ x ∂domainMeasure n Ω,
      |wkpBaseCoordinateCLM ((s/nativeMaximumComponentAmplitude (domainMeasure n Ω) Q) •
        partialDerivCLM i W) x| ≤ 1 :=
  native_signed_scalar_normalized_bound (partialDerivCLM i W)
    (nativeMaximumComponentAmplitude (domainMeasure n Ω) Q) s hM hs
    (native_partial_base_maximum_component_bound W Q hQ i)

theorem native_maximum_component_load_normalized_bound
    (f : DerivLp n 2 Ω)
    (Q : Lp (EuclideanSpace ℝ (Fin n)) ∞ (domainMeasure n Ω))
    (hM : 0 < nativeMaximumComponentAmplitude (domainMeasure n Ω) Q)
    (B : ℝ) (hB : 0 ≤ B) (s : ℝ) (hs : |s| ≤ 1)
    (hf : ∀ᵐ x ∂domainMeasure n Ω,‖f x‖ ≤ B*‖Q‖) :
    ∀ᵐ x ∂domainMeasure n Ω,
      ‖((s/nativeMaximumComponentAmplitude (domainMeasure n Ω) Q) • f) x‖ ≤
        B*Real.sqrt (n : ℝ) := by
  have hcap : ∀ᵐ x ∂domainMeasure n Ω,‖f x‖ ≤
      (B*Real.sqrt (n : ℝ))*nativeMaximumComponentAmplitude (domainMeasure n Ω) Q := by
    filter_upwards [hf] with x hx
    exact hx.trans ((mul_le_mul_of_nonneg_left
      (native_vector_norm_le_sqrt_card_maximum_component (domainMeasure n Ω) Q) hB).trans_eq (by ring))
  exact native_signed_load_normalized_bound f
    (nativeMaximumComponentAmplitude (domainMeasure n Ω) Q) s (B*Real.sqrt (n : ℝ)) hM hs hcap


end WeightedCalderon.CriticalRegularity
