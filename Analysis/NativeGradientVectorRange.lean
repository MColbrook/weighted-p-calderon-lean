module

public import NativeLocalizedGradientClass

/-!
# Actual ambient weak-gradient vector range from true scalar native ranges

The scalar means are those of actual maximum-component normalized native
partial derivatives. Genuine graph restriction and infinity-class
representatives identify every coordinate of the ambient weak gradient.
The true Euclidean centre is constructed explicitly and the sqrt(n)
factor follows from the actual finite sum of squares. No vector range,
class representative or norm estimate is supplied as a certificate.
Author: Codex AI; reuse Mathlib PiLp norm identity.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

theorem native_component_means_to_ambient_gradient_range
    {n : ℕ} {Ω V : Set (EuclideanSpace ℝ (Fin n))}
    {ν : Measure (EuclideanSpace ℝ (Fin n))} (hν : ν ≤ domainMeasure n V)
    (hV : MeasurableSet V) (hVΩ : V ⊆ Ω)
    (U : WkpSpaceOn n 1 2 Ω) (W : WkpSpaceOn n 2 2 V)
    (hW : lowerOrderCLM (by omega : 1 ≤ 2) W=restrictCLM hV hVΩ U)
    (Q : Lp (EuclideanSpace ℝ (Fin n)) ∞ (domainMeasure n V))
    (hQ : (Q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[domainMeasure n V]
      wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W))
    (hM : 0 < nativeMaximumComponentAmplitude (domainMeasure n V) Q)
    (d : Fin n → ℝ) {e : ℝ} (he : 0 ≤ e)
    (hmean : ∀ i : Fin n,∀ᵐ x ∂ν,
      |wkpBaseCoordinateCLM ((1/nativeMaximumComponentAmplitude (domainMeasure n V) Q) •
        partialDerivCLM i W) x-d i| ≤ e) :
    ∃ c : EuclideanSpace ℝ (Fin n),∀ᵐ x ∂ν,‖wkpGradientCLM U x-c‖ ≤
      Real.sqrt (n : ℝ)*(nativeMaximumComponentAmplitude (domainMeasure n V) Q*e) := by
  let M := nativeMaximumComponentAmplitude (domainMeasure n V) Q
  have hMpos : 0 < M := hM
  let c : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i : Fin n => M*d i)
  have hAmbient := native_actual_local_gradient_class_ambient_ae hV hVΩ U W hW Q hQ
  have hcomp (i : Fin n) :
      (wkpBaseCoordinateCLM (partialDerivCLM i W) : EuclideanSpace ℝ (Fin n) → ℝ)
        =ᵐ[domainMeasure n V] fun x => wkpGradientCLM U x i := by
    filter_upwards [native_partial_base_ae_maximum_component_class W Q hQ i,
      native_maximum_component_classes_ae (domainMeasure n V) Q i,hAmbient] with x hp hc hg
    rw [hp,hc,hg]
  have hscalar (i : Fin n) : ∀ᵐ x ∂ν,|wkpGradientCLM U x i-M*d i| ≤ M*e := by
    filter_upwards [hmean i,(hcomp i).filter_mono (ae_mono hν),
      (native_state_smul_base_ae (partialDerivCLM i W) (1/M)).filter_mono (ae_mono hν)] with x hm hp hs
    rw [hs,hp] at hm
    have heq : wkpGradientCLM U x i-M*d i=M*((1/M)*wkpGradientCLM U x i-d i) := by
      field_simp [hMpos.ne'] <;> ring
    rw [heq,abs_mul,abs_of_pos hMpos]
    exact mul_le_mul_of_nonneg_left hm hMpos.le
  refine ⟨c,?_⟩
  filter_upwards [ae_all_iff.mpr hscalar] with x hx
  have hcoord (i : Fin n) : ‖(wkpGradientCLM U x-c) i‖ ≤ M*e := by
    simpa [c,Real.norm_eq_abs] using hx i
  have hMe : 0 ≤ M*e := mul_nonneg hMpos.le he
  have hs : ‖wkpGradientCLM U x-c‖^2 ≤ (n : ℝ)*(M*e)^2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc
      _ ≤ ∑ _i : Fin n,(M*e)^2 := Finset.sum_le_sum (fun i _ =>
        (sq_le_sq₀ (norm_nonneg _) hMe).mpr (hcoord i))
      _ = _ := by simp
  have hR : 0 ≤ Real.sqrt (n : ℝ)*(M*e) := mul_nonneg (Real.sqrt_nonneg _) hMe
  have hsq : (Real.sqrt (n : ℝ)*(M*e))^2=(n : ℝ)*(M*e)^2 := by
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg n)]
  exact (sq_le_sq₀ (norm_nonneg _) hR).mp (hs.trans_eq hsq.symm)


end WeightedCalderon.CriticalRegularity
