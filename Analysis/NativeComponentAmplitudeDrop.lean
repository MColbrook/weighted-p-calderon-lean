module

public import NativeComponentNormalization
public import NativeMaximumComponentRestriction

/-!
# Actual amplitude contraction from two true signed native bounds

The plus and minus scalar Sobolev bounds are converted to bounds of the
actual coordinate classes. The genuinely constructed restricted vector
infinity class therefore has maximum-component amplitude at most tau
of the original one. This is a true norm conclusion, with no supplied
coordinate or maximum certificate and no false Euclidean contraction.
Author: Codex AI.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

theorem native_maximum_component_drop_of_signed_native_bounds
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {ν : Measure (EuclideanSpace ℝ (Fin n))} (hν : ν ≤ domainMeasure n Ω)
    (W : WkpSpaceOn n 2 2 Ω)
    (Q : Lp (EuclideanSpace ℝ (Fin n)) ∞ (domainMeasure n Ω))
    (hQ : (Q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[domainMeasure n Ω]
      wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W))
    (hM : 0 < nativeMaximumComponentAmplitude (domainMeasure n Ω) Q)
    {τ : ℝ} (hτ : 0 ≤ τ)
    (hplus : ∀ i : Fin n,∀ᵐ x ∂ν,wkpBaseCoordinateCLM
      ((1/nativeMaximumComponentAmplitude (domainMeasure n Ω) Q) • partialDerivCLM i W) x ≤ τ)
    (hminus : ∀ i : Fin n,∀ᵐ x ∂ν,wkpBaseCoordinateCLM
      ((-1/nativeMaximumComponentAmplitude (domainMeasure n Ω) Q) • partialDerivCLM i W) x ≤ τ) :
    nativeMaximumComponentAmplitude ν (nativeRestrictedVectorClass hν Q) ≤
      τ*nativeMaximumComponentAmplitude (domainMeasure n Ω) Q := by
  let M := nativeMaximumComponentAmplitude (domainMeasure n Ω) Q
  have hMpos : 0 < M := hM
  apply nativeRestrictedVectorClass_maximum_component_le_of_bound hν Q (mul_nonneg hτ hM.le)
  intro i
  have hpart : (wkpBaseCoordinateCLM (partialDerivCLM i W) : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n Ω] fun x => Q x i :=
    (native_partial_base_ae_maximum_component_class W Q hQ i).trans
      (native_maximum_component_classes_ae (domainMeasure n Ω) Q i)
  filter_upwards [hplus i,hminus i,hpart.filter_mono (ae_mono hν),
    (native_state_smul_base_ae (partialDerivCLM i W) (1/M)).filter_mono (ae_mono hν),
    (native_state_smul_base_ae (partialDerivCLM i W) (-1/M)).filter_mono (ae_mono hν)]
    with x hpx hmx hpartx hpRep hmRep
  rw [hpRep,hpartx] at hpx
  rw [hmRep,hpartx] at hmx
  have hp := mul_le_mul_of_nonneg_right hpx hMpos.le
  have hm := mul_le_mul_of_nonneg_right hmx hMpos.le
  have hep : ((1/M)*Q x i)*M=Q x i := by field_simp [hMpos.ne']
  have hem : ((-1/M)*Q x i)*M= -Q x i := by field_simp [hMpos.ne']
  rw [hep] at hp
  rw [hem] at hm
  exact abs_le.mpr ⟨by linarith,by exact hp⟩


end WeightedCalderon.CriticalRegularity
