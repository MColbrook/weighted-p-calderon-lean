module

public import NativeGradientSystemUnique
public import NativeMaximumComponentRestriction

/-!
# True ambient identification and nesting of actual local gradient classes

The genuine H1 restriction identifies the vector infinity representative
with the actual ambient weak gradient. On nested local domains the actual
smaller class is exactly the genuinely constructed MemLp restriction of
the larger one. Its actual maximum-component amplitude is therefore
monotone. No nested-class, derivative or norm certificate is supplied.
Author: Codex AI; reuse actual native restriction
and gradient graph identities from pinned PDEAtlas and Mathlib Lp uniqueness.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

theorem native_actual_local_gradient_class_ambient_ae
    {n : ℕ} {Ω V : Set (EuclideanSpace ℝ (Fin n))} (hV : MeasurableSet V) (hVΩ : V ⊆ Ω)
    (U : WkpSpaceOn n 1 2 Ω) (W : WkpSpaceOn n 2 2 V)
    (hW : lowerOrderCLM (by omega : 1 ≤ 2) W=restrictCLM hV hVΩ U)
    (Q : Lp (EuclideanSpace ℝ (Fin n)) ∞ (domainMeasure n V))
    (hQ : (Q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[domainMeasure n V]
      wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W)) :
    (Q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[domainMeasure n V] wkpGradientCLM U := by
  rw [hW] at hQ
  exact hQ.trans (wkpGradientCLM_restrictCLM_ae hV hVΩ U)

theorem native_actual_local_gradient_class_restrict
    {n : ℕ} {Ω V S : Set (EuclideanSpace ℝ (Fin n))}
    (hV : MeasurableSet V) (hS : MeasurableSet S) (hVΩ : V ⊆ Ω) (hSV : S ⊆ V)
    (U : WkpSpaceOn n 1 2 Ω) (W : WkpSpaceOn n 2 2 V) (Z : WkpSpaceOn n 2 2 S)
    (hW : lowerOrderCLM (by omega : 1 ≤ 2) W=restrictCLM hV hVΩ U)
    (hZ : lowerOrderCLM (by omega : 1 ≤ 2) Z=restrictCLM hS (hSV.trans hVΩ) U)
    (Q : Lp (EuclideanSpace ℝ (Fin n)) ∞ (domainMeasure n V))
    (T : Lp (EuclideanSpace ℝ (Fin n)) ∞ (domainMeasure n S))
    (hQ : (Q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[domainMeasure n V]
      wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W))
    (hT : (T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[domainMeasure n S]
      wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) Z)) :
    T=nativeRestrictedVectorClass (domainMeasure_le hSV) Q := by
  have hQambient := native_actual_local_gradient_class_ambient_ae hV hVΩ U W hW Q hQ
  have hTambient := native_actual_local_gradient_class_ambient_ae hS (hSV.trans hVΩ) U Z hZ T hT
  apply Lp.ext
  filter_upwards [hTambient,hQambient.filter_mono (ae_mono (domainMeasure_le hSV)),
    nativeRestrictedVectorClass_ae (domainMeasure_le hSV) Q] with x ht hq hr
  exact ht.trans (hq.symm.trans hr.symm)


end WeightedCalderon.CriticalRegularity
