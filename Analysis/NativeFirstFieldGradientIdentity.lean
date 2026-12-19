module

public import NativeGradientVectorRange

/-!
# Actual first-field bases equal the original native gradient coordinates

The literal derivative-word/index definitions give the actual L2 base
of each first derivative of an H2 graph. A genuine whole first-order
restriction identity then identifies those bases a.e. with the actual
ambient weak gradient coordinates. No Hessian regularity, smooth
representative or coordinate certificate is supplied.
Reuse: pinned native derivative-word/index and restriction formulas.
Public identity assembly: Codex AI.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

theorem native_first_field_base_eq_lower_coordinate {n : ℕ}
    {V : Set (EuclideanSpace ℝ (Fin n))} (W : WkpSpaceOn n 2 2 V) (k : Fin n) :
    wkpBaseCoordinateCLM (partialDerivCLM k W)=
      wkpCoordinateCLM (singleDerivIndex n k) (lowerOrderCLM (by omega : 1 ≤ 2) W) := by
  simp only [wkpBaseCoordinateCLM_apply,partialDerivCLM,derivativeWordCLM_apply,
    derivativeWordIndex_baseIndex,wkpCoordinateCLM_apply,lowerOrderCLM_apply,DerivIndex.castOrder_singleDerivIndex]
  rfl

theorem native_first_field_base_ae_ambient_gradient {n : ℕ}
    {Ω V : Set (EuclideanSpace ℝ (Fin n))} (hV : MeasurableSet V) (hsub : V ⊆ Ω)
    (U : WkpSpaceOn n 1 2 Ω) (W : WkpSpaceOn n 2 2 V)
    (hW : lowerOrderCLM (by omega : 1 ≤ 2) W=restrictCLM hV hsub U) (k : Fin n) :
    (wkpBaseCoordinateCLM (partialDerivCLM k W) : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n V] fun x => wkpGradientCLM U x k := by
  have hGrad : (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) :
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[domainMeasure n V] wkpGradientCLM U := by
    rw [hW]
    exact wkpGradientCLM_restrictCLM_ae hV hsub U
  rw [native_first_field_base_eq_lower_coordinate]
  filter_upwards [wkpGradientCLM_apply_ae (lowerOrderCLM (by omega : 1 ≤ 2) W),hGrad] with x hrow hx
  exact (hrow k).symm.trans (congrArg (fun q : EuclideanSpace ℝ (Fin n) => q k) hx)


end WeightedCalderon.CriticalRegularity
