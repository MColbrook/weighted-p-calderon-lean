module

public import CappedRelativeEnergy

/-!
# The actual weighted half-power map for the uniform gradient iteration

The squared size of this map is the product of the original constitutive
weight, the auxiliary test weight, and the squared gradient size. Its true
Frechet derivative is expressed using the two already proved capped-flux
tensors. This reuses derivative uniqueness and the product rule rather than
assuming a chain rule or a regularity certificate for a PDE unknown.
Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter
open scoped InnerProductSpace ContDiff

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def cappedWeightedPowerMap (p ε L r τ : ℝ) (a : E) : E :=
  (cappedGradientBase ε L a ^ ((p - 2) / 4)) •
    cappedRegularizedFlux (r / 2 + 2) 1 1 τ a

def cappedWeightedPowerTensor (p ε L r τ : ℝ) (a : E) : E →L[ℝ] E :=
  (cappedGradientBase 1 τ a ^ (r / 4)) • cappedRegularizedTensor ((p + 2) / 2) 1 ε L a +
    (cappedGradientBase ε L a ^ ((p - 2) / 4)) • cappedRegularizedTensor (r / 2 + 2) 1 1 τ a -
      (cappedGradientBase ε L a ^ ((p - 2) / 4) * cappedGradientBase 1 τ a ^ (r / 4)) •
        ContinuousLinearMap.id ℝ E

theorem cappedWeightedPowerMap_contDiff (p ε L r τ : ℝ)
    (hε : 0 < ε) (hL : 0 < L) (hτ : 0 < τ) :
    ContDiff ℝ (⊤ : ℕ∞) (cappedWeightedPowerMap p ε L r τ : E → E) := by
  have he : (((p + 2) / 2) - 2) / 2 = (p - 2) / 4 := by ring
  have hw : ContDiff ℝ (⊤ : ℕ∞) (fun a : E => cappedGradientBase ε L a ^ ((p - 2) / 4)) := by
    simpa only [he] using capped_constitutive_weight_contDiff ((p + 2) / 2) ε L hε hL
  exact hw.smul (cappedRegularizedFlux_contDiff (r / 2 + 2) 1 1 τ (by norm_num) hτ)

theorem cappedWeightedPowerMap_zero (p ε L r τ : ℝ) :
    cappedWeightedPowerMap p ε L r τ (0 : E) = 0 := by
  simp only [cappedWeightedPowerMap, cappedRegularizedFlux, smul_zero]

theorem hasFDerivAt_cappedWeightedPowerMap (p ε L r τ : ℝ)
    (hε : 0 < ε) (hL : 0 < L) (hτ : 0 < τ) (a : E) :
    HasFDerivAt (cappedWeightedPowerMap p ε L r τ) (cappedWeightedPowerTensor p ε L r τ a) a := by
  let w0 : E → ℝ := fun y => cappedGradientBase ε L y ^ ((p - 2) / 4)
  let α0 := w0 a
  let α1 := cappedGradientBase 1 τ a ^ (r / 4)
  let T0 := cappedRegularizedTensor ((p + 2) / 2) 1 ε L a
  let T1 := cappedRegularizedTensor (r / 2 + 2) 1 1 τ a
  have he0 : (((p + 2) / 2) - 2) / 2 = (p - 2) / 4 := by ring
  have he1 : (r / 2 + 2 - 2) / 2 = r / 4 := by ring
  have hw : ContDiff ℝ (⊤ : ℕ∞) w0 := by
    simpa only [w0, he0] using capped_constitutive_weight_contDiff ((p + 2) / 2) ε L hε hL
  have h0 := (hw.differentiable (by simp) a).hasFDerivAt
  have horig := h0.smul (hasFDerivAt_id a)
  have hfun : (w0 • id) = (cappedRegularizedFlux ((p + 2) / 2) 1 ε L : E → E) := by
    funext y
    change w0 y • y = cappedRegularizedFlux ((p + 2) / 2) 1 ε L y
    simp only [cappedRegularizedFlux, one_mul, he0, w0]
  rw [hfun] at horig
  have hT0 : T0 = α0 • ContinuousLinearMap.id ℝ E + (fderiv ℝ w0 a).smulRight a :=
    (hasFDerivAt_cappedRegularizedFlux ((p + 2) / 2) 1 ε L hε hL a).unique horig
  have htest := hasFDerivAt_cappedRegularizedFlux (r / 2 + 2) 1 1 τ (by norm_num) hτ a
  have hvalue : cappedRegularizedFlux (r / 2 + 2) 1 1 τ a = α1 • a := by
    simp only [cappedRegularizedFlux, one_mul, he1, α1]
  have hΦ := h0.smul htest
  have hTensor : cappedWeightedPowerTensor p ε L r τ a =
      w0 a • T1 + (fderiv ℝ w0 a).smulRight (cappedRegularizedFlux (r / 2 + 2) 1 1 τ a) := by
    change α1 • T0 + α0 • T1 - (α0 * α1) • ContinuousLinearMap.id ℝ E = _
    rw [hT0, hvalue]
    ext v
    simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply, smul_add, smul_smul]
    module
  rw [hTensor]
  simpa only [cappedWeightedPowerMap, w0, T1, Pi.smul_apply] using! hΦ


end WeightedCalderon.CriticalRegularity
