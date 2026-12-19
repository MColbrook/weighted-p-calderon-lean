module

public import CappedRegularizedFlux
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The actual smooth globally uniformly elliptic capped potential

The potential is the genuine one-dimensional radial primitive. FTC and the
chain rule identify its actual Frechet gradient with the doubly regularized
flux, and its actual Hessian with the tensor already proved globally bounded
and coercive. Smoothness is deduced from this actual derivative; it is not
supplied as a regularity certificate for a variational minimizer.
Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set
open scoped InnerProductSpace ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

def cappedRadialCoefficient (p ε L t : ℝ) : ℝ :=
  (ε + L * t / (L + t)) ^ ((p - 2) / 2)

def cappedEnergyDensity (p γ ε L : ℝ) (a : E) : ℝ :=
  (γ / 2) * ∫ t in (0 : ℝ)..‖a‖ ^ 2, cappedRadialCoefficient p ε L t

def cappedEnergyHessian (p γ ε L : ℝ) (a : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  (innerSL ℝ).comp (cappedRegularizedTensor p γ ε L a)

theorem cappedRadialCoefficient_continuousAt (p ε L : ℝ) (hε : 0 < ε) (hL : 0 < L)
    (t : ℝ) (ht : 0 ≤ t) : ContinuousAt (cappedRadialCoefficient p ε L) t := by
  have hd : 0 < L + t := add_pos_of_pos_of_nonneg hL ht
  have hb : 0 < ε + L * t / (L + t) :=
    add_pos_of_pos_of_nonneg hε (div_nonneg (mul_nonneg hL.le ht) hd.le)
  exact (continuousAt_const.add ((continuousAt_const.mul continuousAt_id).div
    (continuousAt_const.add continuousAt_id) hd.ne')).rpow_const (Or.inl hb.ne')

theorem hasFDerivAt_cappedEnergyDensity (p γ ε L : ℝ) (hε : 0 < ε) (hL : 0 < L) (a : E) :
    HasFDerivAt (cappedEnergyDensity p γ ε L) (innerSL ℝ (cappedRegularizedFlux p γ ε L a)) a := by
  have hc : ContinuousOn (cappedRadialCoefficient p ε L) (uIcc (0 : ℝ) (‖a‖ ^ 2)) := by
    intro t ht
    rw [uIcc_of_le (sq_nonneg ‖a‖)] at ht
    exact (cappedRadialCoefficient_continuousAt p ε L hε hL t ht.1).continuousWithinAt
  have hm : Measurable (cappedRadialCoefficient p ε L) := by
    unfold cappedRadialCoefficient
    fun_prop
  have hprim := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable)
    hm.stronglyMeasurable.stronglyMeasurableAtFilter
    (cappedRadialCoefficient_continuousAt p ε L hε hL (‖a‖ ^ 2) (sq_nonneg _))
  have hf := (hprim.comp_hasFDerivAt a (hasStrictFDerivAt_norm_sq a).hasFDerivAt).const_mul (γ / 2)
  convert! hf using 1
  ext v
  simp only [cappedRegularizedFlux, cappedGradientBase, cappedRadialCoefficient,
    innerSL_apply_apply, real_inner_smul_left, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, smul_apply, smul_eq_mul]
  ring

theorem fderiv_cappedEnergyDensity (p γ ε L : ℝ) (hε : 0 < ε) (hL : 0 < L) (a : E) :
    fderiv ℝ (cappedEnergyDensity p γ ε L) a = innerSL ℝ (cappedRegularizedFlux p γ ε L a) :=
  (hasFDerivAt_cappedEnergyDensity p γ ε L hε hL a).fderiv

theorem cappedEnergyDensity_contDiff (p γ ε L : ℝ) (hε : 0 < ε) (hL : 0 < L) :
    ContDiff ℝ ∞ (cappedEnergyDensity p γ ε L : E → ℝ) := by
  rw [contDiff_infty_iff_fderiv]
  refine ⟨fun a => (hasFDerivAt_cappedEnergyDensity p γ ε L hε hL a).differentiableAt, ?_⟩
  have hinner : ContDiff ℝ ∞ (fun a : E => innerSL ℝ (cappedRegularizedFlux p γ ε L a)) :=
    (innerSL ℝ).contDiff.comp (cappedRegularizedFlux_contDiff p γ ε L hε hL)
  have heq : fderiv ℝ (cappedEnergyDensity p γ ε L) =
      (fun a : E => innerSL ℝ (cappedRegularizedFlux p γ ε L a)) :=
    funext (fderiv_cappedEnergyDensity p γ ε L hε hL)
  rw [heq]
  exact hinner

theorem hasFDerivAt_fderiv_cappedEnergyDensity (p γ ε L : ℝ) (hε : 0 < ε) (hL : 0 < L) (a : E) :
    HasFDerivAt (fderiv ℝ (cappedEnergyDensity p γ ε L)) (cappedEnergyHessian p γ ε L a) a := by
  have h := (innerSL ℝ).hasFDerivAt.comp a (hasFDerivAt_cappedRegularizedFlux p γ ε L hε hL a)
  convert! h using 1
  funext z
  exact fderiv_cappedEnergyDensity p γ ε L hε hL z

theorem cappedEnergyHessian_apply (p γ ε L : ℝ) (a v w : E) :
    cappedEnergyHessian p γ ε L a v w = ⟪cappedRegularizedTensor p γ ε L a v, w⟫_ℝ := rfl

theorem cappedEnergyHessian_global_bounds (p γ ε L : ℝ) (hp : 1 < p) (hγ : 0 ≤ γ)
    (hε : 0 < ε) (hL : 0 < L) (a v : E) :
    (γ * min (ε ^ ((p - 2) / 2)) ((ε + L) ^ ((p - 2) / 2))) * min 1 (p - 1) * ‖v‖ ^ 2 ≤
      fderiv ℝ (fderiv ℝ (cappedEnergyDensity p γ ε L)) a v v ∧
    fderiv ℝ (fderiv ℝ (cappedEnergyDensity p γ ε L)) a v v ≤
      (γ * max (ε ^ ((p - 2) / 2)) ((ε + L) ^ ((p - 2) / 2))) * max 1 (p - 1) * ‖v‖ ^ 2 := by
  rw [(hasFDerivAt_fderiv_cappedEnergyDensity p γ ε L hε hL a).fderiv,
    cappedEnergyHessian_apply, real_inner_comm]
  exact cappedRegularizedTensor_global_bounds p γ ε L hp hγ hε hL a v


end WeightedCalderon.CriticalRegularity
