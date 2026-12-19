module
public import AffineGradientInterpolation
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic
/-! Uniform affine-value/gradient interpolation with radius scaling.
Codex AI. Reuses the attributed actual interpolation proof and pinned
Apache-2.0 Mathlib real-power continuity. A small tolerance is constructed
before all functions, affine maps, centers and radii. PDE hypotheses remain
separate: this lemma requires the actual normalized Holder gradient bound. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Metric
open scoped NNReal
set_option autoImplicit false
set_option maxHeartbeats 5000000

theorem exists_uniform_affine_gradient_tolerance
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C a : ℝ≥0) (ha : 0<a) (τ : ℝ) (hτ : 0<τ) :
    ∃ η : ℝ,0<η ∧
      ∀ (u : E → ℝ) (φ : E →L[ℝ] ℝ) (c : ℝ) (x : E)
        (R : ℝ) (hR : 0<R),
      (∀ z∈ball x R,DifferentiableAt ℝ u z) →
      HolderOnWith (⟨(C : ℝ)/R^(a : ℝ),by positivity⟩ : ℝ≥0)
        a (fderiv ℝ u) (ball x R) →
      (∀ z∈ball x R,‖u z - c - φ (z - x)‖≤η*R) →
      ‖fderiv ℝ u x - φ‖≤τ := by
  have haReal : 0<(a : ℝ) := by exact_mod_cast ha
  have hCont : ContinuousAt (fun s : ℝ => (C : ℝ)*s^(a : ℝ)) 0 :=
    continuousAt_const.mul
      (Real.continuousAt_rpow_const 0 (a : ℝ) (Or.inr a.coe_nonneg))
  obtain ⟨d,hd,hNear⟩ := (Metric.continuousAt_iff.mp hCont) (τ/2) (by positivity)
  let t : ℝ := min (d/2) (1/2)
  have ht : 0<t := lt_min (by positivity) (by norm_num)
  have ht1 : t<1 := (min_le_right _ _).trans_lt (by norm_num)
  have htd : t<d := (min_le_left _ _).trans_lt (by linarith only [hd])
  have hSmallPower : (C : ℝ)*t^(a : ℝ)<τ/2 := by
    have hh := hNear (x:=t) (by
      simpa only [dist_zero_right,Real.norm_eq_abs,abs_of_pos ht] using htd)
    simpa only [Real.zero_rpow (ne_of_gt haReal),mul_zero,dist_zero_right,
      Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤(C : ℝ)*t^(a : ℝ))] using hh
  let η : ℝ := τ*t/8
  have hη : 0<η := by dsimp only [η];positivity
  refine ⟨η,hη,?_⟩
  intro u φ c x R hR hDiff hHolder hValue
  let H : ℝ≥0 := ⟨(C : ℝ)/R^(a : ℝ),by positivity⟩
  have hr : 0<t*R := mul_pos ht hR
  have hrR : t*R<R := by nlinarith only [ht1,hR]
  have hBound := norm_affine_gradient_sub_le_of_holder
    u φ c x (t*R) R (η*R) H a hr hrR (by positivity) hDiff hHolder hValue
  have hPow : (t*R)^(a : ℝ)=t^(a : ℝ)*R^(a : ℝ) :=
    Real.mul_rpow ht.le hR.le
  have hScale :
      2*(η*R)/(t*R)+(H : ℝ)*(t*R)^(a : ℝ)=
        2*η/t+(C : ℝ)*t^(a : ℝ) := by
    change 2*(η*R)/(t*R)+((C : ℝ)/R^(a : ℝ))*(t*R)^(a : ℝ)=_
    rw [hPow]
    field_simp [ne_of_gt ht,ne_of_gt hR,
      ne_of_gt (Real.rpow_pos_of_pos hR (a : ℝ))]
    <;> ring
  have hEtaScale : 2*η/t=τ/4 := by
    dsimp only [η]
    field_simp
    <;> ring
  rw [hScale,hEtaScale] at hBound
  exact hBound.trans (by linarith only [hSmallPower,hτ])

end WeightedCalderon.CriticalRegularity
