module

public import FluxDerivative
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.MeanValue

/-! Global strong monotonicity from an actual coercive Frechet derivative.
The literal scalar derivative along each affine segment is proved and
Mathlib's real mean-value theorem supplies the global inequality. No
potential or desired monotonicity conclusion is assumed. The companion
norm bound gives an actual global Lipschitz map.
Author: Codex AI. Reuse: Mathlib mean-value and
inner-product derivative theorems, Apache-2.0. -/

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace WeightedCalderon.Extension

open MeasureTheory Set
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

 theorem strong_monotone_of_hasFDerivAt_coercive (F : E → E) (D : E → E →L[ℝ] E)
    (hD : ∀ x,HasFDerivAt F (D x) x) (m : ℝ)
    (hm : ∀ x v,m*‖v‖^2≤⟪D x v,v⟫_ℝ) (a b : E) :
    m*‖a-b‖^2≤⟪F a-F b,a-b⟫_ℝ := by
  let v := a-b
  let g : ℝ → ℝ := fun t ↦ ⟪F (b+t • v),v⟫_ℝ
  have hg (t : ℝ) : HasDerivAt g ⟪D (b+t • v) v,v⟫_ℝ t := by
    have hp : HasDerivAt (fun s : ℝ ↦ b+s • v) v t := by
      simpa only [one_smul,id_eq] using ((hasDerivAt_id t).smul_const v).const_add b
    have hF := (hD (b+t • v)).comp_hasDerivAt t hp
    have hc : HasDerivAt (fun _ : ℝ ↦ v) (0 : E) t := hasDerivAt_const t v
    simpa only [g,Function.comp_apply,inner_zero_left,inner_zero_right,zero_add,add_zero] using hF.inner ℝ hc
  have h := mul_sub_le_image_sub_of_le_deriv (fun t ↦ (hg t).differentiableAt)
    (C := m*‖v‖^2) (fun t ↦ by rw [(hg t).deriv];exact hm _ v)
    (x := (0 : ℝ)) (y := 1) (by norm_num)
  have he : b+v=a := by dsimp only [v];abel
  simpa only [g,one_smul,zero_smul,add_zero,he,sub_zero,mul_one,← inner_sub_left] using h

 theorem lipschitz_of_hasFDerivAt_norm_bound (F : E → E) (D : E → E →L[ℝ] E)
    (hD : ∀ x,HasFDerivAt F (D x) x) (C : NNReal) (hC : ∀ x,‖D x‖≤C) :
    LipschitzWith C F := by
  apply lipschitzWith_of_nnnorm_fderiv_le (fun x ↦ (hD x).differentiableAt)
  intro x
  rw [(hD x).fderiv]
  exact_mod_cast hC x

end WeightedCalderon.Extension
