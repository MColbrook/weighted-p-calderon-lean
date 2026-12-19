module

public import CappedRelativeTensorNorm

/-!
# Uniform scalar parameters for a true defining-function barrier

These positive parameters depend on p, the fixed geometry/datum budgets
and the defining-function height band.  They are chosen before every
constitutive epsilon,L.  Their two actual inequalities are the negative
normal-Hessian dominance and positive profile-slope margin used by the
subsequent true capped-flux barrier construction.  This scalar lemma does
not itself assert a PDE comparison or a boundary gradient estimate.
Author: Codex AI.  Reuse: Mathlib ordered field and
real exponential proofs; kernel-checked scalar algebra only.
-/

@[expose] public section
noncomputable section

namespace WeightedCalderon.CriticalRegularity

open scoped InnerProductSpace ContDiff

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

def boundaryBarrierSlope (n : ℕ) (p c G B R : ℝ) : ℝ :=
  1 + ((n : ℝ)*max 1 (p-1)*G+B*R+1)/(min 1 (p-1)*c)

def boundaryBarrierDatumBudget (n : ℕ) (p F B D : ℝ) : ℝ :=
  1 + (n : ℝ)*max 1 (p-1)*F+B*D

def boundaryBarrierAmplitude (n : ℕ) (p c F G B D R d0 : ℝ) : ℝ :=
  boundaryBarrierDatumBudget n p F B D * Real.exp (boundaryBarrierSlope n p c G B R*d0)/
    boundaryBarrierSlope n p c G B R

theorem boundaryBarrierSlope_pos (n : ℕ) (p c G B R : ℝ)
    (hp : 1 < p) (hc : 0 < c) (hG : 0 ≤ G) (hB : 0 ≤ B) (hR : 0 ≤ R) :
    0 < boundaryBarrierSlope n p c G B R := by
  have hm : 0 < min 1 (p-1) := lt_min (by norm_num) (sub_pos.mpr hp)
  have hM : 0 ≤ max 1 (p-1) := zero_le_one.trans (le_max_left _ _)
  unfold boundaryBarrierSlope
  positivity

theorem boundaryBarrierSlope_dominates (n : ℕ) (p c G B R : ℝ)
    (hp : 1 < p) (hc : 0 < c) :
    (n : ℝ)*max 1 (p-1)*G+B*R+1 ≤
      boundaryBarrierSlope n p c G B R*min 1 (p-1)*c := by
  have hm : 0 < min 1 (p-1) := lt_min (by norm_num) (sub_pos.mpr hp)
  have hd : min 1 (p-1)*c ≠ 0 := (mul_pos hm hc).ne'
  have he : boundaryBarrierSlope n p c G B R*min 1 (p-1)*c =
      min 1 (p-1)*c + ((n : ℝ)*max 1 (p-1)*G+B*R+1) := by
    unfold boundaryBarrierSlope
    rw [mul_assoc,add_mul,one_mul,div_mul_cancel₀ _ hd]
  rw [he]
  exact le_add_of_nonneg_left (mul_nonneg hm.le hc.le)

theorem boundaryBarrierDatumBudget_pos (n : ℕ) (p F B D : ℝ)
    (hF : 0 ≤ F) (hB : 0 ≤ B) (hD : 0 ≤ D) :
    0 < boundaryBarrierDatumBudget n p F B D := by
  have hM : 0 ≤ max 1 (p-1) := zero_le_one.trans (le_max_left _ _)
  unfold boundaryBarrierDatumBudget
  positivity

theorem boundaryBarrierAmplitude_pos (n : ℕ) (p c F G B D R d0 : ℝ)
    (hp : 1 < p) (hc : 0 < c) (hF : 0 ≤ F) (hG : 0 ≤ G)
    (hB : 0 ≤ B) (hD : 0 ≤ D) (hR : 0 ≤ R) :
    0 < boundaryBarrierAmplitude n p c F G B D R d0 := by
  unfold boundaryBarrierAmplitude
  exact div_pos (mul_pos (boundaryBarrierDatumBudget_pos n p F B D hF hB hD) (Real.exp_pos _))
    (boundaryBarrierSlope_pos n p c G B R hp hc hG hB hR)

theorem boundaryBarrier_profile_slope_lower (n : ℕ) (p c F G B D R d0 ρ : ℝ)
    (hp : 1 < p) (hc : 0 < c) (hF : 0 ≤ F) (hG : 0 ≤ G)
    (hB : 0 ≤ B) (hD : 0 ≤ D) (hR : 0 ≤ R) (hρ : ρ ≤ d0) :
    boundaryBarrierDatumBudget n p F B D ≤
      boundaryBarrierAmplitude n p c F G B D R d0*
        boundaryBarrierSlope n p c G B R*Real.exp (-boundaryBarrierSlope n p c G B R*ρ) := by
  let k := boundaryBarrierSlope n p c G B R
  let Q := boundaryBarrierDatumBudget n p F B D
  have hk : 0 < k := boundaryBarrierSlope_pos n p c G B R hp hc hG hB hR
  have hQ : 0 < Q := boundaryBarrierDatumBudget_pos n p F B D hF hB hD
  have he : boundaryBarrierAmplitude n p c F G B D R d0*k*Real.exp (-k*ρ)=
      Q*Real.exp (k*(d0-ρ)) := by
    unfold boundaryBarrierAmplitude
    change Q*Real.exp (k*d0)/k*k*Real.exp (-k*ρ)=_
    rw [div_mul_cancel₀ _ hk.ne',mul_assoc,← Real.exp_add]
    congr 1
    ring
  change Q ≤ boundaryBarrierAmplitude n p c F G B D R d0*k*Real.exp (-k*ρ)
  rw [he]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left
    (Real.one_le_exp (mul_nonneg hk.le (sub_nonneg.mpr hρ))) hQ.le

end WeightedCalderon.CriticalRegularity
