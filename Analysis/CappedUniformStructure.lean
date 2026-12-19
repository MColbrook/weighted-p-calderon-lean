module

public import CappedRegularizedEnergy
public import PDE.Analysis.Calculus.Gradient.HessianBounds
public import PDE.Analysis.Calculus.Gradient.HessianNorm

/-!
# Discharged global uniform structure of the doubly regularized density

The constants below are constructed from p,gamma,epsilon,L before the
arbitrary gradient vector. Mathlib's actual Riesz gradient is the capped
flux. The actual Hessian has a finite operator bound, the flux is globally
Lipschitz and strongly monotone, and the density is globally smooth.
These are properties of the actual constitutive density. Smoothness of a
weak PDE minimizer and uniform limiting estimates are separate obligations.

Reuse with attribution: PDEAtlas Team, gradient HessianBounds/HessianNorm,
commit 5667695a5658fd715b2b0066e961f33fe056b258, Apache-2.0.
Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open scoped InnerProductSpace ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

def cappedLowerConstant (p γ ε L : ℝ) : ℝ :=
  (γ * min (ε ^ ((p - 2) / 2)) ((ε + L) ^ ((p - 2) / 2))) * min 1 (p - 1)

def cappedUpperConstant (p γ ε L : ℝ) : ℝ :=
  (γ * max (ε ^ ((p - 2) / 2)) ((ε + L) ^ ((p - 2) / 2))) * max 1 (p - 1)

theorem cappedLowerConstant_pos (p γ ε L : ℝ) (hp : 1 < p) (hγ : 0 < γ)
    (hε : 0 < ε) (hL : 0 < L) : 0 < cappedLowerConstant p γ ε L := by
  exact mul_pos (mul_pos hγ (lt_min (Real.rpow_pos_of_pos hε _)
    (Real.rpow_pos_of_pos (add_pos hε hL) _)))
      (lt_min (by norm_num) (sub_pos.mpr hp))

theorem cappedUpperConstant_nonneg (p γ ε L : ℝ) (hγ : 0 ≤ γ) (hε : 0 < ε) :
    0 ≤ cappedUpperConstant p γ ε L := by
  exact mul_nonneg (mul_nonneg hγ
    ((Real.rpow_nonneg hε.le _).trans (le_max_left _ _)))
      (le_trans (by norm_num : (0 : ℝ) ≤ 1) (le_max_left _ _))

theorem gradient_cappedEnergyDensity (p γ ε L : ℝ) (hε : 0 < ε) (hL : 0 < L) (a : E) :
    gradient (cappedEnergyDensity p γ ε L : E → ℝ) a = cappedRegularizedFlux p γ ε L a := by
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt]
  exact hasFDerivAt_cappedEnergyDensity p γ ε L hε hL a

theorem cappedEnergyDensity_zero (p γ ε L : ℝ) : cappedEnergyDensity p γ ε L (0 : E) = 0 := by
  simp [cappedEnergyDensity]

theorem cappedRegularizedFlux_zero (p γ ε L : ℝ) : cappedRegularizedFlux p γ ε L (0 : E) = 0 := by
  simp [cappedRegularizedFlux]

theorem cappedEnergyDensity_hessian_norm_le (p γ ε L : ℝ) (hp : 1 < p)
    (hγ : 0 < γ) (hε : 0 < ε) (hL : 0 < L) (a : E) :
    ‖fderiv ℝ (fderiv ℝ (cappedEnergyDensity p γ ε L : E → ℝ)) a‖ ≤
      (cappedUpperConstant p γ ε L).toNNReal := by
  have hF2 : ContDiff ℝ 2 (cappedEnergyDensity p γ ε L : E → ℝ) :=
    (cappedEnergyDensity_contDiff p γ ε L hε hL).of_le (by simp)
  exact PDE.Analysis.norm_hessian_le_of_quadratic_le hF2.contDiffAt
    (cappedLowerConstant_pos p γ ε L hp hγ hε hL).le
    (fun v => (cappedEnergyHessian_global_bounds p γ ε L hp hγ.le hε hL a v).1)
    (fun v => (cappedEnergyHessian_global_bounds p γ ε L hp hγ.le hε hL a v).2)

theorem cappedRegularizedFlux_lipschitz (p γ ε L : ℝ) (hp : 1 < p)
    (hγ : 0 < γ) (hε : 0 < ε) (hL : 0 < L) :
    LipschitzWith (cappedUpperConstant p γ ε L).toNNReal (cappedRegularizedFlux p γ ε L : E → E) := by
  have hF2 : ContDiff ℝ 2 (cappedEnergyDensity p γ ε L : E → ℝ) :=
    (cappedEnergyDensity_contDiff p γ ε L hε hL).of_le (by simp)
  have heq : gradient (cappedEnergyDensity p γ ε L : E → ℝ) = cappedRegularizedFlux p γ ε L :=
    funext (gradient_cappedEnergyDensity p γ ε L hε hL)
  have h := PDE.Analysis.lipschitzWith_gradient_of_hessian_bound hF2
    (cappedEnergyDensity_hessian_norm_le p γ ε L hp hγ hε hL)
  simpa only [heq] using h

theorem cappedRegularizedFlux_strong_monotone (p γ ε L : ℝ) (hp : 1 < p)
    (hγ : 0 < γ) (hε : 0 < ε) (hL : 0 < L) (a b : E) :
    cappedLowerConstant p γ ε L * ‖a - b‖ ^ 2 ≤
      ⟪cappedRegularizedFlux p γ ε L a - cappedRegularizedFlux p γ ε L b, a - b⟫_ℝ := by
  have hF2 : ContDiff ℝ 2 (cappedEnergyDensity p γ ε L : E → ℝ) :=
    (cappedEnergyDensity_contDiff p γ ε L hε hL).of_le (by simp)
  have h := PDE.Analysis.strongMonotonicity_gradient_of_hessian_bound hF2
    (fun z v => (cappedEnergyHessian_global_bounds p γ ε L hp hγ.le hε hL z v).1) a b
  simpa only [gradient_cappedEnergyDensity p γ ε L hε hL, cappedLowerConstant, pow_two, mul_assoc] using h

theorem cappedRegularizedFlux_linear_growth (p γ ε L : ℝ) (hp : 1 < p)
    (hγ : 0 < γ) (hε : 0 < ε) (hL : 0 < L) (a : E) :
    ‖cappedRegularizedFlux p γ ε L a‖ ≤
      (cappedUpperConstant p γ ε L).toNNReal * ‖a‖ := by
  have h := (cappedRegularizedFlux_lipschitz p γ ε L hp hγ hε hL).norm_sub_le a 0
  simpa only [cappedRegularizedFlux_zero, sub_zero] using h


end WeightedCalderon.CriticalRegularity
