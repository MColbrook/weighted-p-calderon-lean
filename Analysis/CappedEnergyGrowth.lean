module

public import CappedUniformStructure
public import PDE.Analysis.Calculus.Gradient.QuadraticGrowth

/-!
# Actual quadratic growth and integrability of the capped potential

The density and its derivative vanish at zero. The constructed global
Hessian constants therefore give genuine quadratic upper/lower bounds and
integrable energies on every actual vector L2 class. No finite-energy
premise or minimizer regularity is added.
Reuse: PDEAtlas Team's proved quadratic-growth/Hessian comparison lemmas,
commit 5667695a5658fd715b2b0066e961f33fe056b258, Apache-2.0.
Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter
open scoped InnerProductSpace ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

theorem fderiv_cappedEnergyDensity_zero (p γ ε L : ℝ) (hε : 0 < ε) (hL : 0 < L) :
    fderiv ℝ (cappedEnergyDensity p γ ε L : E → ℝ) 0 = 0 := by
  rw [fderiv_cappedEnergyDensity p γ ε L hε hL, cappedRegularizedFlux_zero, map_zero]

theorem cappedEnergyDensity_quadratic_lower (p γ ε L : ℝ) (hp : 1 < p)
    (hγ : 0 < γ) (hε : 0 < ε) (hL : 0 < L) (a : E) :
    (cappedLowerConstant p γ ε L / 4) * ‖a‖ ^ 2 ≤ cappedEnergyDensity p γ ε L a := by
  have hF2 : ContDiff ℝ 2 (cappedEnergyDensity p γ ε L : E → ℝ) :=
    (cappedEnergyDensity_contDiff p γ ε L hε hL).of_le (by simp)
  have h := PDE.Analysis.quadratic_lower_bound_of_hessian_bound hF2
    (cappedLowerConstant_pos p γ ε L hp hγ hε hL)
    (fun z v => (cappedEnergyHessian_global_bounds p γ ε L hp hγ.le hε hL z v).1) a
  simpa only [cappedEnergyDensity_zero, fderiv_cappedEnergyDensity_zero p γ ε L hε hL,
    abs_zero, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_div, zero_add, sub_zero] using h

theorem cappedEnergyDensity_abs_quadratic_upper (p γ ε L : ℝ) (hp : 1 < p)
    (hγ : 0 < γ) (hε : 0 < ε) (hL : 0 < L) (a : E) :
    |cappedEnergyDensity p γ ε L a| ≤
      ((cappedUpperConstant p γ ε L).toNNReal + 1) * ‖a‖ ^ 2 := by
  have hF2 : ContDiff ℝ 2 (cappedEnergyDensity p γ ε L : E → ℝ) :=
    (cappedEnergyDensity_contDiff p γ ε L hε hL).of_le (by simp)
  have heq : gradient (cappedEnergyDensity p γ ε L : E → ℝ) = cappedRegularizedFlux p γ ε L :=
    funext (gradient_cappedEnergyDensity p γ ε L hε hL)
  have hLip : LipschitzWith (cappedUpperConstant p γ ε L).toNNReal
      (gradient (cappedEnergyDensity p γ ε L : E → ℝ)) := by
    rw [heq]
    exact cappedRegularizedFlux_lipschitz p γ ε L hp hγ hε hL
  have h := PDE.Analysis.abs_le_quadratic_of_lipschitzWith_fderiv
    (hF2.differentiable (by norm_num)) (PDE.Analysis.lipschitzWith_fderiv_of_gradient hLip) a
  simpa only [cappedEnergyDensity_zero, fderiv_cappedEnergyDensity_zero p γ ε L hε hL,
    abs_zero, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add] using h

theorem cappedEnergyDensity_nonneg (p γ ε L : ℝ) (hp : 1 < p)
    (hγ : 0 < γ) (hε : 0 < ε) (hL : 0 < L) (a : E) :
    0 ≤ cappedEnergyDensity p γ ε L a :=
  (mul_nonneg (div_nonneg (cappedLowerConstant_pos p γ ε L hp hγ hε hL).le (by norm_num))
    (sq_nonneg _)).trans (cappedEnergyDensity_quadratic_lower p γ ε L hp hγ hε hL a)

theorem cappedEnergyDensity_convex (p γ ε L : ℝ) (hp : 1 < p)
    (hγ : 0 < γ) (hε : 0 < ε) (hL : 0 < L) :
    ConvexOn ℝ univ (cappedEnergyDensity p γ ε L : E → ℝ) := by
  have hF2 : ContDiff ℝ 2 (cappedEnergyDensity p γ ε L : E → ℝ) :=
    (cappedEnergyDensity_contDiff p γ ε L hε hL).of_le (by simp)
  exact ((PDE.Analysis.strongConvexOn_of_hessian_bound hF2
    (fun z v => (cappedEnergyHessian_global_bounds p γ ε L hp hγ.le hε hL z v).1)).strictConvexOn
      (cappedLowerConstant_pos p γ ε L hp hγ hε hL)).convexOn

theorem cappedEnergyDensity_integrable_of_memLp {α : Type*} [MeasurableSpace α] {ν : Measure α}
    (p γ ε L : ℝ) (hp : 1 < p) (hγ : 0 < γ) (hε : 0 < ε) (hL : 0 < L)
    {G : α → E} (hG : MemLp G 2 ν) :
    Integrable (fun x => cappedEnergyDensity p γ ε L (G x)) ν := by
  have hi : Integrable (fun x => ‖G x‖ ^ 2) ν := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      hG.integrable_norm_rpow (by norm_num : (2 : ENNReal) ≠ 0) (by norm_num : (2 : ENNReal) ≠ ⊤)
  apply (hi.const_mul ((cappedUpperConstant p γ ε L).toNNReal + 1)).mono'
    ((cappedEnergyDensity_contDiff p γ ε L hε hL).continuous.comp_aestronglyMeasurable hG.aestronglyMeasurable)
  exact Eventually.of_forall (fun x => by
    simpa only [Real.norm_eq_abs] using cappedEnergyDensity_abs_quadratic_upper p γ ε L hp hγ hε hL (G x))


end WeightedCalderon.CriticalRegularity
