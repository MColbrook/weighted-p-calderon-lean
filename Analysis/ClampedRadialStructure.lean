module

public import ClampedRadialTensor
public import StrongMonotoneDerivative
public import PDE.Analysis.Calculus.Gradient.HessianNorm

/-! Proved global Lipschitz and strong monotonicity of the exact radial flux.
The true derivative tensor is symmetric and satisfies genuine uniform
quadratic bounds. The attributed positive symmetric bilinear norm theorem
bounds its actual operator norm; the real derivative/mean-value bridges
then give global Lipschitz and strong monotonicity. No global coercivity
or smoothness of a PDE solution is supplied as a certificate.
Author: Codex AI. Reuse: PDEAtlas Team Apache-2.0,
commit 5667695a5658fd715b2b0066e961f33fe056b258, actual symmetric bilinear
opNorm_le_of_quadratic_le; Mathlib Riesz/innerSL norm and real mean value. -/

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace WeightedCalderon.Extension

open MeasureTheory Set
open scoped InnerProductSpace ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

 def clampedFluxLower (p C : ℝ) : ℝ :=
  Real.exp (-|(p-2)/2| * C)*min 1 (p-1)

 def clampedFluxUpper (p C : ℝ) : ℝ :=
  Real.exp (|(p-2)/2| * C)*max 1 (p-1)

 theorem clampedFluxLower_pos (p : ℝ) (hp : 1<p) (C : ℝ) :
    0<clampedFluxLower p C :=
  mul_pos (Real.exp_pos _) (lt_min (by norm_num) (sub_pos.mpr hp))

 theorem clampedRadialTensor_symmetric (p : ℝ) (ell χ : ℝ → ℝ) (A : ℝ) (z v w : E) :
    ⟪clampedRadialTensor p ell χ A z v,w⟫_ℝ=
      ⟪clampedRadialTensor p ell χ A z w,v⟫_ℝ := by
  simp only [clampedRadialTensor,add_apply,smul_apply,ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply,innerSL_apply_apply,inner_add_left,real_inner_smul_left,
    smul_eq_mul]
  rw [real_inner_comm v w]
  ring

 theorem clampedRadialTensor_norm_le (p : ℝ) (hp : 1<p)
    (ell χ : ℝ → ℝ) (A C : ℝ) (hell : ∀ t,‖ell t‖≤C)
    (hχ : ∀ t,0≤χ t ∧ χ t≤1) (z : E) :
    ‖clampedRadialTensor p ell χ A z‖≤(clampedFluxUpper p C).toNNReal := by
  let T := clampedRadialTensor (E := E) p ell χ A z
  let B : E →L[ℝ] E →L[ℝ] ℝ := (innerSL ℝ).comp T
  have hs : ∀ v w,B v w=B w v := clampedRadialTensor_symmetric p ell χ A z
  have hl (v : E) : 0≤B v v := by
    change 0≤⟪T v,v⟫_ℝ
    rw [real_inner_comm]
    exact (mul_nonneg (clampedFluxLower_pos p hp C).le (sq_nonneg _)).trans
      (clampedRadialTensor_global_bounds p hp ell χ A C hell hχ z v).1
  have hu (v : E) : B v v≤clampedFluxUpper p C*‖v‖^2 := by
    change ⟪T v,v⟫_ℝ≤_
    rw [real_inner_comm]
    exact (clampedRadialTensor_global_bounds p hp ell χ A C hell hχ z v).2
  have hB := PDE.Analysis.opNorm_le_of_quadratic_le B hs hl hu
  apply T.opNorm_le_bound (NNReal.coe_nonneg _)
  intro v
  have heq : ‖T v‖=‖B v‖ := by
    dsimp only [B,ContinuousLinearMap.comp_apply]
    rw [innerSL_apply_norm]
  rw [heq]
  exact (B.le_opNorm v).trans (mul_le_mul_of_nonneg_right hB (norm_nonneg v))

 theorem clampedRadialFlux_lipschitz (p : ℝ) (hp : 1<p)
    (ell χ : ℝ → ℝ) (A C : ℝ) (hell : ∀ t,‖ell t‖≤C)
    (hχ : ∀ t,0≤χ t ∧ χ t≤1) (hderiv : ∀ t,HasDerivAt ell (χ t) t)
    (hleft : ∀ t,t≤A → ell t=ell A) :
    LipschitzWith (clampedFluxUpper p C).toNNReal (clampedRadialFlux (E := E) p ell A) :=
  lipschitz_of_hasFDerivAt_norm_bound (clampedRadialFlux p ell A)
    (clampedRadialTensor p ell χ A) (hasFDerivAt_clampedRadialFlux p ell χ A hderiv hleft)
    (clampedFluxUpper p C).toNNReal (clampedRadialTensor_norm_le p hp ell χ A C hell hχ)

 theorem clampedRadialFlux_strong_monotone (p : ℝ) (hp : 1<p)
    (ell χ : ℝ → ℝ) (A C : ℝ) (hell : ∀ t,‖ell t‖≤C)
    (hχ : ∀ t,0≤χ t ∧ χ t≤1) (hderiv : ∀ t,HasDerivAt ell (χ t) t)
    (hleft : ∀ t,t≤A → ell t=ell A) (a b : E) :
    clampedFluxLower p C*‖a-b‖^2≤
      ⟪clampedRadialFlux p ell A a-clampedRadialFlux p ell A b,a-b⟫_ℝ := by
  apply strong_monotone_of_hasFDerivAt_coercive (clampedRadialFlux p ell A)
    (clampedRadialTensor p ell χ A) (hasFDerivAt_clampedRadialFlux p ell χ A hderiv hleft)
    (clampedFluxLower p C) ?_ a b
  intro z v
  rw [real_inner_comm]
  exact (clampedRadialTensor_global_bounds p hp ell χ A C hell hχ z v).1

end WeightedCalderon.Extension
