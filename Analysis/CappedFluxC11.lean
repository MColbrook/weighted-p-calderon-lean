module

public import CappedBasePowerLipschitz

/-!
# The actual canonical capped flux has a globally Lipschitz derivative

The rational cap is not constant outside a ball.  Its tensor is rewritten
using the bounded globally Lipschitz vector z/(L+norm(z)^2) and powers of
its positive bounded scalar base.  Actual rank-one operator estimates
then prove global Lipschitz regularity of the true Frechet derivative,
for each fixed positive epsilon and L.  This makes no uniform-in-cap
claim and assumes no regularity of a PDE solution.
Author: Codex AI.  Reuse: the preceding proved
rational-coordinate/power bounds, the actual capped derivative identity,
and Mathlib normed operator, inner-product and Lipschitz algebra.
-/

@[expose] public section
noncomputable section

namespace WeightedCalderon.CriticalRegularity

open scoped InnerProductSpace ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

def cappedRankOne (u : E) : E →L[ℝ] E := (innerSL ℝ u).smulRight u

theorem cappedRankOne_norm_le (u : E) : ‖cappedRankOne u‖ ≤ ‖u‖ ^ 2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg _)
  intro w
  change ‖⟪u,w⟫_ℝ • u‖ ≤ _
  calc
    _ = |⟪u,w⟫_ℝ| * ‖u‖ := by rw [norm_smul,Real.norm_eq_abs]
    _ ≤ (‖u‖ * ‖w‖) * ‖u‖ := mul_le_mul_of_nonneg_right (abs_real_inner_le_norm u w) (norm_nonneg u)
    _ = _ := by ring

theorem cappedRankOne_sub_norm_le (u v : E) :
    ‖cappedRankOne u - cappedRankOne v‖ ≤ (‖u‖ + ‖v‖) * ‖u-v‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  have he : (cappedRankOne u - cappedRankOne v) w =
      ⟪u,w⟫_ℝ • (u-v) + ⟪u-v,w⟫_ℝ • v := by
    simp only [cappedRankOne,ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.smulRight_apply,innerSL_apply_apply,
      inner_sub_left,smul_sub,sub_smul]
    abel
  rw [he]
  calc
    _ ≤ ‖⟪u,w⟫_ℝ • (u-v)‖ + ‖⟪u-v,w⟫_ℝ • v‖ := norm_add_le _ _
    _ = |⟪u,w⟫_ℝ| * ‖u-v‖ + |⟪u-v,w⟫_ℝ| * ‖v‖ := by
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
    _ ≤ (‖u‖*‖w‖)*‖u-v‖ + (‖u-v‖*‖w‖)*‖v‖ := by
      gcongr
      · exact abs_real_inner_le_norm u w
      · exact abs_real_inner_le_norm (u-v) w
    _ = _ := by ring

theorem cappedRegularizedTensor_rational_representation (p γ ε L : ℝ)
    (hε : 0 < ε) (hL : 0 < L) (a : E) :
    cappedRegularizedTensor p γ ε L a =
      (γ * cappedGradientBase ε L a ^ ((p-2)/2)) • ContinuousLinearMap.id ℝ E +
      (γ * (p-2) * L^2) •
        ((cappedGradientBase ε L a ^ ((p-2)/2-1)) • cappedRankOne (cappedRationalVector L a)) := by
  have hd : L + ‖a‖ ^ 2 ≠ 0 := (add_pos_of_pos_of_nonneg hL (sq_nonneg _)).ne'
  have hb : cappedGradientBase ε L a ≠ 0 := (cappedGradientBase_pos ε L hε hL a).ne'
  have hden : (L + ‖a‖ ^ 2) ^ 2 * cappedGradientBase ε L a ≠ 0 := mul_ne_zero (pow_ne_zero 2 hd) hb
  have hp := Real.rpow_sub_one hb ((p-2)/2)
  ext w
  simp only [cappedRegularizedTensor,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply,cappedRankOne,cappedRationalVector,
    innerSL_apply_apply,real_inner_smul_left,smul_smul]
  rw [hp]
  congr 1
  congr 1
  generalize heD : L + ‖a‖ ^ 2 = den at *
  generalize heB : cappedGradientBase ε L a = base at *
  field_simp [hd,hb,hden] <;> ring_nf <;> field_simp [hd,hb,hden] <;> ring

theorem exists_lipschitz_fderiv_cappedRegularizedFlux (p γ ε L : ℝ)
    (hε : 0 < ε) (hL : 0 < L) :
    ∃ K : NNReal,LipschitzWith K (fderiv ℝ (cappedRegularizedFlux p γ ε L : E → E)) := by
  let r := (p-2)/2
  let M := max (ε ^ (r-1)) ((ε+L) ^ (r-1))
  let V := 1 + L⁻¹
  let K0 : NNReal := (cappedBasePowerLipConstant r ε L).toNNReal
  let K1 : NNReal := (cappedBasePowerLipConstant (r-1) ε L).toNNReal
  let Kv : NNReal := (3/L).toNNReal
  let H : E → E →L[ℝ] E := fun a =>
    (cappedGradientBase ε L a ^ (r-1)) • cappedRankOne (cappedRationalVector L a)
  let KH := 2*M*V*(Kv : ℝ) + (K1 : ℝ)*V^2
  let K := |γ| *((K0 : ℝ)+|p-2| *L^2*KH)
  have hM : 0 ≤ M := (Real.rpow_pos_of_pos hε _).le.trans (le_max_left _ _)
  have hV : 0 ≤ V := by dsimp only [V]; positivity
  have hKH : 0 ≤ KH := by dsimp only [KH]; positivity
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have h0 (x y : E) :
      |cappedGradientBase ε L x ^ r - cappedGradientBase ε L y ^ r| ≤ K0*‖x-y‖ := by
    simpa only [Real.norm_eq_abs] using (cappedBasePower_lipschitz r ε L hε hL).norm_sub_le x y
  have h1 (x y : E) :
      |cappedGradientBase ε L x ^ (r-1) - cappedGradientBase ε L y ^ (r-1)| ≤ K1*‖x-y‖ := by
    simpa only [Real.norm_eq_abs] using (cappedBasePower_lipschitz (r-1) ε L hε hL).norm_sub_le x y
  have hv (x y : E) : ‖cappedRationalVector L x-cappedRationalVector L y‖ ≤ Kv*‖x-y‖ :=
    (cappedRationalVector_lipschitz L hL).norm_sub_le x y
  have hB (x : E) : |cappedGradientBase ε L x ^ (r-1)| ≤ M := by
    rw [abs_of_pos (Real.rpow_pos_of_pos (cappedGradientBase_pos ε L hε hL x) _)]
    exact (cappedGradientBase_rpow_bounds (r-1) ε L hε hL x).2
  have hvec (x : E) : ‖cappedRationalVector L x‖ ≤ V := cappedRationalVector_norm_le L hL x
  have hH (x y : E) : ‖H x-H y‖ ≤ KH*‖x-y‖ := by
    let sx := cappedGradientBase ε L x ^ (r-1)
    let sy := cappedGradientBase ε L y ^ (r-1)
    let ox := cappedRankOne (cappedRationalVector L x)
    let oy := cappedRankOne (cappedRationalVector L y)
    have he : H x-H y = sx • (ox-oy)+(sx-sy) • oy := by
      dsimp only [H,sx,sy,ox,oy]
      simp only [smul_sub,sub_smul]
      abel
    have ho : ‖ox-oy‖ ≤ (2*V*(Kv : ℝ))*‖x-y‖ := by
      refine (cappedRankOne_sub_norm_le _ _).trans ?_
      have hn := mul_le_mul (add_le_add (hvec x) (hvec y)) (hv x y)
        (norm_nonneg _) (add_nonneg hV hV)
      exact hn.trans_eq (by ring)
    have hoy : ‖oy‖ ≤ V^2 :=
      (cappedRankOne_norm_le _).trans (pow_le_pow_left₀ (norm_nonneg _) (hvec y) 2)
    rw [he]
    calc
      _ ≤ ‖sx • (ox-oy)‖+‖(sx-sy) • oy‖ := norm_add_le _ _
      _ = |sx| *‖ox-oy‖+|sx-sy| *‖oy‖ := by rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
      _ ≤ M*((2*V*(Kv : ℝ))*‖x-y‖)+((K1 : ℝ)*‖x-y‖)*V^2 :=
        add_le_add (mul_le_mul (hB x) ho (norm_nonneg _) hM)
          (mul_le_mul (h1 x y) hoy (norm_nonneg _) (by positivity))
      _ = KH*‖x-y‖ := by dsimp only [KH]; ring
  have hId : ‖ContinuousLinearMap.id ℝ E‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun v => by simp)
  have hform (x : E) : fderiv ℝ (cappedRegularizedFlux p γ ε L : E → E) x =
      (γ * cappedGradientBase ε L x ^ r) • ContinuousLinearMap.id ℝ E + (γ*(p-2)*L^2) • H x := by
    rw [(hasFDerivAt_cappedRegularizedFlux p γ ε L hε hL x).fderiv]
    exact cappedRegularizedTensor_rational_representation p γ ε L hε hL x
  refine ⟨K.toNNReal,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  simp only [dist_eq_norm,Real.coe_toNNReal _ hK]
  have he : fderiv ℝ (cappedRegularizedFlux p γ ε L : E → E) x-
      fderiv ℝ (cappedRegularizedFlux p γ ε L : E → E) y =
      (γ*(cappedGradientBase ε L x ^ r-cappedGradientBase ε L y ^ r)) • ContinuousLinearMap.id ℝ E +
        (γ*(p-2)*L^2) • (H x-H y) := by
    rw [hform,hform]
    simp only [smul_sub,sub_smul,mul_sub]
    abel
  rw [he]
  calc
    _ ≤ ‖(γ*(cappedGradientBase ε L x ^ r-cappedGradientBase ε L y ^ r)) • ContinuousLinearMap.id ℝ E‖+
        ‖(γ*(p-2)*L^2) • (H x-H y)‖ := norm_add_le _ _
    _ = |γ| *|cappedGradientBase ε L x ^ r-cappedGradientBase ε L y ^ r| *‖ContinuousLinearMap.id ℝ E‖+
        (|γ| *|p-2| *L^2)*‖H x-H y‖ := by
      simp only [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg L)]
    _ ≤ |γ| *((K0 : ℝ)*‖x-y‖)*1+(|γ| *|p-2| *L^2)*(KH*‖x-y‖) := by
      apply add_le_add
      · exact mul_le_mul (mul_le_mul_of_nonneg_left (h0 x y) (abs_nonneg γ)) hId (norm_nonneg _) (by positivity)
      · exact mul_le_mul_of_nonneg_left (hH x y) (by positivity)
    _ = K*‖x-y‖ := by dsimp only [K]; ring

end WeightedCalderon.CriticalRegularity
