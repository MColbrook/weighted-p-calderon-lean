module
public import ActualUniformFluxQuadraticRemainder
/-! Actual uniform remainder and competitor-gradient estimates, including
both signs of t. The noncritical radius and constants are constructed from
true finite bounds, before all reference vectors and competitors. AI author:
Codex AI; accepted flux and Taylor parents reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon
open Set Metric Filter
open scoped Topology InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

private theorem actual_flux_weight (p γ : ℝ) (x : E) :
    flux p γ x = γ • flux p 1 x := by
  simp only [flux,one_mul,smul_smul]

private theorem actual_fluxDerivative_weight (p γ : ℝ) (a b : E) :
    fluxDerivative p γ a b = γ • fluxDerivative p 1 a b := by
  simp only [fluxDerivative_apply,linearizedAction]
  simp only [one_mul,smul_add,smul_smul]
  module

private theorem actual_quadratic_flux_hasFDerivAt (p γ : ℝ) (a b : E) :
    HasFDerivAt (fun z : E => ⟪z,fluxDerivative p γ a z⟫_ℝ)
      (innerSL ℝ ((2 : ℝ) • fluxDerivative p γ a b)) b := by
  have h := (hasFDerivAt_id b).inner ℝ ((fluxDerivative p γ a).hasFDerivAt (x := b))
  have he : (fderivInnerCLM ℝ (b,fluxDerivative p γ a b)).comp
      ((ContinuousLinearMap.id ℝ E).prod (fluxDerivative p γ a)) =
        innerSL ℝ ((2:ℝ)•fluxDerivative p γ a b) := by
    ext v
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply,fderivInnerCLM_apply,innerSL_apply_apply,real_inner_smul_left]
    rw [real_inner_comm (fluxDerivative p γ a b) v,fluxDerivative_symmetric p γ a b v]
    rw [real_inner_comm v (fluxDerivative p γ a b)]
    ring
  simpa only [id_eq,he] using h

theorem exists_actual_uniform_second_remainder_estimate
    (p d M Γ : ℝ) (hp : 1 < p) (hd : 0 < d) (hM : 0 < M) (hΓ : 0 < Γ) :
    ∃ r > 0, ∃ C > 0, ∀ (γ : ℝ) (a b : E), |γ| ≤ Γ →
      d ≤ ‖a‖ → ‖a‖ ≤ M → ‖b‖ ≤ M → ∀ t : ℝ, t ≠ 0 → |t| ≤ r →
      ‖secondRemainderGradient p γ t a b - (2 : ℝ) • fluxDerivative p γ a b‖ ≤ C*|t| ∧
      |secondRemainder p γ t a b - ⟪b,fluxDerivative p γ a b⟫_ℝ| ≤ C*|t| := by
  obtain ⟨r,hr,A,hA,hTaylor⟩ :=
    exists_actual_uniform_flux_quadratic_remainder_off_zero (n := n) p d M hd hM
  have hGrad (γ : ℝ) (a b : E) (hγ : |γ| ≤ Γ) (ha : d ≤ ‖a‖)
      (haM : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M) (t : ℝ) (ht : t ≠ 0) (htr : |t| ≤ r) :
      ‖secondRemainderGradient p γ t a b - (2 : ℝ) • fluxDerivative p γ a b‖
        ≤ (2*Γ*A)*|t| := by
    have htabs : |t| ≠ 0 := abs_ne_zero.mpr ht
    have hlin : (2/t)*t = (2 : ℝ) := div_mul_cancel₀ _ ht
    have he : secondRemainderGradient p γ t a b - (2 : ℝ) • fluxDerivative p γ a b =
        (2/t) • (γ • (flux p 1 (a+t•b)-flux p 1 a-t•fluxDerivative p 1 a b)) := by
      rw [secondRemainderGradient,actual_flux_weight p γ (a+t•b),actual_flux_weight p γ a,
        actual_fluxDerivative_weight p γ a b]
      have hcoef : (2/t)*(γ*t) = 2*γ := by field_simp
      simp only [smul_sub,smul_smul,hcoef]
    rw [he,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    calc (2/|t|)*(|γ| *‖flux p 1 (a+t•b)-flux p 1 a-t•fluxDerivative p 1 a b‖)
          ≤ (2/|t|)*(Γ*(A*t^2)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact mul_le_mul hγ (hTaylor a b ha haM hb t htr) (norm_nonneg _) hΓ.le
         _ = (2*Γ*A)*|t| := by rw [← sq_abs t]; field_simp [htabs] <;> ring
  refine ⟨r,hr,(2*Γ*A)*(M+1),by positivity,?_⟩
  intro γ a b hγ ha haM hb t ht htr
  have hB : 0 ≤ (2*Γ*A)*|t| := by positivity
  have hgb := hGrad γ a b hγ ha haM hb t ht htr
  refine ⟨hgb.trans (by nlinarith),?_⟩
  let H : E → ℝ := fun z => secondRemainder p γ t a z - ⟪z,fluxDerivative p γ a z⟫_ℝ
  have hD (z : E) : HasFDerivAt H
      (innerSL ℝ (secondRemainderGradient p γ t a z - (2:ℝ)•fluxDerivative p γ a z)) z := by
    convert (hasFDerivAt_secondRemainder p γ t hp ht a z).sub
      (actual_quadratic_flux_hasFDerivAt p γ a z) using 1
    simp only [map_sub]
  have hBound (z : E) (hz : z ∈ closedBall (0:E) M) : ‖fderiv ℝ H z‖ ≤ (2*Γ*A)*|t| := by
    rw [(hD z).fderiv,innerSL_apply_norm]
    exact hGrad γ a z hγ ha haM (by simpa only [mem_closedBall,dist_zero_right] using hz) t ht htr
  have hb0 : b ∈ closedBall (0:E) M := by simpa only [mem_closedBall,dist_zero_right] using hb
  have hmvt := (convex_closedBall (0:E) M).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => (hD z).differentiableAt) hBound (mem_closedBall_self hM.le) hb0
  have hZero : H 0 = 0 := by simp only [H,secondRemainder_zero,inner_zero_left,sub_zero]
  rw [hZero,sub_zero,sub_zero,Real.norm_eq_abs] at hmvt
  exact hmvt.trans (by nlinarith [norm_nonneg b])

end WeightedCalderon
end
