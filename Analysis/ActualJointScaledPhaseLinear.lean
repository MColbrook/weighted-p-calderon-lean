module
public import ActualPeriodicCompactParameterBounds
public import Mathlib.Analysis.InnerProductSpace.PiL2
/-! The actual joint map (Y,z) to ((hY,Y_b,h),z). Its linear part
has norm at most one for |h|<=1 in the product norm. Crucially z is
unscaled. Codex AI; actual Mathlib product and Euclidean norms. -/
@[expose] public noncomputable section
namespace WeightedCalderon.Profile
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

def actualJointScaledPhaseLinear (b : Fin n) (h : ℝ) :
    (E×E)→L[ℝ](((E×ℝ)×ℝ)×E) :=
  ((((h • ContinuousLinearMap.fst ℝ E E).prod
    ((EuclideanSpace.proj b).comp (ContinuousLinearMap.fst ℝ E E))).prod
      (0 : (E×E)→L[ℝ]ℝ)).prod (ContinuousLinearMap.snd ℝ E E))

theorem actualJointScaledPhaseLinear_apply (b : Fin n) (h : ℝ) (x : E×E) :
    actualJointScaledPhaseLinear b h x=(((h • x.1,x.1 b),0),x.2) := rfl

theorem actualJointScaledPhaseLinear_norm_le_one
    (b : Fin n) (h : ℝ) (hh : |h|≤1) :
    ‖actualJointScaledPhaseLinear b h‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [actualJointScaledPhaseLinear_apply]
  have hY : ‖x.1‖≤‖x‖ := norm_fst_le x
  have hZ : ‖x.2‖≤‖x‖ := norm_snd_le x
  have hSlow : ‖h • x.1‖≤‖x‖ := by
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right hh (norm_nonneg x.1)).trans
      (by simpa only [one_mul] using hY)
  have hFast : ‖x.1 b‖≤‖x‖ := (PiLp.norm_apply_le x.1 b).trans hY
  change max (max (max ‖h • x.1‖ ‖x.1 b‖) ‖(0:ℝ)‖) ‖x.2‖≤1*‖x‖
  simp only [norm_zero,one_mul]
  exact max_le (max_le (max_le hSlow hFast) (norm_nonneg x)) hZ

end WeightedCalderon.Profile
end
