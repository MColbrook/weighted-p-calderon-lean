module
public import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Tactic
/-! A common noncritical radius before every bounded linear map and reference.
The entire closed perturbation segment stays a fixed distance from zero.
Used for the literal transformed-flux Taylor coefficients. Codex AI;
Mathlib operator norms and the triangle inequality supply the proof. -/
@[expose] public noncomputable section
namespace WeightedCalderon
open Set
set_option autoImplicit false
set_option maxHeartbeats 650000

theorem exists_actual_uniform_noncritical_linear_segment_radius
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (c K : ℝ) (hc : 0<c) (hK : 0≤K) :
    ∃ δ : ℝ,0<δ ∧ δ≤1 ∧
      ∀ L : E→L[ℝ]F,‖L‖≤K → ∀ a : E,c≤‖L a‖ →
        ∀ z : E,‖z‖≤2*δ → ∀ t∈Icc (0:ℝ) 1,
          c/2≤‖L (a+t • z)‖ := by
  let δ := min 1 (c/(4*(K+1)))
  have hδ : 0<δ := lt_min (by norm_num) (div_pos hc (by positivity))
  have hδBound : 4*(K+1)*δ≤c := by
    have h := (le_div_iff₀ (by positivity : 0<4*(K+1))).mp (min_le_right (1:ℝ) (c/(4*(K+1))))
    nlinarith only [h]
  refine ⟨δ,hδ,min_le_left _ _,?_⟩
  intro L hL a ha z hz t ht
  have htAbs : |t|≤1 := abs_le.mpr ⟨by linarith [ht.1],ht.2⟩
  have htz : ‖t • z‖≤‖z‖ := by
    rw [norm_smul,Real.norm_eq_abs]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right htAbs (norm_nonneg z)
  have hPert : ‖L (t • z)‖≤c/2 := by
    calc
      _≤‖L‖*‖t • z‖ := L.le_opNorm _
      _≤K*‖z‖ := mul_le_mul hL htz (norm_nonneg _) hK
      _≤K*(2*δ) := mul_le_mul_of_nonneg_left hz hK
      _≤(K+1)*(2*δ) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _≤c/2 := by nlinarith only [hδBound]
  have hTriangle := norm_sub_le (L (a+t • z)) (L (t • z))
  have hEq : L (a+t • z)-L (t • z)=L a := by rw [map_add];abel
  rw [hEq] at hTriangle
  linarith

end WeightedCalderon
end
