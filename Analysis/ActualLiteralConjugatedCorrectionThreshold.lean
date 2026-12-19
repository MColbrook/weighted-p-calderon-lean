module
public import ActualLiteralConjugatedQuadraticCorrection
/-! Literal radius and scalar smallness for EVERY real M>1+d.
The constants and threshold are chosen before h and before any
h-dependent Banach carrier or operators. This is used with the exact
local Hh spaces and the literal E/eta/exponential correction map.
Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.Nonlinear
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem exists_actual_literal_conjugated_all_real_order_threshold
    (d M Cr Cs K L D delta : ℝ) (hM : 1+d<M)
    (hCr : 0 ≤ Cr) (hCs : 0 ≤ Cs) (hK : 0 ≤ K)
    (hL : 0 ≤ L) (hD : 0 ≤ D) (hDelta : 0<delta) :
    ∃ C2 epsilon : ℝ,0<C2 ∧ 0<epsilon ∧ epsilon ≤ 1 ∧
      ∀ h : ℝ,0<h → h ≤ epsilon →
      h^(-d)*(K*(2*C2*h^M)) ≤ delta ∧
      ((Cr/h)*Cs)*(L*K^2*h^(-d))*(2*C2*h^M) ≤ 1/2 ∧
      ((Cr/h)*Cs)*(D*h^(M+1)) ≤ (2*C2*h^M)/2 := by
  let C2 := Cr*Cs*D+1
  have hC2 : 0<C2 := by dsimp [C2]; positivity
  obtain ⟨e0,he0,he01,hS0⟩ :=
    exists_actual_positive_rpow_threshold (2*K*C2) (M-d) delta
      (by linarith) hDelta
  obtain ⟨e1,he1,he11,hS1⟩ :=
    exists_actual_positive_rpow_threshold (2*Cr*Cs*L*K^2*C2) (M-1-d) (1/2)
      (by linarith) (by norm_num)
  refine ⟨C2,min e0 e1,hC2,lt_min he0 he1,
    (min_le_left _ _).trans he01,?_⟩
  intro h hh hhe
  have hZero := hS0 h hh (hhe.trans (min_le_left _ _))
  have hOne := hS1 h hh (hhe.trans (min_le_right _ _))
  refine ⟨?_,?_,?_⟩
  · calc
      _ = (2*K*C2)*h^(M-d) := by
        rw [show M-d=M+(-d) by ring,Real.rpow_add hh]
        ring
      _ ≤ delta := hZero
  · calc
      _ = (2*Cr*Cs*L*K^2*C2)*h^(M-1-d) := by
        rw [show M-1-d=(M+(-d))-1 by ring,Real.rpow_sub_one hh.ne',
          Real.rpow_add hh]
        ring
      _ ≤ 1/2 := hOne
  · have hPower : 0 ≤ h^M := Real.rpow_nonneg hh.le _
    calc
      _ = (Cr*Cs*D)*h^M := by
        rw [Real.rpow_add hh,Real.rpow_one]
        field_simp
      _ ≤ C2*h^M := mul_le_mul_of_nonneg_right (by dsimp [C2]; linarith) hPower
      _ = _ := by ring

end WeightedCalderon.Nonlinear
end
