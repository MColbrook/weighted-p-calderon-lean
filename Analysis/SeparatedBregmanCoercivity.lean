module

public import QuantitativeBregman
import Mathlib.Tactic

/-! A true positive Bregman gap for separated gradients with a bounded reference.
All real p>1 are retained, including the singular range and critical reference.
The other vector is UNBOUNDED. The explicit constant is derived from the
already checked dimension-independent Bregman lower bound; no compactness,
gradient bound on the perturbed solution, or stability conclusion is assumed.
Author: Codex AI. Mathlib real-power/order proofs reused. -/

@[expose] public section
noncomputable section
namespace WeightedCalderon

open scoped InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def separatedBregmanConstant (p ε N : ℝ) : ℝ :=
  lowerBregmanConstant p *
    (if p ≤ 2 then (1+2*N/ε)^(p-2) else 1) * ε^p

theorem separatedBregmanConstant_pos (p ε N : ℝ)
    (hp : 1 < p) (hε : 0 < ε) (hN : 0 ≤ N) :
    0 < separatedBregmanConstant p ε N := by
  have hc := lowerBregmanConstant_pos p hp
  have hbase : 0 < 1+2*N/ε := by positivity
  unfold separatedBregmanConstant
  split_ifs <;> positivity

theorem bregman_lower_of_separated_bounded_reference
    (p ε N : ℝ) (hp : 1 < p) (hε : 0 < ε) (hN : 0 ≤ N)
    (b a : E) (ha : ‖a‖ ≤ N) (hsep : ε ≤ ‖b-a‖) :
    separatedBregmanConstant p ε N ≤ bregman p b a := by
  let d : ℝ := ‖b-a‖
  let S : ℝ := ‖a‖+‖b‖
  let α : ℝ := 1+2*N/ε
  have hd : 0 < d := lt_of_lt_of_le hε hsep
  have hdS : d ≤ S := by
    simpa only [d,S,add_comm] using norm_sub_le b a
  have hS : 0 < S := hd.trans_le hdS
  have hα : 0 < α := by dsimp only [α];positivity
  have hdpow : d^(p-2)*d^2=d^p := by
    calc
      _ = d^(p-2)*d^(2 : ℝ) := by rw [Real.rpow_two]
      _ = d^((p-2)+2) := (Real.rpow_add hd _ _).symm
      _ = _ := by congr 1;ring
  have hεpow : ε^p ≤ d^p :=
    Real.rpow_le_rpow hε.le hsep (by linarith : 0 ≤ p)
  have hc := (lowerBregmanConstant_pos p hp).le
  have hMain := bregman_lower p hp b a
  by_cases hp2 : p ≤ 2
  · have hb : ‖b‖ ≤ d+‖a‖ := by
      calc
        ‖b‖ = ‖(b-a)+a‖ := by congr 1;abel
        _ ≤ _ := norm_add_le _ _
    have hscale : 2*N ≤ (2*N/ε)*d := by
      have hh := mul_le_mul_of_nonneg_left hsep
        (div_nonneg (by positivity : 0 ≤ 2*N) hε.le)
      simpa only [div_mul_cancel₀ _ hε.ne'] using hh
    have hSα : S ≤ α*d := by
      dsimp only [S,α]
      nlinarith only [hb,ha,hscale]
    have hpow : (α*d)^(p-2) ≤ S^(p-2) :=
      Real.rpow_le_rpow_of_nonpos hS hSα (by linarith)
    have hproduct : α^(p-2)*ε^p ≤ S^(p-2)*d^2 := by
      calc
        _ ≤ α^(p-2)*d^p :=
          mul_le_mul_of_nonneg_left hεpow (Real.rpow_nonneg hα.le _)
        _ = (α*d)^(p-2)*d^2 := by
          rw [Real.mul_rpow hα.le hd.le]
          rw [mul_assoc,hdpow]
        _ ≤ _ := mul_le_mul_of_nonneg_right hpow (sq_nonneg d)
    calc
      _ = lowerBregmanConstant p*(α^(p-2)*ε^p) := by
        simp only [separatedBregmanConstant,if_pos hp2,α]
        ring
      _ ≤ lowerBregmanConstant p*(S^(p-2)*d^2) :=
        mul_le_mul_of_nonneg_left hproduct hc
      _ = lowerBregmanConstant p*(‖a‖+‖b‖)^(p-2)*‖b-a‖^2 := by
        dsimp only [S,d]
        ring
      _ ≤ _ := hMain
  · have hq : 0 ≤ p-2 := by linarith
    have hpow : d^(p-2) ≤ S^(p-2) :=
      Real.rpow_le_rpow hd.le hdS hq
    have hproduct : ε^p ≤ S^(p-2)*d^2 := by
      calc
        _ ≤ d^p := hεpow
        _ = d^(p-2)*d^2 := hdpow.symm
        _ ≤ _ := mul_le_mul_of_nonneg_right hpow (sq_nonneg d)
    calc
      _ = lowerBregmanConstant p*ε^p := by
        simp only [separatedBregmanConstant,if_neg hp2,mul_one]
      _ ≤ lowerBregmanConstant p*(S^(p-2)*d^2) :=
        mul_le_mul_of_nonneg_left hproduct hc
      _ = lowerBregmanConstant p*(‖a‖+‖b‖)^(p-2)*‖b-a‖^2 := by
        dsimp only [S,d]
        ring
      _ ≤ _ := hMain

end WeightedCalderon
end
