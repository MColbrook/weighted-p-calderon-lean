module

public import PDE.Elliptic.Regularity.Interior.DeGiorgi.Iteration
public import Mathlib.Tactic

/-!
# Exact dyadic coefficient bound for the actual measure iteration

Both the radius gap and the level gap shrink geometrically. Their true
squared inverse factors, including the additive bounded forcing term,
are bounded by one explicit geometric sequence. The genuine pinned
nonlinear iteration theorem then supplies a positive initial threshold.
Author: Codex AI; reuse the kernel-checked PDEAtlas
DeGiorgi.Iteration sequence theorem (Apache 2.0) and Mathlib real powers.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open Filter
open scoped Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

theorem dyadic_measure_iteration_coefficient_bound {C g d t : ℝ}
    (hC : 0 ≤ C) (hg : 0 < g) (hd : 0 < d) (ht : 0 ≤ t) (j : ℕ) :
    (C*(1+1/(g/(2 : ℝ)^(j+1))^2)/(d/(2 : ℝ)^(j+1))^2)^t ≤
      (C*(1+1/g^2)/d^2)^t*((16 : ℝ)^t)*((16 : ℝ)^t)^j := by
  let a := (2 : ℝ)^(j+1)
  have ha : 0 < a := by dsimp only [a]; positivity
  have ha1 : 1 ≤ a := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have ha2 : 1 ≤ a^2 := by nlinarith only [ha1]
  have hi : 0 ≤ 1/g^2 := div_nonneg zero_le_one (sq_nonneg _)
  have hinner : 1+a^2*(1/g^2) ≤ a^2*(1+1/g^2) := by nlinarith only [ha2]
  have hraw : C*(1+1/(g/a)^2)/(d/a)^2 ≤ (C*(1+1/g^2)/d^2)*a^4 := by
    have hmul := mul_le_mul_of_nonneg_left hinner (mul_nonneg hC (sq_nonneg a))
    have hdiv := div_le_div_of_nonneg_right hmul (sq_nonneg d)
    calc
      _ = C*a^2*(1+a^2*(1/g^2))/d^2 := by field_simp [ha.ne',hg.ne',hd.ne']
      _ ≤ C*a^2*(a^2*(1+1/g^2))/d^2 := hdiv
      _ = _ := by ring
  have ha4 : a^4 = (16 : ℝ)^(j+1) := by
    dsimp only [a]
    rw [← pow_mul,Nat.mul_comm,pow_mul]
    norm_num
  have hp := Real.rpow_le_rpow (by positivity) hraw ht
  rw [ha4,Real.mul_rpow (by positivity) (by positivity),← Real.rpow_pow_comm (by norm_num),pow_succ] at hp
  exact hp.trans_eq (by ring)

theorem exists_small_measure_iteration_threshold {C g d t : ℝ}
    (hC : 0 < C) (hg : 0 < g) (hd : 0 < d) (ht : 1 < t) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ Y : ℕ → ℝ,
      (∀ j, 0 ≤ Y j) → Y 0 ≤ ε →
      (∀ j, Y (j+1) ≤ (C*(1+1/(g/(2 : ℝ)^(j+1))^2)/(d/(2 : ℝ)^(j+1))^2)^t*(Y j)^t) →
      Tendsto Y atTop (𝓝 0) := by
  have hA : 0 < C*(1+1/g^2)/d^2 := by positivity
  have hB : 0 < (16 : ℝ)^t := by positivity
  obtain ⟨ε,hε,hIteration⟩ := PDE.Elliptic.Regularity.DeGiorgi.exists_small_energy_threshold
    (mul_pos (Real.rpow_pos_of_pos hA _) hB) hB (sub_pos.mpr ht)
  refine ⟨ε,hε,?_⟩
  intro Y hY hY0 hstep
  apply hIteration Y hY hY0
  intro j
  have hfactor := dyadic_measure_iteration_coefficient_bound hC.le hg hd (by linarith : 0 ≤ t) j
  have hs := (hstep j).trans (mul_le_mul_of_nonneg_right hfactor (Real.rpow_nonneg (hY j) _))
  simpa only [show 1+(t-1)=t by ring] using hs


end WeightedCalderon.CriticalRegularity
