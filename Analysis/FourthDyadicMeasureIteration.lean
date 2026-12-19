module

public import DyadicMeasureIteration

/-!
# Actual dyadic iteration with an inverse fourth-power radius gap

The singular flux-primitive estimate has a genuine second-cutoff term.
Its inverse fourth-power gap and the squared level gap yield the exact
64^j geometric factor. The existing kernel-checked nonlinear sequence
iteration then constructs a strictly positive initial threshold.
Reuse: preceding squared-gap proof and pinned PDEAtlas actual iteration.
New fourth-gap proof: Codex AI.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open Filter
open scoped Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

theorem fourth_dyadic_measure_iteration_coefficient_bound {C g d t : ℝ}
    (hC : 0 ≤ C) (hg : 0 < g) (hd : 0 < d) (ht : 0 ≤ t) (j : ℕ) :
    (C*(1+1/(g/(2 : ℝ)^(j+1))^4)/(d/(2 : ℝ)^(j+1))^2)^t ≤
      (C*(1+1/g^4)/d^2)^t*((64 : ℝ)^t)*((64 : ℝ)^t)^j := by
  let a := (2 : ℝ)^(j+1)
  have ha : 0 < a := by dsimp only [a]; positivity
  have ha1 : 1 ≤ a := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have ha4 : 1 ≤ a^4 := one_le_pow₀ ha1
  have hi : 0 ≤ 1/g^4 := by positivity
  have hinner : 1+a^4*(1/g^4) ≤ a^4*(1+1/g^4) := by nlinarith only [ha4]
  have hraw : C*(1+1/(g/a)^4)/(d/a)^2 ≤ (C*(1+1/g^4)/d^2)*a^6 := by
    have hmul := mul_le_mul_of_nonneg_left hinner (mul_nonneg hC (sq_nonneg a))
    have hdiv := div_le_div_of_nonneg_right hmul (sq_nonneg d)
    calc
      _ = C*a^2*(1+a^4*(1/g^4))/d^2 := by field_simp [ha.ne',hg.ne',hd.ne']
      _ ≤ C*a^2*(a^4*(1+1/g^4))/d^2 := hdiv
      _ = _ := by ring
  have ha6 : a^6=(64 : ℝ)^(j+1) := by
    dsimp only [a]
    rw [← pow_mul,Nat.mul_comm,pow_mul]
    norm_num
  have hp := Real.rpow_le_rpow (by positivity) hraw ht
  rw [ha6,Real.mul_rpow (by positivity) (by positivity),← Real.rpow_pow_comm (by norm_num),pow_succ] at hp
  exact hp.trans_eq (by ring)

theorem exists_small_measure_fourth_gap_iteration_threshold {C g d t : ℝ}
    (hC : 0 < C) (hg : 0 < g) (hd : 0 < d) (ht : 1 < t) :
    ∃ ε : ℝ,0 < ε ∧ ∀ Y : ℕ → ℝ,
      (∀ j,0 ≤ Y j) → Y 0 ≤ ε →
      (∀ j,Y (j+1) ≤ (C*(1+1/(g/(2 : ℝ)^(j+1))^4)/(d/(2 : ℝ)^(j+1))^2)^t*(Y j)^t) →
      Tendsto Y atTop (𝓝 0) := by
  have hA : 0 < C*(1+1/g^4)/d^2 := by positivity
  have hB : 0 < (64 : ℝ)^t := by positivity
  obtain ⟨ε,hε,hIteration⟩ := PDE.Elliptic.Regularity.DeGiorgi.exists_small_energy_threshold
    (mul_pos (Real.rpow_pos_of_pos hA _) hB) hB (sub_pos.mpr ht)
  refine ⟨ε,hε,?_⟩
  intro Y hY hY0 hstep
  apply hIteration Y hY hY0
  intro j
  have hfactor := fourth_dyadic_measure_iteration_coefficient_bound hC.le hg hd (by linarith : 0 ≤ t) j
  have hs := (hstep j).trans (mul_le_mul_of_nonneg_right hfactor (Real.rpow_nonneg (hY j) _))
  simpa only [show 1+(t-1)=t by ring] using hs


end WeightedCalderon.CriticalRegularity
