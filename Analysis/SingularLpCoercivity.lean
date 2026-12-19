module

public import RemainderCoercivity
public import WeightedGradientBound

/-!
# Actual singular Lp compactness bounds without a gradient regularity premise

For `1<p<2`, bounded actual second-remainder costs control the actual
Lp gradients when `|t|≤1`. This follows directly by splitting at
`‖b‖=‖a‖` in the proved Bregman lower bound. No uniform bound on the
perturbed PDE gradients, and no PDE regularity theorem, is assumed.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon

open EllipticPdes Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def singularLpConstant (p c : ℝ) : ℝ :=
  (2 * c * lowerBregmanConstant p * (3 : ℝ) ^ (p - 2))⁻¹

theorem singularLpConstant_pos (p c : ℝ) (hp : 1 < p) (hc : 0 < c) :
    0 < singularLpConstant p c := by
  unfold singularLpConstant
  have hcp := lowerBregmanConstant_pos p hp
  have hthree := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) (p - 2)
  exact inv_pos.mpr (mul_pos (mul_pos (mul_pos (by norm_num) hc) hcp) hthree)

theorem norm_rpow_le_secondRemainder_singular (p c γ t : ℝ)
    (hp : 1 < p) (hp2 : p < 2) (hc : 0 < c) (hγ : c ≤ γ) (ht : t ≠ 0) (ht1 : |t| ≤ 1)
    (a b : E) :
    ‖b‖ ^ p ≤ ‖a‖ ^ p + singularLpConstant p c * secondRemainder p γ t a b := by
  have hγpos : 0 < γ := lt_of_lt_of_le hc hγ
  have hcp : 0 < lowerBregmanConstant p := lowerBregmanConstant_pos p hp
  have hF : 0 ≤ secondRemainder p γ t a b := secondRemainder_nonneg p γ t hp hγpos a b
  have hK : 0 < singularLpConstant p c := singularLpConstant_pos p c hp hc
  by_cases hab : ‖b‖ ≤ ‖a‖
  · exact (Real.rpow_le_rpow (norm_nonneg _) hab (by linarith)).trans
      (le_add_of_nonneg_right (mul_nonneg hK.le hF))
  have hb : b ≠ 0 := by intro hb; rw [hb, norm_zero] at hab; exact hab (norm_nonneg _)
  have hsum : 0 < ‖a‖ + ‖a + t • b‖ := by
    by_contra hn
    have ha0 : a = 0 := norm_eq_zero.mp
      (by nlinarith [norm_nonneg a, norm_nonneg (a + t • b)])
    have hat0 : a + t • b = 0 := norm_eq_zero.mp
      (by nlinarith [norm_nonneg a, norm_nonneg (a + t • b)])
    have htb : t • b = 0 := by simpa only [ha0, zero_add] using hat0
    exact hb ((smul_eq_zero.mp htb).resolve_left ht)
  have hsumupper : ‖a‖ + ‖a + t • b‖ ≤ 3 * ‖b‖ := by
    have htri := norm_add_le a (t • b)
    rw [norm_smul, Real.norm_eq_abs] at htri
    have htb := mul_le_mul_of_nonneg_right ht1 (norm_nonneg b)
    linarith [lt_of_not_ge hab]
  have hpow := Real.rpow_le_rpow_of_nonpos hsum hsumupper (sub_neg.mpr hp2).le
  have hcoeff : 2 * c * lowerBregmanConstant p ≤ 2 * γ * lowerBregmanConstant p := by
    nlinarith
  have hscaled : 2 * c * lowerBregmanConstant p * (3 * ‖b‖) ^ (p - 2) * ‖b‖ ^ 2 ≤
      secondRemainder p γ t a b := by
    calc
      _ ≤ 2 * γ * lowerBregmanConstant p * (‖a‖ + ‖a + t • b‖) ^ (p - 2) * ‖b‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul hcoeff hpow
          (Real.rpow_nonneg (by positivity) _) (by positivity)) (sq_nonneg _)
      _ ≤ _ := secondRemainder_lower p γ t hp hγpos.le ht a b
  have hidentity : 2 * c * lowerBregmanConstant p * (3 * ‖b‖) ^ (p - 2) * ‖b‖ ^ 2 =
      (2 * c * lowerBregmanConstant p * (3 : ℝ) ^ (p - 2)) * ‖b‖ ^ p := by
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) (norm_nonneg b)]
    calc
      _ = (2 * c * lowerBregmanConstant p * (3 : ℝ) ^ (p - 2)) *
          (‖b‖ ^ (p - 2) * ‖b‖ ^ 2) := by ring
      _ = _ := by rw [norm_rpow_sub_two_mul_sq p hp b]
  rw [hidentity] at hscaled
  have hden : 0 < 2 * c * lowerBregmanConstant p * (3 : ℝ) ^ (p - 2) := by positivity
  have hdiv : ‖b‖ ^ p ≤ secondRemainder p γ t a b /
      (2 * c * lowerBregmanConstant p * (3 : ℝ) ^ (p - 2)) :=
    (le_div_iff₀ hden).2 (by simpa only [mul_comm] using hscaled)
  have hbound : ‖b‖ ^ p ≤ singularLpConstant p c * secondRemainder p γ t a b := by
    simpa only [singularLpConstant, div_eq_mul_inv, mul_comm] using hdiv
  exact hbound.trans (le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg a) p))

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℝ}

theorem integral_norm_rpow_le_remainder_singular (c t : ℝ)
    (hp : 1 < p) (hp2 : p < 2) (hc : 0 < c) (ht : t ≠ 0) (ht1 : |t| ≤ 1)
    (γ : X → ℝ) (a b : X → E) (hγ : ∀ᵐ x ∂μ, c ≤ γ x)
    (ha : MemLp a (ENNReal.ofReal p) μ) (hb : MemLp b (ENNReal.ofReal p) μ)
    (hFi : Integrable (fun x => secondRemainder p (γ x) t (a x) (b x)) μ) :
    (∫ x, ‖b x‖ ^ p ∂μ) ≤ (∫ x, ‖a x‖ ^ p ∂μ) +
      singularLpConstant p c * (∫ x, secondRemainder p (γ x) t (a x) (b x) ∂μ) := by
  have hp0 : 0 < p := by linarith
  have hpenn : ENNReal.ofReal p ≠ 0 := by positivity
  have hai : Integrable (fun x => ‖a x‖ ^ p) μ := by
    simpa only [ENNReal.toReal_ofReal hp0.le] using ha.integrable_norm_rpow hpenn ENNReal.ofReal_ne_top
  have hbi : Integrable (fun x => ‖b x‖ ^ p) μ := by
    simpa only [ENNReal.toReal_ofReal hp0.le] using hb.integrable_norm_rpow hpenn ENNReal.ofReal_ne_top
  have hpoint : ∀ᵐ x ∂μ, ‖b x‖ ^ p ≤ ‖a x‖ ^ p + singularLpConstant p c *
      secondRemainder p (γ x) t (a x) (b x) := by
    filter_upwards [hγ] with x hx
    exact norm_rpow_le_secondRemainder_singular p c (γ x) t hp hp2 hc hx ht ht1 (a x) (b x)
  have hi := integral_mono_ae hbi (hai.add (hFi.const_mul (singularLpConstant p c))) hpoint
  simp only [Pi.add_apply] at hi
  rw [integral_add hai (hFi.const_mul (singularLpConstant p c)), integral_const_mul] at hi
  exact hi

theorem singular_sequence_Lp_norm_bound [Fact (1 ≤ ENNReal.ofReal p)] (c M : ℝ)
    (hp : 1 < p) (hp2 : p < 2) (hc : 0 < c)
    (γ : X → ℝ) (a : X → E) (hγ : ∀ᵐ x ∂μ, c ≤ γ x)
    (ha : MemLp a (ENNReal.ofReal p) μ)
    (τ : ℕ → ℝ) (hτne : ∀ n, τ n ≠ 0) (hτ1 : ∀ n, |τ n| ≤ 1)
    (b : ℕ → Lp E (ENNReal.ofReal p) μ)
    (hFi : ∀ n, Integrable (fun x => secondRemainder p (γ x) (τ n) (a x) (b n x)) μ)
    (hbound : ∀ n, (∫ x, secondRemainder p (γ x) (τ n) (a x) (b n x) ∂μ) ≤ M) :
    ∀ n, ‖b n‖ ≤ 1 + max 0 ((∫ x, ‖a x‖ ^ p ∂μ) + singularLpConstant p c * M) := by
  intro n
  have hpnorm : ‖b n‖ ^ p = ∫ x, ‖b n x‖ ^ p ∂μ := by
    exact (EllipticPdes.PLap.integral_norm_rpow_eq hp (b n)).symm
  have hraw := integral_norm_rpow_le_remainder_singular c (τ n) hp hp2 hc (hτne n) (hτ1 n)
    γ a (b n) hγ ha (Lp.memLp (b n)) (hFi n)
  have hmoment : ‖b n‖ ^ p ≤ (∫ x, ‖a x‖ ^ p ∂μ) + singularLpConstant p c * M := by
    rw [hpnorm]
    have hscale := mul_le_mul_of_nonneg_left (hbound n) (singularLpConstant_pos p c hp hc).le
    exact hraw.trans (by linarith)
  by_cases hsmall : ‖b n‖ ≤ 1
  · linarith [le_max_left (0 : ℝ) ((∫ x, ‖a x‖ ^ p ∂μ) + singularLpConstant p c * M)]
  · have hself : ‖b n‖ ≤ ‖b n‖ ^ p := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hsmall) hp.le
    linarith [le_max_right (0 : ℝ) ((∫ x, ‖a x‖ ^ p ∂μ) + singularLpConstant p c * M)]

end WeightedCalderon

end
