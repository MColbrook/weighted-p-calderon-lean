module

public import IntegralSecondVariation

/-!
# Actual integrability of superquadratic remainders for every parameter

The exact nonlinear density is nonnegative and integrable for every
nonzero real parameter, from actual Lp gradients and a bounded measurable
nonnegative coefficient. No totalised-integral shortcut is used when
defining the subsequent actual infimum over Sobolev competitors.
-/

@[expose] public section

namespace WeightedCalderon

open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal

variable {X E : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem secondRemainder_nonneg_of_nonneg (p γ t : ℝ) (hp : 1 < p) (hγ : 0 ≤ γ) (a b : E) :
    0 ≤ secondRemainder p γ t a b := by
  rw [secondRemainder_eq_bregmanGap, bregmanGap_eq_mul_bregman]
  exact mul_nonneg (div_nonneg (by norm_num) (sq_nonneg t))
    (mul_nonneg hγ (bregman_nonneg p hp _ _))

theorem secondRemainder_integrable_superquadratic (p C t : ℝ) (hp : 2 < p) (hC : 0 ≤ C)
    (ht : t ≠ 0) (γ : X → ℝ) (a b : X → E)
    (hγm : AEStronglyMeasurable γ μ) (hγnonneg : ∀ᵐ x ∂μ, 0 ≤ γ x)
    (hγC : ∀ᵐ x ∂μ, γ x ≤ C)
    (ha : MemLp a (ENNReal.ofReal p) μ) (hb : MemLp b (ENNReal.ofReal p) μ) :
    Integrable (fun x => secondRemainder p (γ x) t (a x) (b x)) μ := by
  have hp0 : 0 < p := by linarith
  have hpenn : ENNReal.ofReal p ≠ 0 := by positivity
  have hai : Integrable (fun x => ‖a x‖ ^ p) μ := by
    simpa only [ENNReal.toReal_ofReal hp0.le] using
      ha.integrable_norm_rpow hpenn ENNReal.ofReal_ne_top
  have hbi : Integrable (fun x => ‖b x‖ ^ p) μ := by
    simpa only [ENNReal.toReal_ofReal hp0.le] using
      hb.integrable_norm_rpow hpenn ENNReal.ofReal_ne_top
  have hmeas := secondRemainder_aestronglyMeasurable p t γ a b hγm ha.aestronglyMeasurable hb.aestronglyMeasurable
  apply ((hai.add (hbi.const_mul (1 + |t| ^ (p - 2)))).const_mul
    (2 * C * upperBregmanConstant p)).mono' hmeas
  filter_upwards [hγnonneg, hγC] with x hγx hγCx
  rw [Real.norm_eq_abs, abs_of_nonneg (secondRemainder_nonneg_of_nonneg p (γ x) t (by linarith) hγx _ _)]
  simp only [Pi.add_apply]
  have hu := secondRemainder_upper_superquadratic_exact p (γ x) t hp hγx ht (a x) (b x)
  have hCp : 0 ≤ upperBregmanConstant p := (upperBregmanConstant_pos p (by linarith)).le
  have hcoef : 2 * γ x * upperBregmanConstant p ≤ 2 * C * upperBregmanConstant p :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hγCx (by norm_num)) hCp
  have hmixed := mixed_power_le_sum p hp.le (a x) (b x)
  have hsum : ‖a x‖ ^ (p - 2) * ‖b x‖ ^ 2 + |t| ^ (p - 2) * ‖b x‖ ^ p ≤
      ‖a x‖ ^ p + (1 + |t| ^ (p - 2)) * ‖b x‖ ^ p := by nlinarith [hmixed]
  have hleft : 0 ≤ ‖a x‖ ^ (p - 2) * ‖b x‖ ^ 2 + |t| ^ (p - 2) * ‖b x‖ ^ p := by positivity
  have hright : 0 ≤ 2 * C * upperBregmanConstant p :=
    mul_nonneg (mul_nonneg (by norm_num) hC) hCp
  exact hu.trans (mul_le_mul hcoef hsum hleft hright)

end WeightedCalderon
