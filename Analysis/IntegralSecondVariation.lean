module

public import SecondVariation
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Actual integral second variations for fixed competitors

Source: `weighted_p_calderon.tex`, the fixed-competitor limits following
`eq:convexity-upper-degenerate` and `eq:convexity-upper-singular`.
All integrands are actual power-energy remainders. Measurability and
integrable dominating functions are proved explicitly. Mathlib's
kernel-checked dominated convergence theorem is reused.

In the singular range the weighted energy is required to be `Integrable`;
no assertion about a totalised real integral is substituted for finiteness.
These are fixed-competitor limits, not yet convergence of PDE minimisers.
-/

@[expose] public section

namespace WeightedCalderon

open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal

variable {X E : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
theorem energyDensity_aestronglyMeasurable (p : ℝ) (γ : X → ℝ) (a : X → E)
    (hγ : AEStronglyMeasurable γ μ) (ha : AEStronglyMeasurable a μ) :
    AEStronglyMeasurable (fun x => energyDensity p (γ x) (a x)) μ := by
  have hpow : AEStronglyMeasurable (fun x => ‖a x‖ ^ p) μ :=
    (ha.norm.aemeasurable.pow_const p).aestronglyMeasurable
  apply ((hγ.mul_const p⁻¹).mul hpow).congr
  exact Filter.Eventually.of_forall fun x => by
    simp only [energyDensity, div_eq_mul_inv, Pi.mul_apply]

theorem flux_aestronglyMeasurable (p : ℝ) (γ : X → ℝ) (a : X → E)
    (hγ : AEStronglyMeasurable γ μ) (ha : AEStronglyMeasurable a μ) :
    AEStronglyMeasurable (fun x => flux p (γ x) (a x)) μ := by
  have hpow : AEStronglyMeasurable (fun x => ‖a x‖ ^ (p - 2)) μ :=
    (ha.norm.aemeasurable.pow_const (p - 2)).aestronglyMeasurable
  apply ((hγ.mul hpow).smul ha).congr
  exact Filter.Eventually.of_forall fun x => by
    simp only [flux, Pi.smul_apply', Pi.mul_apply]

theorem secondRemainder_aestronglyMeasurable (p t : ℝ) (γ : X → ℝ) (a b : X → E)
    (hγ : AEStronglyMeasurable γ μ) (ha : AEStronglyMeasurable a μ)
    (hb : AEStronglyMeasurable b μ) :
    AEStronglyMeasurable (fun x => secondRemainder p (γ x) t (a x) (b x)) μ := by
  have henergy := energyDensity_aestronglyMeasurable p γ (fun x => a x + t • b x)
    hγ (ha.add (hb.const_smul t))
  have hbase := energyDensity_aestronglyMeasurable p γ a hγ ha
  have hflux := flux_aestronglyMeasurable p γ a hγ ha
  simpa only [secondRemainder, Pi.sub_apply] using
    ((henergy.sub hbase).sub ((hb.inner hflux).const_mul t)).const_mul (2 / t ^ 2)

omit [InnerProductSpace ℝ E] in
/-- A dimension-independent Young-type domination sufficient for the actual
superquadratic mixed density. Its proof includes every zero-vector case. -/
theorem mixed_power_le_sum (p : ℝ) (hp : 2 ≤ p) (a b : E) :
    ‖a‖ ^ (p - 2) * ‖b‖ ^ 2 ≤ ‖a‖ ^ p + ‖b‖ ^ p := by
  have hp1 : 1 < p := by linarith
  by_cases hab : ‖a‖ ≤ ‖b‖
  · calc
      _ ≤ ‖b‖ ^ (p - 2) * ‖b‖ ^ 2 := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (norm_nonneg a) hab (sub_nonneg.mpr hp)) (sq_nonneg _)
      _ = ‖b‖ ^ p := norm_rpow_sub_two_mul_sq p hp1 b
      _ ≤ _ := le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg a) p)
  · have hs : ‖b‖ ^ 2 ≤ ‖a‖ ^ 2 := by nlinarith [norm_nonneg a, norm_nonneg b]
    calc
      _ ≤ ‖a‖ ^ (p - 2) * ‖a‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hs (Real.rpow_nonneg (norm_nonneg a) _)
      _ = ‖a‖ ^ p := norm_rpow_sub_two_mul_sq p hp1 a
      _ ≤ _ := le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg b) p)

/-- Actual fixed-competitor dominated convergence for `1<p<2`. The
competitor has zero gradient on the critical set, and its weighted density
is genuinely integrable. No regular-reference hypothesis is omitted. -/
theorem tendsto_integral_secondRemainder_singular (p : ℝ) (hp : 1 < p) (hp2 : p < 2)
    (γ : X → ℝ) (a b : X → E)
    (hγm : AEStronglyMeasurable γ μ) (ham : AEStronglyMeasurable a μ)
    (hbm : AEStronglyMeasurable b μ) (hγpos : ∀ᵐ x ∂μ, 0 < γ x)
    (hcritical : ∀ᵐ x ∂μ, a x = 0 → b x = 0)
    (hweighted : Integrable (fun x => γ x * ‖a x‖ ^ (p - 2) * ‖b x‖ ^ 2) μ) :
    Tendsto (fun t : ℝ => ∫ x, secondRemainder p (γ x) t (a x) (b x) ∂μ)
      (𝓝[≠] 0) (𝓝 (∫ x, ⟪b x, fluxDerivative p (γ x) (a x) (b x)⟫_ℝ ∂μ)) := by
  apply tendsto_integral_filter_of_dominated_convergence
    (fun x => γ x * ‖a x‖ ^ (p - 2) * ‖b x‖ ^ 2)
  · exact Filter.Eventually.of_forall fun t =>
      secondRemainder_aestronglyMeasurable p t γ a b hγm ham hbm
  · filter_upwards [self_mem_nhdsWithin] with t ht
    filter_upwards [hγpos, hcritical] with x hγx hcx
    rw [Real.norm_eq_abs, abs_of_nonneg (secondRemainder_nonneg p (γ x) t hp hγx _ _)]
    by_cases hax : a x = 0
    · have hbx := hcx hax
      simp only [hbx, secondRemainder_zero, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero, le_refl]
    · exact secondRemainder_upper_singular p (γ x) t hp hp2 hγx.le ht (a x) (b x) hax
  · exact hweighted
  · filter_upwards [hcritical] with x hcx
    by_cases hax : a x = 0
    · have hbx := hcx hax
      simp only [hbx, secondRemainder_zero, map_zero, inner_zero_left]
      exact tendsto_const_nhds
    · exact tendsto_secondRemainder p (γ x) hp (a x) (b x) hax

/-- Actual fixed-competitor dominated convergence for every `p>2`.
The integrable majorant follows from the actual `L^p` assumptions and the
bounded measurable weight; no integrability or Taylor bridge is assumed. -/
theorem tendsto_integral_secondRemainder_superquadratic (p C : ℝ) (hp : 2 < p)
    (hC : 0 ≤ C) (γ : X → ℝ) (a b : X → E)
    (hγm : AEStronglyMeasurable γ μ) (hγpos : ∀ᵐ x ∂μ, 0 < γ x)
    (hγb : ∀ᵐ x ∂μ, |γ x| ≤ C)
    (ha : MemLp a (ENNReal.ofReal p) μ) (hb : MemLp b (ENNReal.ofReal p) μ) :
    Tendsto (fun t : ℝ => ∫ x, secondRemainder p (γ x) t (a x) (b x) ∂μ)
      (𝓝[≠] 0) (𝓝 (∫ x, ⟪b x, fluxDerivative p (γ x) (a x) (b x)⟫_ℝ ∂μ)) := by
  have hp0 : 0 < p := by linarith
  have hpenn : ENNReal.ofReal p ≠ 0 := by positivity
  have hai : Integrable (fun x => ‖a x‖ ^ p) μ := by
    simpa only [ENNReal.toReal_ofReal hp0.le] using
      ha.integrable_norm_rpow hpenn ENNReal.ofReal_ne_top
  have hbi : Integrable (fun x => ‖b x‖ ^ p) μ := by
    simpa only [ENNReal.toReal_ofReal hp0.le] using
      hb.integrable_norm_rpow hpenn ENNReal.ofReal_ne_top
  have hsmall : ∀ᶠ t : ℝ in 𝓝[≠] 0, |t| ≤ 1 := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)] with t ht
    have hdist : dist t 0 < 1 := ht
    have habs : |t| < 1 := by simpa only [Real.dist_eq, sub_zero] using hdist
    exact habs.le
  apply tendsto_integral_filter_of_dominated_convergence
    (fun x => 2 * C * upperBregmanConstant p * (‖a x‖ ^ p + 2 * ‖b x‖ ^ p))
  · exact Filter.Eventually.of_forall fun t => secondRemainder_aestronglyMeasurable
      p t γ a b hγm ha.aestronglyMeasurable hb.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin, hsmall] with t ht ht1
    filter_upwards [hγpos, hγb] with x hγx hγbx
    rw [Real.norm_eq_abs, abs_of_nonneg (secondRemainder_nonneg p (γ x) t (by linarith) hγx _ _)]
    have hu := secondRemainder_upper_superquadratic p (γ x) t hp hγx.le ht ht1 (a x) (b x)
    have hγle : γ x ≤ C := (le_abs_self _).trans hγbx
    have hCp : 0 ≤ upperBregmanConstant p := (upperBregmanConstant_pos p (by linarith)).le
    have hcoef : 2 * γ x * upperBregmanConstant p ≤ 2 * C * upperBregmanConstant p :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hγle (by norm_num)) hCp
    have hmixed := mixed_power_le_sum p hp.le (a x) (b x)
    have hsum : ‖a x‖ ^ (p - 2) * ‖b x‖ ^ 2 + ‖b x‖ ^ p ≤
        ‖a x‖ ^ p + 2 * ‖b x‖ ^ p := by linarith
    have hnonneg : 0 ≤ ‖a x‖ ^ (p - 2) * ‖b x‖ ^ 2 + ‖b x‖ ^ p :=
      add_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (sq_nonneg _))
        (Real.rpow_nonneg (norm_nonneg _) _)
    have hcoeffNonneg : 0 ≤ 2 * C * upperBregmanConstant p :=
      mul_nonneg (mul_nonneg (by norm_num) hC) hCp
    exact hu.trans (mul_le_mul hcoef hsum hnonneg hcoeffNonneg)
  · exact (hai.add (hbi.const_mul 2)).const_mul (2 * C * upperBregmanConstant p)
  · exact Filter.Eventually.of_forall fun x =>
      tendsto_secondRemainder_superquadratic p (γ x) hp (a x) (b x)

/-- The singular form-domain condition gives the scalar weighted density
needed by dominated convergence. This is derived from the actual tensor's
ellipticity, including the zero-gradient constraint on the critical set. -/
theorem weighted_density_integrable_of_quadratic (p : ℝ) (hp : 1 < p)
    (γ : X → ℝ) (a b : X → E)
    (hγm : AEStronglyMeasurable γ μ) (ham : AEStronglyMeasurable a μ)
    (hbm : AEStronglyMeasurable b μ) (hγpos : ∀ᵐ x ∂μ, 0 < γ x)
    (hcritical : ∀ᵐ x ∂μ, a x = 0 → b x = 0)
    (hquadratic : Integrable (fun x => ⟪b x, fluxDerivative p (γ x) (a x) (b x)⟫_ℝ) μ) :
    Integrable (fun x => γ x * ‖a x‖ ^ (p - 2) * ‖b x‖ ^ 2) μ := by
  let m : ℝ := min 1 (p - 1)
  have hmpos : 0 < m := lt_min zero_lt_one (sub_pos.mpr hp)
  have hmeas : AEStronglyMeasurable
      (fun x => γ x * ‖a x‖ ^ (p - 2) * ‖b x‖ ^ 2) μ :=
    ((hγm.aemeasurable.mul (ham.norm.aemeasurable.pow_const (p - 2))).mul
      (hbm.norm.aemeasurable.pow_const (2 : ℕ))).aestronglyMeasurable
  apply (hquadratic.const_mul (1 / m)).mono' hmeas
  filter_upwards [hγpos, hcritical] with x hγx hcx
  have hw : 0 ≤ γ x * ‖a x‖ ^ (p - 2) * ‖b x‖ ^ 2 :=
    mul_nonneg (mul_nonneg hγx.le (Real.rpow_nonneg (norm_nonneg _) _)) (sq_nonneg _)
  rw [Real.norm_eq_abs, abs_of_nonneg hw]
  by_cases hax : a x = 0
  · have hbx := hcx hax
    simp only [hbx, map_zero, inner_zero_left, norm_zero,
      zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero, le_refl]
  · have hlow := (fluxDerivative_bounds p (γ x) hγx.le (a x) (b x) hax).1
    have hproduct : (γ x * ‖a x‖ ^ (p - 2) * ‖b x‖ ^ 2) * m ≤
        ⟪b x, fluxDerivative p (γ x) (a x) (b x)⟫_ℝ := by
      dsimp [m]
      nlinarith [hlow]
    have hdiv := (le_div_iff₀ hmpos).2 hproduct
    simpa only [one_div, div_eq_mul_inv, mul_comm, one_mul] using hdiv

/-- The fixed-competitor singular limit with the genuine tensor form-domain
condition itself, rather than a scalar domination hypothesis. -/
theorem tendsto_integral_secondRemainder_singular_of_quadratic
    (p : ℝ) (hp : 1 < p) (hp2 : p < 2) (γ : X → ℝ) (a b : X → E)
    (hγm : AEStronglyMeasurable γ μ) (ham : AEStronglyMeasurable a μ)
    (hbm : AEStronglyMeasurable b μ) (hγpos : ∀ᵐ x ∂μ, 0 < γ x)
    (hcritical : ∀ᵐ x ∂μ, a x = 0 → b x = 0)
    (hquadratic : Integrable (fun x => ⟪b x, fluxDerivative p (γ x) (a x) (b x)⟫_ℝ) μ) :
    Tendsto (fun t : ℝ => ∫ x, secondRemainder p (γ x) t (a x) (b x) ∂μ)
      (𝓝[≠] 0) (𝓝 (∫ x, ⟪b x, fluxDerivative p (γ x) (a x) (b x)⟫_ℝ ∂μ)) :=
  tendsto_integral_secondRemainder_singular p hp hp2 γ a b hγm ham hbm hγpos hcritical
    (weighted_density_integrable_of_quadratic p hp γ a b hγm ham hbm hγpos hcritical hquadratic)

/-- The actual singular nonlinear remainders are integrable for every
nonzero parameter, as required before using their real integrals. -/
theorem secondRemainder_integrable_singular (p t : ℝ) (hp : 1 < p) (hp2 : p < 2)
    (ht : t ≠ 0) (γ : X → ℝ) (a b : X → E)
    (hγm : AEStronglyMeasurable γ μ) (ham : AEStronglyMeasurable a μ)
    (hbm : AEStronglyMeasurable b μ) (hγpos : ∀ᵐ x ∂μ, 0 < γ x)
    (hcritical : ∀ᵐ x ∂μ, a x = 0 → b x = 0)
    (hweighted : Integrable (fun x => γ x * ‖a x‖ ^ (p - 2) * ‖b x‖ ^ 2) μ) :
    Integrable (fun x => secondRemainder p (γ x) t (a x) (b x)) μ := by
  apply hweighted.mono' (secondRemainder_aestronglyMeasurable p t γ a b hγm ham hbm)
  filter_upwards [hγpos, hcritical] with x hγx hcx
  rw [Real.norm_eq_abs, abs_of_nonneg (secondRemainder_nonneg p (γ x) t hp hγx _ _)]
  by_cases hax : a x = 0
  · have hbx := hcx hax
    simp only [hbx, secondRemainder_zero, norm_zero,
      zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero, le_refl]
  · exact secondRemainder_upper_singular p (γ x) t hp hp2 hγx.le ht (a x) (b x) hax

end WeightedCalderon
