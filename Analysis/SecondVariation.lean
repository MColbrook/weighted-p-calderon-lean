module

public import QuantitativeBregman
public import Mathlib.Analysis.Calculus.LHopital
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Actual second remainders of the weighted power energy

Source: `weighted_p_calderon.tex`, `eq:exact-second-remainder` and the
display defining `F_t(x,b)` immediately before
`eq:supporting-plane-lower`. The spatial point is fixed in the pointwise
theorems. Derivatives and limits are proved from the actual power energy;
no differentiability of a PDE solution map is assumed.

The Taylor limit below reuses Mathlib's kernel-checked real L'Hopital
theorem and the actual flux derivative proved in `FluxDerivative`.
-/

@[expose] public section

namespace WeightedCalderon

open Filter
open scoped Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The exact manuscript remainder density, including the spatial weight.
Only theorems with `t≠0` use it as a difference quotient. -/
noncomputable def secondRemainder (p γ t : ℝ) (a b : E) : ℝ :=
  (2 / t ^ 2) * (energyDensity p γ (a + t • b) - energyDensity p γ a -
    t * ⟪b, flux p γ a⟫_ℝ)

/-- The actual gradient of the remainder in its competitor vector. -/
noncomputable def secondRemainderGradient (p γ t : ℝ) (a b : E) : E :=
  (2 / t) • (flux p γ (a + t • b) - flux p γ a)

theorem secondRemainder_eq_bregmanGap (p γ t : ℝ) (a b : E) :
    secondRemainder p γ t a b = (2 / t ^ 2) * bregmanGap p γ (a + t • b) a := by
  simp only [secondRemainder, bregmanGap, add_sub_cancel_left, real_inner_smul_left]

theorem secondRemainder_zero (p γ t : ℝ) (a : E) :
    secondRemainder p γ t a 0 = 0 := by
  simp [secondRemainder]

theorem secondRemainderGradient_zero (p γ t : ℝ) (a : E) :
    secondRemainderGradient p γ t a 0 = 0 := by
  simp [secondRemainderGradient]

theorem secondRemainder_nonneg (p γ t : ℝ) (hp : 1 < p) (hγ : 0 < γ) (a b : E) :
    0 ≤ secondRemainder p γ t a b := by
  rw [secondRemainder_eq_bregmanGap]
  exact mul_nonneg (div_nonneg (by norm_num) (sq_nonneg t))
    (bregmanGap_nonneg p γ hp hγ _ _)

/-- An actual Frechet derivative in the vector argument, at every competitor
vector, including those for which `a+t•b=0`. -/
theorem hasFDerivAt_secondRemainder (p γ t : ℝ) (hp : 1 < p) (ht : t ≠ 0)
    (a b : E) :
    HasFDerivAt (secondRemainder p γ t a)
      (innerSL ℝ (secondRemainderGradient p γ t a b)) b := by
  have hpath : HasFDerivAt (fun x : E => a + t • x)
      (t • ContinuousLinearMap.id ℝ E) b := by
    convert! ((hasFDerivAt_id b).const_smul t).const_add a using 1
  have henergy := (hasFDerivAt_energyDensity p γ hp (a + t • b)).comp b hpath
  have hlin := ((innerSL ℝ (flux p γ a)).hasFDerivAt (x := b)).const_mul t
  have htotal := ((henergy.sub_const (energyDensity p γ a)).sub hlin).const_mul (2 / t ^ 2)
  convert! htotal using 1
  · funext x
    change (2 / t ^ 2) * (energyDensity p γ (a + t • x) - energyDensity p γ a -
      t * ⟪x, flux p γ a⟫_ℝ) = (2 / t ^ 2) *
      (energyDensity p γ (a + t • x) - energyDensity p γ a - t * ⟪flux p γ a, x⟫_ℝ)
    rw [show ⟪x, flux p γ a⟫_ℝ = ⟪flux p γ a, x⟫_ℝ from real_inner_comm _ _]
  · ext v
    simp only [secondRemainderGradient, innerSL_apply_apply, real_inner_smul_left,
      inner_sub_left, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, sub_apply, inner_smul_right, smul_eq_mul]
    field_simp [ht]

/-- Supporting planes for the exact remainder, for both signs of the
nonzero parameter, derived from the genuine energy supporting plane. -/
theorem secondRemainder_supporting_plane (p γ t : ℝ) (hp : 1 < p) (hγ : 0 < γ)
    (ht : t ≠ 0) (a b c : E) :
    secondRemainder p γ t a c +
      ⟪b - c, secondRemainderGradient p γ t a c⟫_ℝ ≤ secondRemainder p γ t a b := by
  have hs := energy_supporting_plane p γ hp hγ (a + t • b) (a + t • c)
  have hnonneg : 0 ≤ energyDensity p γ (a + t • b) - energyDensity p γ (a + t • c) -
      ⟪(a + t • b) - (a + t • c), flux p γ (a + t • c)⟫_ℝ := by linarith
  have hscaled := mul_nonneg (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg t)) hnonneg
  have hpath : (a + t • b) - (a + t • c) = t • (b - c) := by
    rw [smul_sub]
    abel
  have hid : secondRemainder p γ t a b - secondRemainder p γ t a c -
      ⟪b - c, secondRemainderGradient p γ t a c⟫_ℝ =
      (2 / t ^ 2) * (energyDensity p γ (a + t • b) - energyDensity p γ (a + t • c) -
        ⟪(a + t • b) - (a + t • c), flux p γ (a + t • c)⟫_ℝ) := by
    rw [hpath]
    simp only [secondRemainder, secondRemainderGradient, real_inner_smul_left,
      inner_smul_right, inner_sub_left, inner_sub_right]
    field_simp [ht]
    ring
  linarith [hid, hscaled]

/-- The actual first-order flux quotient at every regular reference vector. -/
theorem tendsto_flux_directional_quotient (p γ : ℝ) (a b : E) (ha : a ≠ 0) :
    Tendsto (fun t : ℝ => t⁻¹ • (flux p γ (a + t • b) - flux p γ a))
      (𝓝[≠] 0) (𝓝 (fluxDerivative p γ a b)) := by
  have hpath : HasDerivAt (fun t : ℝ => a + t • b) b 0 := by
    simpa only [one_smul, id_eq] using ((hasDerivAt_id (0 : ℝ)).smul_const b).const_add a
  have hflux0 : HasFDerivAt (flux p γ) (fluxDerivative p γ a) (a + (0 : ℝ) • b) := by
    simpa only [zero_smul, add_zero] using hasFDerivAt_flux p γ a ha
  have hflux := hflux0.comp_hasDerivAt 0 hpath
  simpa only [Function.comp_apply, zero_add, zero_smul, add_zero] using hflux.tendsto_slope_zero

/-- The displayed competitor-gradient limit in the manuscript, with the
actual nonlinear remainder and the actual flux derivative. -/
theorem tendsto_secondRemainderGradient (p γ : ℝ) (a b : E) (ha : a ≠ 0) :
    Tendsto (fun t : ℝ => secondRemainderGradient p γ t a b)
      (𝓝[≠] 0) (𝓝 ((2 : ℝ) • fluxDerivative p γ a b)) := by
  have h := (tendsto_const_nhds (x := (2 : ℝ))).smul
    (tendsto_flux_directional_quotient p γ a b ha)
  simpa only [secondRemainderGradient, div_eq_mul_inv, smul_smul] using h

/-- The genuine second-order Taylor limit at a regular reference vector.
The limit is two-sided through nonzero real parameters. -/
theorem tendsto_secondRemainder (p γ : ℝ) (hp : 1 < p) (a b : E) (ha : a ≠ 0) :
    Tendsto (fun t : ℝ => secondRemainder p γ t a b)
      (𝓝[≠] 0) (𝓝 ⟪b, fluxDerivative p γ a b⟫_ℝ) := by
  have hflux := tendsto_flux_directional_quotient p γ a b ha
  have hinner := ((innerSL ℝ b).continuous.tendsto (fluxDerivative p γ a b)).comp hflux
  have hderivlim : Tendsto
      (fun t : ℝ => ⟪b, flux p γ (a + t • b) - flux p γ a⟫_ℝ / (2 * t))
      (𝓝[≠] 0) (𝓝 (⟪b, fluxDerivative p γ a b⟫_ℝ / 2)) := by
    convert! hinner.div_const 2 using 1
    funext t
    simp only [Function.comp_apply, innerSL_apply_apply, inner_smul_right, div_eq_mul_inv,
      mul_inv_rev]
    ring
  have hR : ∀ t : ℝ, HasDerivAt (remainderLine p γ a b)
      ⟪b, flux p γ (a + t • b) - flux p γ a⟫_ℝ t :=
    fun t => hasDerivAt_remainder_line p γ hp a b t
  have hRlim : Tendsto (remainderLine p γ a b) (𝓝[≠] 0) (𝓝 0) := by
    have h : Tendsto (remainderLine p γ a b) (𝓝[≠] 0) (𝓝 (remainderLine p γ a b 0)) :=
      (hR 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa only [remainderLine_zero] using h
  have hsq : ∀ t : ℝ, HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
    intro t
    convert! (hasDerivAt_id t).pow 2 using 1
    simp
  have hsqne : ∀ᶠ t : ℝ in 𝓝[≠] 0, 2 * t ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_ne_zero (by norm_num) ht
  have hsqlim : Tendsto (fun t : ℝ => t ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    have h : ContinuousAt (fun t : ℝ => t ^ 2) 0 := by fun_prop
    simpa using h.tendsto.mono_left nhdsWithin_le_nhds
  have hquot := HasDerivAt.lhopital_zero_nhdsNE
    (Filter.Eventually.of_forall hR) (Filter.Eventually.of_forall hsq) hsqne hRlim hsqlim hderivlim
  convert! hquot.const_mul 2 using 1
  · funext t
    simp only [secondRemainder, remainderLine, div_eq_mul_inv]
    ring
  · have hvalue : (2 : ℝ) * (⟪b, fluxDerivative p γ a b⟫_ℝ / 2) =
        ⟪b, fluxDerivative p γ a b⟫_ℝ := by ring
    rw [hvalue]

/-- The critical-set density in the manuscript is an exact identity, for
either sign of the nonzero parameter. -/
theorem secondRemainder_at_zero (p γ t : ℝ) (hp : 1 < p) (ht : t ≠ 0) (b : E) :
    secondRemainder p γ t (0 : E) b = (2 * γ / p) * |t| ^ (p - 2) * ‖b‖ ^ p := by
  have hp0 : p ≠ 0 := ne_of_gt (lt_trans zero_lt_one hp)
  have habs : 0 < |t| := abs_pos.mpr ht
  have hpow : |t| ^ p = |t| ^ (p - 2) * t ^ 2 := by
    calc
      |t| ^ p = |t| ^ ((p - 2) + 2) := by rw [sub_add_cancel]
      _ = |t| ^ (p - 2) * |t| ^ (2 : ℝ) := Real.rpow_add habs _ _
      _ = |t| ^ (p - 2) * t ^ 2 := by rw [Real.rpow_ofNat, sq_abs]
  simp only [secondRemainder, energyDensity, norm_zero, Real.zero_rpow hp0,
    mul_zero, flux, smul_zero, inner_zero_right, sub_zero, zero_add,
    norm_smul, Real.norm_eq_abs, Real.mul_rpow (abs_nonneg t) (norm_nonneg b)]
  rw [hpow]
  field_simp [ht]

/-- In the degenerate range the actual second remainder tends to zero on
the critical set, without a nonzero-reference hypothesis. -/
theorem tendsto_secondRemainder_at_zero (p γ : ℝ) (hp : 2 < p) (b : E) :
    Tendsto (fun t : ℝ => secondRemainder p γ t (0 : E) b)
      (𝓝[≠] 0) (𝓝 0) := by
  have hbase : Tendsto (fun t : ℝ => |t|) (𝓝[≠] 0) (𝓝 0) := by
    have h : ContinuousAt (fun t : ℝ => |t|) 0 := continuous_abs.continuousAt
    simpa using h.tendsto.mono_left nhdsWithin_le_nhds
  have hpow := hbase.rpow_const_nhds_zero (sub_pos.mpr hp)
  have hlim := hpow.const_mul ((2 * γ / p) * ‖b‖ ^ p)
  have heq : (fun t : ℝ => secondRemainder p γ t (0 : E) b) =ᶠ[𝓝[≠] 0]
      (fun t => ((2 * γ / p) * ‖b‖ ^ p) * |t| ^ (p - 2)) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [secondRemainder_at_zero p γ t (by linarith) ht b]
    ring
  simpa only [mul_zero] using hlim.congr' heq.symm

theorem fluxDerivative_at_zero (p γ : ℝ) (hp : 2 < p) (b : E) :
    fluxDerivative p γ (0 : E) b = 0 := by
  rw [fluxDerivative_apply]
  simp [linearizedAction, Real.zero_rpow (sub_pos.mpr hp).ne']

/-- The pointwise limit used for dominated convergence in the entire
superquadratic range, now including all critical reference vectors. -/
theorem tendsto_secondRemainder_superquadratic (p γ : ℝ) (hp : 2 < p) (a b : E) :
    Tendsto (fun t : ℝ => secondRemainder p γ t a b)
      (𝓝[≠] 0) (𝓝 ⟪b, fluxDerivative p γ a b⟫_ℝ) := by
  by_cases ha : a = 0
  · subst a
    simpa only [fluxDerivative_at_zero p γ hp, inner_zero_right] using
      tendsto_secondRemainder_at_zero p γ hp b
  · exact tendsto_secondRemainder p γ (by linarith) a b ha

/-- The singular-range pointwise domination used for fixed competitors.
It is uniform in every nonzero real parameter, with no smallness condition. -/
theorem secondRemainder_upper_singular (p γ t : ℝ) (hp : 1 < p) (hp2 : p < 2)
    (hγ : 0 ≤ γ) (ht : t ≠ 0) (a b : E) (ha : a ≠ 0) :
    secondRemainder p γ t a b ≤ γ * ‖a‖ ^ (p - 2) * ‖b‖ ^ 2 := by
  have hu := bregman_upper_le_two p hp hp2.le (a + t • b) a ha
  simp only [add_sub_cancel_left] at hu
  have hscale : 0 ≤ (2 / t ^ 2) * γ :=
    mul_nonneg (div_nonneg (by norm_num) (sq_nonneg t)) hγ
  have hscaled := mul_le_mul_of_nonneg_left hu hscale
  rw [secondRemainder_eq_bregmanGap, bregmanGap_eq_mul_bregman]
  calc
    _ = ((2 / t ^ 2) * γ) * bregman p (a + t • b) a := by ring
    _ ≤ ((2 / t ^ 2) * γ) * ((1 / 2) * ‖a‖ ^ (p - 2) * ‖t • b‖ ^ 2) := hscaled
    _ = γ * ‖a‖ ^ (p - 2) * ‖b‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      field_simp [ht]

/-- A precise superquadratic bound before restricting the size of the
parameter. This records the actual `|t|^(p−2)` factor on the critical set. -/
theorem secondRemainder_upper_superquadratic_exact (p γ t : ℝ) (hp : 2 < p)
    (hγ : 0 ≤ γ) (ht : t ≠ 0) (a b : E) :
    secondRemainder p γ t a b ≤ 2 * γ * upperBregmanConstant p *
      (‖a‖ ^ (p - 2) * ‖b‖ ^ 2 + |t| ^ (p - 2) * ‖b‖ ^ p) := by
  have hu := bregman_upper_degenerate p hp a (t • b)
  have hscale : 0 ≤ (2 / t ^ 2) * γ :=
    mul_nonneg (div_nonneg (by norm_num) (sq_nonneg t)) hγ
  have hscaled := mul_le_mul_of_nonneg_left hu hscale
  have hpow : |t| ^ p = |t| ^ (p - 2) * t ^ 2 := by
    calc
      |t| ^ p = |t| ^ ((p - 2) + 2) := by rw [sub_add_cancel]
      _ = |t| ^ (p - 2) * |t| ^ (2 : ℝ) := Real.rpow_add (abs_pos.mpr ht) _ _
      _ = |t| ^ (p - 2) * t ^ 2 := by rw [Real.rpow_ofNat, sq_abs]
  rw [secondRemainder_eq_bregmanGap, bregmanGap_eq_mul_bregman]
  calc
    _ = ((2 / t ^ 2) * γ) * bregman p (a + t • b) a := by ring
    _ ≤ ((2 / t ^ 2) * γ) * (((p - 1) * ((2 : ℝ) ^ (p - 2)) ^ 2) *
        (‖a‖ ^ (p - 2) * ‖t • b‖ ^ 2 + ‖t • b‖ ^ p)) := hscaled
    _ = 2 * γ * upperBregmanConstant p *
        (‖a‖ ^ (p - 2) * ‖b‖ ^ 2 + |t| ^ (p - 2) * ‖b‖ ^ p) := by
      rw [upperBregmanConstant, ite_eq_right (not_le.mpr hp), norm_smul, Real.norm_eq_abs,
        mul_pow, sq_abs, Real.mul_rpow (abs_nonneg t) (norm_nonneg b), hpow]
      field_simp [ht]

/-- Uniform integrable domination for the superquadratic fixed-competitor
limit once `|t|≤1`. Integrability of this explicit bound is proved separately. -/
theorem secondRemainder_upper_superquadratic (p γ t : ℝ) (hp : 2 < p)
    (hγ : 0 ≤ γ) (ht : t ≠ 0) (ht1 : |t| ≤ 1) (a b : E) :
    secondRemainder p γ t a b ≤ 2 * γ * upperBregmanConstant p *
      (‖a‖ ^ (p - 2) * ‖b‖ ^ 2 + ‖b‖ ^ p) := by
  have hu := secondRemainder_upper_superquadratic_exact p γ t hp hγ ht a b
  have htpow : |t| ^ (p - 2) ≤ 1 :=
    Real.rpow_le_one (abs_nonneg t) ht1 (sub_pos.mpr hp).le
  have hterm := mul_le_mul_of_nonneg_right htpow (Real.rpow_nonneg (norm_nonneg b) p)
  have hcoef : 0 ≤ 2 * γ * upperBregmanConstant p :=
    mul_nonneg (mul_nonneg (by norm_num) hγ) (upperBregmanConstant_pos p (by linarith)).le
  have hterms : ‖a‖ ^ (p - 2) * ‖b‖ ^ 2 + |t| ^ (p - 2) * ‖b‖ ^ p ≤
      ‖a‖ ^ (p - 2) * ‖b‖ ^ 2 + ‖b‖ ^ p := by linarith [hterm]
  have hsum := mul_le_mul_of_nonneg_left hterms hcoef
  exact hu.trans hsum

end WeightedCalderon
