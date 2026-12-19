module

public import FluxMonotonicity
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Convexity and Bregman remainders for the actual power energy

The definitions below use the energy and flux actually differentiated in
`FluxDerivative`. Strict supporting inequalities follow from the proved
strict monotonicity and Mathlib's kernel-checked mean value theorem, including
paths through a critical vector. No convexity or PDE theorem is assumed.

Source: `weighted_p_calderon.tex`, the definition of `D_p(b,a)` and equations
`eq:convexity-lower`, `eq:convexity-upper-degenerate`, and
`eq:convexity-upper-singular`. Quantitative bounds are developed below.
-/

@[expose] public section

namespace WeightedCalderon

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Bregman remainder for the energy with a fixed scalar weight. -/
noncomputable def bregmanGap (p γ : ℝ) (b a : E) : ℝ :=
  energyDensity p γ b - energyDensity p γ a - ⟪b - a, flux p γ a⟫_ℝ

/-- The unweighted remainder `D_p(b,a)` in the manuscript. -/
noncomputable def bregman (p : ℝ) (b a : E) : ℝ := bregmanGap p 1 b a

/-- The definition agrees with the exact source formula. -/
theorem bregman_formula (p : ℝ) (b a : E) :
    bregman p b a = (‖b‖ ^ p - ‖a‖ ^ p) / p -
      ⟪b - a, ‖a‖ ^ (p - 2) • a⟫_ℝ := by
  simp only [bregman, bregmanGap, energyDensity, flux, one_mul]
  ring

/-- A fixed weight scales the exact remainder by that weight. -/
theorem bregmanGap_eq_mul_bregman (p γ : ℝ) (b a : E) :
    bregmanGap p γ b a = γ * bregman p b a := by
  simp only [bregman, bregmanGap, energyDensity, flux, inner_smul_right, one_mul]
  ring

/-- The two remainders sum to the genuine flux monotonicity expression. -/
theorem bregmanGap_symmetrization (p γ : ℝ) (b a : E) :
    bregmanGap p γ b a + bregmanGap p γ a b =
      ⟪b - a, flux p γ b - flux p γ a⟫_ℝ := by
  simp only [bregmanGap, inner_sub_left, inner_sub_right]
  ring

/-- The first variation along any affine vector path, including every
critical vector on that path. -/
theorem hasDerivAt_energy_line (p γ : ℝ) (hp : 1 < p) (a d : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => energyDensity p γ (a + s • d))
      ⟪d, flux p γ (a + t • d)⟫_ℝ t := by
  have hpath : HasDerivAt (fun s : ℝ => a + s • d) d t := by
    simpa only [one_smul, id_eq] using
      ((hasDerivAt_id t).smul_const d).const_add a
  have hcomm : ⟪flux p γ (a + t • d), d⟫_ℝ = ⟪d, flux p γ (a + t • d)⟫_ℝ :=
    real_inner_comm _ _
  convert! (hasFDerivAt_energyDensity p γ hp (a + t • d)).comp_hasDerivAt t hpath using 1
  exact hcomm.symm

/-- The exact derivative of the first-order remainder along a vector path. -/
theorem hasDerivAt_remainder_line (p γ : ℝ) (hp : 1 < p) (a d : E) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ => energyDensity p γ (a + s • d) - energyDensity p γ a -
        s * ⟪d, flux p γ a⟫_ℝ)
      ⟪d, flux p γ (a + t • d) - flux p γ a⟫_ℝ t := by
  convert! ((hasDerivAt_energy_line p γ hp a d t).sub_const (energyDensity p γ a)).sub
      ((hasDerivAt_id t).mul_const ⟪d, flux p γ a⟫_ℝ) using 1
  simp only [one_mul, inner_sub_right]

/-- Strict positivity of the actual first-order remainder at distinct vectors.
The mean-value proof never assumes a second derivative at a critical point. -/
theorem bregmanGap_pos (p γ : ℝ) (hp : 1 < p) (hγ : 0 < γ)
    (b a : E) (hba : b ≠ a) : 0 < bregmanGap p γ b a := by
  let d : E := b - a
  let g : ℝ → ℝ := fun s => energyDensity p γ (a + s • d) - energyDensity p γ a -
    s * ⟪d, flux p γ a⟫_ℝ
  let g' : ℝ → ℝ := fun s => ⟪d, flux p γ (a + s • d) - flux p γ a⟫_ℝ
  have hg (t : ℝ) : HasDerivAt g (g' t) t := hasDerivAt_remainder_line p γ hp a d t
  have hgd : Differentiable ℝ g := fun t => (hg t).differentiableAt
  obtain ⟨c, hc, hvalue⟩ := exists_hasDerivAt_eq_slope g g' zero_lt_one
    hgd.continuous.continuousOn (fun t _ => hg t)
  have hd : d ≠ 0 := sub_ne_zero.mpr hba
  have hy : a + c • d ≠ a := by
    intro heq
    have hzero := congrArg (fun x : E => x - a) heq
    simp only [add_sub_cancel_left, sub_self] at hzero
    exact (smul_ne_zero (ne_of_gt hc.1) hd) hzero
  have hmono := flux_strict_monotone p γ hp hγ (a + c • d) a hy
  have hpositive : 0 < c * g' c := by
    simpa only [add_sub_cancel_left, real_inner_smul_left] using hmono
  have hgpos : 0 < g' c := (mul_pos_iff_of_pos_left hc.1).mp hpositive
  have hgzero : g 0 = 0 := by simp only [g, zero_smul, add_zero, sub_self, zero_mul]
  have haone : a + (1 : ℝ) • d = b := by
    dsimp [d]
    rw [one_smul, ← add_sub_assoc, add_comm a b, add_sub_cancel_right]
  have hgone : g 1 = bregmanGap p γ b a := by
    simp only [g, haone, one_mul, bregmanGap]
    rfl
  have hfinal : g' c = bregmanGap p γ b a := by
    simpa only [hgone, hgzero, sub_zero, div_one] using hvalue
  exact hfinal ▸ hgpos

/-- Nonnegativity of the first-order remainder for all vectors. -/
theorem bregmanGap_nonneg (p γ : ℝ) (hp : 1 < p) (hγ : 0 < γ) (b a : E) :
    0 ≤ bregmanGap p γ b a := by
  by_cases hba : b = a
  · simp only [hba, bregmanGap, sub_self, inner_zero_left, le_refl]
  · exact (bregmanGap_pos p γ hp hγ b a hba).le

/-- The exact source remainder is positive at distinct vectors. -/
theorem bregman_pos (p : ℝ) (hp : 1 < p) (b a : E) (hba : b ≠ a) :
    0 < bregman p b a := bregmanGap_pos p 1 hp zero_lt_one b a hba

/-- The exact source remainder is nonnegative, including at the origin. -/
theorem bregman_nonneg (p : ℝ) (hp : 1 < p) (b a : E) :
    0 ≤ bregman p b a := bregmanGap_nonneg p 1 hp zero_lt_one b a

/-- Supporting-plane inequality for the actual energy integrand. -/
theorem energy_supporting_plane (p γ : ℝ) (hp : 1 < p) (hγ : 0 < γ) (b a : E) :
    energyDensity p γ a + ⟪b - a, flux p γ a⟫_ℝ ≤ energyDensity p γ b := by
  have h := bregmanGap_nonneg p γ hp hγ b a
  dsimp [bregmanGap] at h
  linarith

/-- The supporting plane has strict inequality away from its base point. -/
theorem energy_supporting_plane_strict (p γ : ℝ) (hp : 1 < p) (hγ : 0 < γ)
    (b a : E) (hba : b ≠ a) :
    energyDensity p γ a + ⟪b - a, flux p γ a⟫_ℝ < energyDensity p γ b := by
  have h := bregmanGap_pos p γ hp hγ b a hba
  dsimp [bregmanGap] at h
  linarith

/-- Strict convexity of the actual weighted energy density on the whole
inner-product space, including every critical vector. -/
theorem strictConvexOn_energyDensity (p γ : ℝ) (hp : 1 < p) (hγ : 0 < γ) :
    StrictConvexOn ℝ Set.univ (energyDensity p γ : E → ℝ) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ hxy t u ht hu htu
  let z : E := t • x + u • y
  have hxnonneg := bregmanGap_nonneg p γ hp hγ x z
  have hynonneg := bregmanGap_nonneg p γ hp hγ y z
  have hweighted : 0 < t * bregmanGap p γ x z + u * bregmanGap p γ y z := by
    by_cases hxz : x = z
    · have hyz : y ≠ z := by
        intro hyz
        exact hxy (hxz.trans hyz.symm)
      exact add_pos_of_nonneg_of_pos (mul_nonneg ht.le hxnonneg)
        (mul_pos hu (bregmanGap_pos p γ hp hγ y z hyz))
    · exact add_pos_of_pos_of_nonneg (mul_pos ht (bregmanGap_pos p γ hp hγ x z hxz))
        (mul_nonneg hu.le hynonneg)
  have hzinner : ⟪z, flux p γ z⟫_ℝ =
      t * ⟪x, flux p γ z⟫_ℝ + u * ⟪y, flux p γ z⟫_ℝ := by
    simp only [z, inner_add_left, real_inner_smul_left]
  have hcancel : t * ⟪x - z, flux p γ z⟫_ℝ + u * ⟪y - z, flux p γ z⟫_ℝ = 0 := by
    simp only [inner_sub_left]
    calc
      t * (⟪x, flux p γ z⟫_ℝ - ⟪z, flux p γ z⟫_ℝ) +
          u * (⟪y, flux p γ z⟫_ℝ - ⟪z, flux p γ z⟫_ℝ) =
        t * ⟪x, flux p γ z⟫_ℝ + u * ⟪y, flux p γ z⟫_ℝ -
          (t + u) * ⟪z, flux p γ z⟫_ℝ := by ring
      _ = 0 := by rw [htu, one_mul, hzinner]; ring
  have hidentity : t * bregmanGap p γ x z + u * bregmanGap p γ y z =
      t * energyDensity p γ x + u * energyDensity p γ y - energyDensity p γ z := by
    simp only [bregmanGap]
    calc
      t * (energyDensity p γ x - energyDensity p γ z - ⟪x - z, flux p γ z⟫_ℝ) +
          u * (energyDensity p γ y - energyDensity p γ z - ⟪y - z, flux p γ z⟫_ℝ) =
        t * energyDensity p γ x + u * energyDensity p γ y -
          (t + u) * energyDensity p γ z -
          (t * ⟪x - z, flux p γ z⟫_ℝ + u * ⟪y - z, flux p γ z⟫_ℝ) := by ring
      _ = _ := by rw [htu, one_mul, hcancel, sub_zero]
  rw [hidentity] at hweighted
  exact sub_pos.mp hweighted

/-- Convexity, derived from the genuine strict supporting inequalities. -/
theorem convexOn_energyDensity (p γ : ℝ) (hp : 1 < p) (hγ : 0 < γ) :
    ConvexOn ℝ Set.univ (energyDensity p γ : E → ℝ) :=
  (strictConvexOn_energyDensity p γ hp hγ).convexOn

/-- An exact decomposition useful for quantitative monotonicity when `p ≥ 2`. -/
theorem flux_monotonicity_second_decomposition (p γ : ℝ) (a b : E) :
    ⟪a - b, flux p γ a - flux p γ b⟫_ℝ =
      γ / 2 * ((‖a‖ ^ (p - 2) + ‖b‖ ^ (p - 2)) * ‖a - b‖ ^ 2 +
        (‖a‖ ^ (p - 2) - ‖b‖ ^ (p - 2)) * (‖a‖ ^ 2 - ‖b‖ ^ 2)) := by
  have hcomm : ⟪b, a⟫_ℝ = ⟪a, b⟫_ℝ := real_inner_comm _ _
  simp only [flux, inner_sub_left, inner_sub_right, inner_smul_right,
    real_inner_self_eq_norm_sq, norm_sub_sq_real, hcomm]
  ring

/-- A quantitative monotonicity bound for the actual flux for every `p ≥ 2`.
The explicit positive constant is deliberately allowed to be nonsharp. -/
theorem flux_strong_monotone_ge_two (p γ : ℝ) (hp : 2 ≤ p) (hγ : 0 ≤ γ) (a b : E) :
    (γ / (2 * (2 : ℝ) ^ (p - 2))) * (‖a‖ + ‖b‖) ^ (p - 2) * ‖a - b‖ ^ 2 ≤
      ⟪a - b, flux p γ a - flux p γ b⟫_ℝ := by
  have hq : 0 ≤ p - 2 := sub_nonneg.mpr hp
  have ha0 := Real.rpow_nonneg (norm_nonneg a) (p - 2)
  have hb0 := Real.rpow_nonneg (norm_nonneg b) (p - 2)
  have hcross : 0 ≤ (‖a‖ ^ (p - 2) - ‖b‖ ^ (p - 2)) * (‖a‖ ^ 2 - ‖b‖ ^ 2) := by
    rcases le_total ‖a‖ ‖b‖ with hab | hba
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (Real.rpow_le_rpow (norm_nonneg a) hab hq))
        (sub_nonpos.mpr ((sq_le_sq₀ (norm_nonneg a) (norm_nonneg b)).mpr hab))
    · exact mul_nonneg
        (sub_nonneg.mpr (Real.rpow_le_rpow (norm_nonneg b) hba hq))
        (sub_nonneg.mpr ((sq_le_sq₀ (norm_nonneg b) (norm_nonneg a)).mpr hba))
  have hsum : ((‖a‖ + ‖b‖) / 2) ^ (p - 2) ≤ ‖a‖ ^ (p - 2) + ‖b‖ ^ (p - 2) := by
    rcases le_total ‖a‖ ‖b‖ with hab | hba
    · have hh : (‖a‖ + ‖b‖) / 2 ≤ ‖b‖ := by linarith
      exact (Real.rpow_le_rpow (by positivity) hh hq).trans (le_add_of_nonneg_left ha0)
    · have hh : (‖a‖ + ‖b‖) / 2 ≤ ‖a‖ := by linarith
      exact (Real.rpow_le_rpow (by positivity) hh hq).trans (le_add_of_nonneg_right hb0)
  have hγhalf : 0 ≤ γ / 2 := div_nonneg hγ (by norm_num)
  have hscaled := mul_le_mul_of_nonneg_right hsum
    (mul_nonneg hγhalf (sq_nonneg ‖a - b‖))
  have hcrossγ := mul_nonneg hγhalf hcross
  have htwopow : (2 : ℝ) ^ (p - 2) ≠ 0 :=
    ne_of_gt (Real.rpow_pos_of_pos (by norm_num) _)
  calc
    (γ / (2 * (2 : ℝ) ^ (p - 2))) * (‖a‖ + ‖b‖) ^ (p - 2) * ‖a - b‖ ^ 2 =
        ((‖a‖ + ‖b‖) / 2) ^ (p - 2) * (γ / 2 * ‖a - b‖ ^ 2) := by
      rw [Real.div_rpow (add_nonneg (norm_nonneg a) (norm_nonneg b)) (by norm_num) (p - 2)]
      field_simp [htwopow]
    _ ≤ (‖a‖ ^ (p - 2) + ‖b‖ ^ (p - 2)) * (γ / 2 * ‖a - b‖ ^ 2) := hscaled
    _ = γ / 2 * (‖a‖ ^ (p - 2) + ‖b‖ ^ (p - 2)) * ‖a - b‖ ^ 2 := by ring
    _ ≤ γ / 2 * (‖a‖ ^ (p - 2) + ‖b‖ ^ (p - 2)) * ‖a - b‖ ^ 2 +
        γ / 2 * ((‖a‖ ^ (p - 2) - ‖b‖ ^ (p - 2)) * (‖a‖ ^ 2 - ‖b‖ ^ 2)) :=
      le_add_of_nonneg_right hcrossγ
    _ = ⟪a - b, flux p γ a - flux p γ b⟫_ℝ := by
      rw [flux_monotonicity_second_decomposition]
      ring

/-- Exact conversion between a power of squared norm and a real norm power. -/
theorem norm_sq_rpow_half {F : Type*} [NormedAddCommGroup F] (q : ℝ) (a : F) :
    (‖a‖ ^ (2 : ℕ)) ^ (q / 2) = ‖a‖ ^ q := by
  rw [← Real.rpow_natCast_mul (norm_nonneg a) 2 (q / 2)]
  congr 1
  ring

/-- The exact tangent upper bound for every sublinear real power, including
the endpoint exponent one. This reuses Mathlib's real Bernoulli inequality. -/
theorem rpow_sublinear_tangent (x y q : ℝ) (hx : 0 < x) (hy : 0 ≤ y)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    y ^ q ≤ x ^ q + q * x ^ (q - 1) * (y - x) := by
  have hdiv : 0 ≤ y / x := div_nonneg hy hx.le
  have hs : -1 ≤ y / x - 1 := by linarith
  have hbern := rpow_one_add_le_one_add_mul_self hs hq0 hq1
  have hbase : (1 : ℝ) + (y / x - 1) = y / x := by ring
  rw [hbase, Real.div_rpow hy hx.le q] at hbern
  have hxp : 0 < x ^ q := Real.rpow_pos_of_pos hx q
  have hmul := (div_le_iff₀ hxp).mp hbern
  have hidentity : (1 + q * (y / x - 1)) * x ^ q =
      x ^ q + q * x ^ (q - 1) * (y - x) := by
    rw [Real.rpow_sub_one (ne_of_gt hx) q]
    field_simp [ne_of_gt hx]
  exact hmul.trans_eq hidentity

/-- The singular-range Bregman upper estimate in the manuscript holds with
the exact universal constant `C_p = 1/2`. The endpoint `p = 2` also holds. -/
theorem bregman_upper_le_two (p : ℝ) (hp : 1 < p) (hp2 : p ≤ 2)
    (b a : E) (ha : a ≠ 0) :
    bregman p b a ≤ (1 / 2 : ℝ) * ‖a‖ ^ (p - 2) * ‖b - a‖ ^ 2 := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have htan := rpow_sublinear_tangent (‖a‖ ^ 2) (‖b‖ ^ 2) (p / 2)
    (sq_pos_of_pos (norm_pos_iff.mpr ha)) (sq_nonneg ‖b‖)
    (by linarith : 0 ≤ p / 2) (by linarith : p / 2 ≤ 1)
  have hexp : p / 2 - 1 = (p - 2) / 2 := by ring
  rw [norm_sq_rpow_half p b, norm_sq_rpow_half p a,
    hexp, norm_sq_rpow_half (p - 2) a] at htan
  have hbound : (‖b‖ ^ p - ‖a‖ ^ p) / p ≤
      ‖a‖ ^ (p - 2) / 2 * (‖b‖ ^ 2 - ‖a‖ ^ 2) := by
    apply (div_le_iff₀ hp0).mpr
    nlinarith [htan]
  calc
    bregman p b a = (‖b‖ ^ p - ‖a‖ ^ p) / p -
        ‖a‖ ^ (p - 2) * (⟪b, a⟫_ℝ - ‖a‖ ^ 2) := by
      simp only [bregman_formula, inner_smul_right, inner_sub_left,
        real_inner_self_eq_norm_sq]
    _ ≤ ‖a‖ ^ (p - 2) / 2 * (‖b‖ ^ 2 - ‖a‖ ^ 2) -
        ‖a‖ ^ (p - 2) * (⟪b, a⟫_ℝ - ‖a‖ ^ 2) :=
      sub_le_sub_right hbound _
    _ = (1 / 2 : ℝ) * ‖a‖ ^ (p - 2) * ‖b - a‖ ^ 2 := by
      rw [norm_sub_sq_real]
      ring

end WeightedCalderon
