module

public import BregmanBounds

/-!
# Quantitative power-energy remainders

These proofs continue the exact Bregman estimates in Section 2 of the
manuscript. They use the actual flux and first energy derivative, Cauchy--
Schwarz, and Mathlib's real Bernoulli and mean value theorems. In particular,
no second derivative at a critical vector is assumed in the singular range.
-/

@[expose] public section

namespace WeightedCalderon

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The tangent lower bound for real powers at least one, by Bernoulli. -/
theorem rpow_superlinear_tangent (x y q : ℝ) (hx : 0 < x) (hy : 0 ≤ y)
    (hq : 1 ≤ q) :
    x ^ q + q * x ^ (q - 1) * (y - x) ≤ y ^ q := by
  have hdiv : 0 ≤ y / x := div_nonneg hy hx.le
  have hs : -1 ≤ y / x - 1 := by linarith
  have hbern := one_add_mul_self_le_rpow_one_add hs hq
  have hbase : (1 : ℝ) + (y / x - 1) = y / x := by ring
  rw [hbase, Real.div_rpow hy hx.le q] at hbern
  have hxp : 0 < x ^ q := Real.rpow_pos_of_pos hx q
  have hmul := (le_div_iff₀ hxp).mp hbern
  have hidentity : (1 + q * (y / x - 1)) * x ^ q =
      x ^ q + q * x ^ (q - 1) * (y - x) := by
    rw [Real.rpow_sub_one (ne_of_gt hx) q]
    field_simp [ne_of_gt hx]
  exact hidentity ▸ hmul

/-- Uniform lower radial slope bound throughout the singular exponent range. -/
theorem radial_monotonicity_lower_le_two (p : ℝ) (hp : 1 < p) (hp2 : p ≤ 2)
    (r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    (p - 1) * (r + s) ^ (p - 2) * (r - s) ^ 2 ≤
      (r - s) * (r ^ (p - 1) - s ^ (p - 1)) := by
  have hordered : ∀ r s : ℝ, 0 ≤ r → 0 ≤ s → s < r →
      (p - 1) * (r + s) ^ (p - 2) * (r - s) ^ 2 ≤
        (r - s) * (r ^ (p - 1) - s ^ (p - 1)) := by
    intro r s hr hs hsr
    have hrpos : 0 < r := hs.trans_lt hsr
    have htan := rpow_sublinear_tangent r s (p - 1) hrpos hs
      (by linarith : 0 ≤ p - 1) (by linarith : p - 1 ≤ 1)
    have hexp : p - 1 - 1 = p - 2 := by ring
    rw [hexp] at htan
    have hpow := Real.rpow_le_rpow_of_nonpos hrpos (le_add_of_nonneg_right hs)
      (sub_nonpos.mpr hp2)
    have hcoeff := mul_le_mul_of_nonneg_left hpow (sub_pos.mpr hp).le
    have hscaled := mul_le_mul_of_nonneg_right hcoeff (sub_pos.mpr hsr).le
    have hfirst : (p - 1) * (r + s) ^ (p - 2) * (r - s) ≤
        r ^ (p - 1) - s ^ (p - 1) := by nlinarith [htan, hscaled]
    have hfinal := mul_le_mul_of_nonneg_left hfirst (sub_pos.mpr hsr).le
    calc
      (p - 1) * (r + s) ^ (p - 2) * (r - s) ^ 2 =
          (r - s) * ((p - 1) * (r + s) ^ (p - 2) * (r - s)) := by ring
      _ ≤ _ := hfinal
  rcases lt_trichotomy r s with hrs | rfl | hsr
  · have h := hordered s r hs hr hrs
    rw [add_comm s r] at h
    nlinarith [h]
  · simp
  · exact hordered r s hr hs hsr

/-- Uniform upper radial slope bound throughout the superquadratic range. -/
theorem radial_monotonicity_upper_ge_two (p : ℝ) (hp : 2 ≤ p)
    (r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    (r - s) * (r ^ (p - 1) - s ^ (p - 1)) ≤
      (p - 1) * (r + s) ^ (p - 2) * (r - s) ^ 2 := by
  have hordered : ∀ r s : ℝ, 0 ≤ r → 0 ≤ s → s < r →
      (r - s) * (r ^ (p - 1) - s ^ (p - 1)) ≤
        (p - 1) * (r + s) ^ (p - 2) * (r - s) ^ 2 := by
    intro r s hr hs hsr
    have hrpos : 0 < r := hs.trans_lt hsr
    have htan := rpow_superlinear_tangent r s (p - 1) hrpos hs (by linarith)
    have hexp : p - 1 - 1 = p - 2 := by ring
    rw [hexp] at htan
    have hpow := Real.rpow_le_rpow hr (le_add_of_nonneg_right hs) (sub_nonneg.mpr hp)
    have hcoeff := mul_le_mul_of_nonneg_left hpow (by linarith : 0 ≤ p - 1)
    have hscaled := mul_le_mul_of_nonneg_right hcoeff (sub_pos.mpr hsr).le
    have hfirst : r ^ (p - 1) - s ^ (p - 1) ≤
        (p - 1) * (r + s) ^ (p - 2) * (r - s) := by nlinarith [htan, hscaled]
    have hfinal := mul_le_mul_of_nonneg_left hfirst (sub_pos.mpr hsr).le
    calc
      (r - s) * (r ^ (p - 1) - s ^ (p - 1)) ≤
          (r - s) * ((p - 1) * (r + s) ^ (p - 2) * (r - s)) := hfinal
      _ = _ := by ring
  rcases lt_trichotomy r s with hrs | rfl | hsr
  · have h := hordered s r hs hr hrs
    rw [add_comm s r] at h
    nlinarith [h]
  · simp
  · exact hordered r s hr hs hsr

/-- Quantitative monotonicity in the entire singular range, including zero vectors. -/
theorem flux_strong_monotone_le_two (p γ : ℝ) (hp : 1 < p) (hp2 : p ≤ 2)
    (hγ : 0 ≤ γ) (a b : E) :
    γ * ((p - 1) * (‖a‖ + ‖b‖) ^ (p - 2)) * ‖a - b‖ ^ 2 ≤
      ⟪a - b, flux p γ a - flux p γ b⟫_ℝ := by
  let κ : ℝ := (p - 1) * (‖a‖ + ‖b‖) ^ (p - 2)
  have hrad : κ * (‖a‖ - ‖b‖) ^ 2 ≤
      (‖a‖ - ‖b‖) * (‖a‖ ^ (p - 1) - ‖b‖ ^ (p - 1)) :=
    radial_monotonicity_lower_le_two p hp hp2 ‖a‖ ‖b‖ (norm_nonneg a) (norm_nonneg b)
  have hangle0 : 0 ≤ ‖a‖ * ‖b‖ - ⟪a, b⟫_ℝ := sub_nonneg.mpr (real_inner_le_norm a b)
  have hangle : 2 * κ * (‖a‖ * ‖b‖ - ⟪a, b⟫_ℝ) ≤
      (‖a‖ ^ (p - 2) + ‖b‖ ^ (p - 2)) * (‖a‖ * ‖b‖ - ⟪a, b⟫_ℝ) := by
    by_cases ha : a = 0
    · simp only [ha, norm_zero, zero_mul, inner_zero_left, sub_self, mul_zero, le_refl]
    by_cases hb : b = 0
    · simp only [hb, norm_zero, mul_zero, inner_zero_right, sub_self, le_refl]
    have hpa := Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr ha)
      (le_add_of_nonneg_right (norm_nonneg b)) (sub_nonpos.mpr hp2)
    have hpb := Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hb)
      (le_add_of_nonneg_left (norm_nonneg a)) (sub_nonpos.mpr hp2)
    have hκ : κ ≤ (‖a‖ + ‖b‖) ^ (p - 2) := by
      have h := mul_le_mul_of_nonneg_right (by linarith : p - 1 ≤ 1)
        (Real.rpow_nonneg (add_nonneg (norm_nonneg a) (norm_nonneg b)) (p - 2))
      simpa only [one_mul] using h
    have hsum : 2 * κ ≤ ‖a‖ ^ (p - 2) + ‖b‖ ^ (p - 2) := by linarith
    exact mul_le_mul_of_nonneg_right hsum hangle0
  have hbase : κ * ‖a - b‖ ^ 2 ≤
      (‖a‖ - ‖b‖) * (‖a‖ ^ (p - 1) - ‖b‖ ^ (p - 1)) +
        (‖a‖ ^ (p - 2) + ‖b‖ ^ (p - 2)) * (‖a‖ * ‖b‖ - ⟪a, b⟫_ℝ) := by
    calc
      κ * ‖a - b‖ ^ 2 = κ * (‖a‖ - ‖b‖) ^ 2 +
          2 * κ * (‖a‖ * ‖b‖ - ⟪a, b⟫_ℝ) := by rw [norm_sub_sq_real]; ring
      _ ≤ _ := add_le_add hrad hangle
  change γ * κ * ‖a - b‖ ^ 2 ≤ _
  rw [flux_monotonicity_decomposition p γ hp]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hbase hγ

/-- Quantitative upper monotonicity bound for all `p ≥ 2`. -/
theorem flux_monotonicity_upper_ge_two (p γ : ℝ) (hp : 2 ≤ p)
    (hγ : 0 ≤ γ) (a b : E) :
    ⟪a - b, flux p γ a - flux p γ b⟫_ℝ ≤
      γ * ((p - 1) * (‖a‖ + ‖b‖) ^ (p - 2)) * ‖a - b‖ ^ 2 := by
  let κ : ℝ := (p - 1) * (‖a‖ + ‖b‖) ^ (p - 2)
  have hp1 : 1 < p := by linarith
  have hrad : (‖a‖ - ‖b‖) * (‖a‖ ^ (p - 1) - ‖b‖ ^ (p - 1)) ≤
      κ * (‖a‖ - ‖b‖) ^ 2 :=
    radial_monotonicity_upper_ge_two p hp ‖a‖ ‖b‖ (norm_nonneg a) (norm_nonneg b)
  have hangle0 : 0 ≤ ‖a‖ * ‖b‖ - ⟪a, b⟫_ℝ := sub_nonneg.mpr (real_inner_le_norm a b)
  have hpa := Real.rpow_le_rpow (norm_nonneg a)
    (le_add_of_nonneg_right (norm_nonneg b)) (sub_nonneg.mpr hp)
  have hpb := Real.rpow_le_rpow (norm_nonneg b)
    (le_add_of_nonneg_left (norm_nonneg a)) (sub_nonneg.mpr hp)
  have hκ : (‖a‖ + ‖b‖) ^ (p - 2) ≤ κ := by
    have h := mul_le_mul_of_nonneg_right (by linarith : 1 ≤ p - 1)
      (Real.rpow_nonneg (add_nonneg (norm_nonneg a) (norm_nonneg b)) (p - 2))
    simpa only [one_mul] using h
  have hsum : ‖a‖ ^ (p - 2) + ‖b‖ ^ (p - 2) ≤ 2 * κ := by linarith
  have hangle := mul_le_mul_of_nonneg_right hsum hangle0
  have hbase :
      (‖a‖ - ‖b‖) * (‖a‖ ^ (p - 1) - ‖b‖ ^ (p - 1)) +
        (‖a‖ ^ (p - 2) + ‖b‖ ^ (p - 2)) * (‖a‖ * ‖b‖ - ⟪a, b⟫_ℝ) ≤
      κ * ‖a - b‖ ^ 2 := by
    calc
      _ ≤ κ * (‖a‖ - ‖b‖) ^ 2 + 2 * κ * (‖a‖ * ‖b‖ - ⟪a, b⟫_ℝ) :=
        add_le_add hrad hangle
      _ = κ * ‖a - b‖ ^ 2 := by rw [norm_sub_sq_real]; ring
  change _ ≤ γ * κ * ‖a - b‖ ^ 2
  rw [flux_monotonicity_decomposition p γ hp1]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hbase hγ

/-- The exact remainder along an affine vector path. -/
noncomputable def remainderLine (p γ : ℝ) (a d : E) (t : ℝ) : ℝ :=
  energyDensity p γ (a + t • d) - energyDensity p γ a - t * ⟪d, flux p γ a⟫_ℝ

theorem remainderLine_eq_gap (p γ : ℝ) (a d : E) (t : ℝ) :
    remainderLine p γ a d t = bregmanGap p γ (a + t • d) a := by
  simp only [remainderLine, bregmanGap, add_sub_cancel_left, real_inner_smul_left]

theorem remainderLine_nonneg (p γ : ℝ) (hp : 1 < p) (hγ : 0 < γ) (a d : E) (t : ℝ) :
    0 ≤ remainderLine p γ a d t := by
  rw [remainderLine_eq_gap]
  exact bregmanGap_nonneg p γ hp hγ _ _

theorem remainderLine_zero (p γ : ℝ) (a d : E) : remainderLine p γ a d 0 = 0 := by
  simp only [remainderLine, zero_smul, add_zero, sub_self, zero_mul]

theorem remainderLine_one (p γ : ℝ) (b a : E) :
    remainderLine p γ a (b - a) 1 = bregmanGap p γ b a := by
  have h : a + (1 : ℝ) • (b - a) = b := by
    rw [one_smul, ← add_sub_assoc, add_comm a b, add_sub_cancel_right]
  rw [remainderLine_eq_gap, h]

/-- Exact scalar mean value formula, including paths through zero. -/
theorem remainderLine_mean_value (p γ : ℝ) (hp : 1 < p) (a d : E)
    (s t : ℝ) (hst : s < t) :
    ∃ c ∈ Set.Ioo s t,
      remainderLine p γ a d t - remainderLine p γ a d s =
        (t - s) * ⟪d, flux p γ (a + c • d) - flux p γ a⟫_ℝ := by
  let g : ℝ → ℝ := remainderLine p γ a d
  let g' : ℝ → ℝ := fun q => ⟪d, flux p γ (a + q • d) - flux p γ a⟫_ℝ
  have hg (q : ℝ) : HasDerivAt g (g' q) q := hasDerivAt_remainder_line p γ hp a d q
  have hgd : Differentiable ℝ g := fun q => (hg q).differentiableAt
  obtain ⟨c, hc, hvalue⟩ := exists_hasDerivAt_eq_slope g g' hst
    hgd.continuous.continuousOn (fun q _ => hg q)
  refine ⟨c, hc, ?_⟩
  have heq := (eq_div_iff (sub_ne_zero.mpr hst.ne')).mp hvalue
  calc
    _ = g' c * (t - s) := heq.symm
    _ = _ := mul_comm _ _

/-- Lower norm-sum bound along the whole closed segment. -/
theorem path_norm_sum_lower (a b : E) (t : ℝ) (ht1 : t ≤ 1) :
    t * (‖a‖ + ‖b‖) ≤ ‖a‖ + ‖a + t • (b - a)‖ := by
  have hdiff : b - (a + t • (b - a)) = (1 - t) • (b - a) := by
    rw [sub_add_eq_sub_sub, sub_smul, one_smul]
  have hrev := norm_sub_norm_le b (a + t • (b - a))
  rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht1)] at hrev
  have hscale := mul_le_mul_of_nonneg_left (norm_sub_le b a) (sub_nonneg.mpr ht1)
  nlinarith

/-- Upper norm-sum bound along the segment, including zero endpoints. -/
theorem path_norm_sum_upper (a b : E) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ‖a‖ + ‖a + t • (b - a)‖ ≤ 2 * (‖a‖ + ‖b‖) := by
  have hpath : a + t • (b - a) = (1 - t) • a + t • b := by
    rw [sub_smul, one_smul, sub_add_eq_add_sub, add_sub_assoc, ← smul_sub]
  have htri := norm_add_le ((1 - t) • a) (t • b)
  rw [← hpath] at htri
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht1),
    abs_of_nonneg ht0] at htri
  have hleft := mul_le_mul_of_nonneg_right (show 1 - t ≤ (1 : ℝ) by linarith) (norm_nonneg a)
  have hright := mul_le_mul_of_nonneg_right ht1 (norm_nonneg b)
  nlinarith [norm_nonneg b]

/-- Upper norm-sum bound in terms of the base point and increment. -/
theorem path_norm_sum_upper_add (a b : E) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ‖a‖ + ‖a + t • (b - a)‖ ≤ 2 * (‖a‖ + ‖b - a‖) := by
  have htri := norm_add_le a (t • (b - a))
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0] at htri
  have hscale := mul_le_mul_of_nonneg_right ht1 (norm_nonneg (b - a))
  nlinarith [norm_nonneg (b - a)]

/-- Cancellation of a positive affine parameter in an upper pairing estimate. -/
theorem pairing_upper_of_scaled (d e : E) (t K : ℝ) (ht : 0 < t)
    (h : ⟪t • d, e⟫_ℝ ≤ K * ‖t • d‖ ^ 2) :
    ⟪d, e⟫_ℝ ≤ K * t * ‖d‖ ^ 2 := by
  simp only [real_inner_smul_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.le] at h
  apply (mul_le_mul_iff_left₀ ht).mp
  nlinarith [h]

/-- Cancellation of a positive affine parameter in a lower pairing estimate. -/
theorem pairing_lower_of_scaled (d e : E) (t K : ℝ) (ht : 0 < t)
    (h : K * ‖t • d‖ ^ 2 ≤ ⟪t • d, e⟫_ℝ) :
    K * t * ‖d‖ ^ 2 ≤ ⟪d, e⟫_ℝ := by
  simp only [real_inner_smul_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.le] at h
  apply (mul_le_mul_iff_left₀ ht).mp
  nlinarith [h]

/-- A nonsharp, explicit real-power bound for a sum of nonnegative scalars. -/
theorem add_rpow_le_two_mul (r s q : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) (hq : 0 ≤ q) :
    (r + s) ^ q ≤ (2 : ℝ) ^ q * (r ^ q + s ^ q) := by
  rcases le_total r s with hrs | hsr
  · have hpow := Real.rpow_le_rpow (add_nonneg hr hs) (by linarith : r + s ≤ 2 * s) hq
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hs] at hpow
    exact hpow.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (Real.rpow_nonneg hr q)) (Real.rpow_nonneg (by norm_num) q))
  · have hpow := Real.rpow_le_rpow (add_nonneg hr hs) (by linarith : r + s ≤ 2 * r) hq
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hr] at hpow
    exact hpow.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (Real.rpow_nonneg hs q)) (Real.rpow_nonneg (by norm_num) q))

/-- The power identity needed to recover the `‖d‖^p` term, also at `d=0`. -/
theorem norm_rpow_sub_two_mul_sq {F : Type*} [NormedAddCommGroup F]
    (p : ℝ) (hp : 1 < p) (d : F) :
    ‖d‖ ^ (p - 2) * ‖d‖ ^ 2 = ‖d‖ ^ p := by
  calc
    ‖d‖ ^ (p - 2) * ‖d‖ ^ 2 = (‖d‖ ^ (p - 2) * ‖d‖) * ‖d‖ := by ring
    _ = ‖d‖ ^ (p - 1) * ‖d‖ := by rw [norm_rpow_sub_two_mul_norm p hp]
    _ = ‖d‖ ^ p := by
      have hne : p - 1 + 1 ≠ 0 := by linarith
      have heq : p - 1 + 1 = p := by ring
      simpa only [heq] using (Real.rpow_add_one' (norm_nonneg d) hne).symm

/-- The degenerate-range upper estimate with an explicit positive constant.
It also holds at `p=2` and allows either vector to vanish. -/
theorem bregman_upper_ge_two (p : ℝ) (hp : 2 ≤ p) (b a : E) :
    bregman p b a ≤ ((p - 1) * ((2 : ℝ) ^ (p - 2)) ^ 2) *
      (‖a‖ ^ (p - 2) * ‖b - a‖ ^ 2 + ‖b - a‖ ^ p) := by
  have hp1 : 1 < p := by linarith
  have hq : 0 ≤ p - 2 := sub_nonneg.mpr hp
  have hcoef : 0 ≤ p - 1 := by linarith
  obtain ⟨c, hc, hvalue⟩ := remainderLine_mean_value p 1 hp1 a (b - a) 0 1 zero_lt_one
  have hvalue' : bregman p b a =
      ⟪b - a, flux p 1 (a + c • (b - a)) - flux p 1 a⟫_ℝ := by
    simpa only [remainderLine_one, remainderLine_zero, sub_zero, one_mul, bregman] using hvalue
  have hQ := flux_monotonicity_upper_ge_two p 1 hp (by norm_num) (a + c • (b - a)) a
  simp only [one_mul, add_sub_cancel_left] at hQ
  have hpair := pairing_upper_of_scaled (b - a)
    (flux p 1 (a + c • (b - a)) - flux p 1 a) c
    ((p - 1) * (‖a + c • (b - a)‖ + ‖a‖) ^ (p - 2)) hc.1 hQ
  rw [add_comm ‖a + c • (b - a)‖ ‖a‖] at hpair
  have hupper := path_norm_sum_upper_add a b c hc.1.le hc.2.le
  have hpow : (‖a‖ + ‖a + c • (b - a)‖) ^ (p - 2) ≤
      (2 : ℝ) ^ (p - 2) * (‖a‖ + ‖b - a‖) ^ (p - 2) := by
    calc
      _ ≤ (2 * (‖a‖ + ‖b - a‖)) ^ (p - 2) :=
        Real.rpow_le_rpow (add_nonneg (norm_nonneg a) (norm_nonneg _)) hupper hq
      _ = _ := Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2)
        (add_nonneg (norm_nonneg a) (norm_nonneg _))
  have hfactor : 0 ≤ (p - 1) * c * ‖b - a‖ ^ 2 :=
    mul_nonneg (mul_nonneg hcoef hc.1.le) (sq_nonneg _)
  have hscaled := mul_le_mul_of_nonneg_right hpow hfactor
  have hfirst : ⟪b - a, flux p 1 (a + c • (b - a)) - flux p 1 a⟫_ℝ ≤
      (p - 1) * ((2 : ℝ) ^ (p - 2) * (‖a‖ + ‖b - a‖) ^ (p - 2)) * c * ‖b - a‖ ^ 2 := by
    nlinarith [hpair, hscaled]
  have hκnonneg : 0 ≤
      (p - 1) * ((2 : ℝ) ^ (p - 2) * (‖a‖ + ‖b - a‖) ^ (p - 2)) :=
    mul_nonneg hcoef (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
      (Real.rpow_nonneg (add_nonneg (norm_nonneg a) (norm_nonneg _)) _))
  have hcprod := mul_le_mul_of_nonneg_left hc.2.le hκnonneg
  have hcscaled := mul_le_mul_of_nonneg_right hcprod (sq_nonneg ‖b - a‖)
  simp only [mul_one] at hcscaled
  have hstep := hfirst.trans hcscaled
  have hsum := add_rpow_le_two_mul ‖a‖ ‖b - a‖ (p - 2) (norm_nonneg a) (norm_nonneg _) hq
  have hfactor' : 0 ≤ (p - 1) * (2 : ℝ) ^ (p - 2) * ‖b - a‖ ^ 2 :=
    mul_nonneg (mul_nonneg hcoef (Real.rpow_nonneg (by norm_num) _)) (sq_nonneg _)
  have hsumScaled := mul_le_mul_of_nonneg_right hsum hfactor'
  calc
    bregman p b a = ⟪b - a, flux p 1 (a + c • (b - a)) - flux p 1 a⟫_ℝ := hvalue'
    _ ≤ (p - 1) * ((2 : ℝ) ^ (p - 2) * (‖a‖ + ‖b - a‖) ^ (p - 2)) * ‖b - a‖ ^ 2 := hstep
    _ = (‖a‖ + ‖b - a‖) ^ (p - 2) * ((p - 1) * (2 : ℝ) ^ (p - 2) * ‖b - a‖ ^ 2) := by ring
    _ ≤ ((2 : ℝ) ^ (p - 2) * (‖a‖ ^ (p - 2) + ‖b - a‖ ^ (p - 2))) *
        ((p - 1) * (2 : ℝ) ^ (p - 2) * ‖b - a‖ ^ 2) := hsumScaled
    _ = ((p - 1) * ((2 : ℝ) ^ (p - 2)) ^ 2) *
        (‖a‖ ^ (p - 2) * ‖b - a‖ ^ 2 + ‖b - a‖ ^ p) := by
      rw [← norm_rpow_sub_two_mul_sq p hp1 (b - a)]
      ring

/-- Source equation `eq:convexity-upper-degenerate`, with the complete domain
and an explicit constant depending only on the exponent. -/
theorem bregman_upper_degenerate (p : ℝ) (hp : 2 < p) (a d : E) :
    bregman p (a + d) a ≤ ((p - 1) * ((2 : ℝ) ^ (p - 2)) ^ 2) *
      (‖a‖ ^ (p - 2) * ‖d‖ ^ 2 + ‖d‖ ^ p) := by
  simpa only [add_sub_cancel_left] using bregman_upper_ge_two p hp.le (a + d) a

/-- A mean-value lower bound using the second half of a segment. -/
theorem bregman_lower_of_line_pairing (p : ℝ) (hp : 1 < p) (b a : E) (L : ℝ)
    (hL : ∀ c ∈ Set.Ioo (1 / 2 : ℝ) 1,
      L ≤ ⟪b - a, flux p 1 (a + c • (b - a)) - flux p 1 a⟫_ℝ) :
    L / 2 ≤ bregman p b a := by
  obtain ⟨c, hc, hvalue⟩ := remainderLine_mean_value p 1 hp a (b - a) (1 / 2) 1 (by norm_num)
  have hhalf := remainderLine_nonneg p 1 hp zero_lt_one a (b - a) (1 / 2)
  have hpair := hL c hc
  have hvalue' : bregman p b a - remainderLine p 1 a (b - a) (1 / 2) =
      (1 - 1 / 2) * ⟪b - a, flux p 1 (a + c • (b - a)) - flux p 1 a⟫_ℝ := by
    simpa only [remainderLine_one, bregman] using hvalue
  nlinarith [hvalue', hhalf, hpair]

/-- A uniform first-variation lower bound on the second half of the segment
in the superquadratic range. -/
theorem line_pairing_lower_ge_two (p : ℝ) (hp : 2 ≤ p) (b a : E)
    (c : ℝ) (hcHalf : (1 / 2 : ℝ) ≤ c) (hcOne : c ≤ 1) :
    (1 / (4 * ((2 : ℝ) ^ (p - 2)) ^ 2)) * (‖a‖ + ‖b‖) ^ (p - 2) * ‖b - a‖ ^ 2 ≤
      ⟪b - a, flux p 1 (a + c • (b - a)) - flux p 1 a⟫_ℝ := by
  let B : ℝ := (2 : ℝ) ^ (p - 2)
  have hBpos : 0 < B := Real.rpow_pos_of_pos (by norm_num) _
  have hc0 : 0 < c := by linarith
  have hQ := flux_strong_monotone_ge_two p 1 hp (by norm_num) (a + c • (b - a)) a
  simp only [add_sub_cancel_left] at hQ
  have hpair := pairing_lower_of_scaled (b - a)
    (flux p 1 (a + c • (b - a)) - flux p 1 a) c
    ((1 / (2 * B)) * (‖a + c • (b - a)‖ + ‖a‖) ^ (p - 2)) hc0 hQ
  rw [add_comm ‖a + c • (b - a)‖ ‖a‖] at hpair
  have hRhalf : (‖a‖ + ‖b‖) / 2 ≤ ‖a‖ + ‖a + c • (b - a)‖ := by
    have hs := mul_le_mul_of_nonneg_right hcHalf (add_nonneg (norm_nonneg a) (norm_nonneg b))
    have hl := path_norm_sum_lower a b c hcOne
    nlinarith
  have hpow := Real.rpow_le_rpow (by positivity : 0 ≤ (‖a‖ + ‖b‖) / 2)
    hRhalf (sub_nonneg.mpr hp)
  rw [Real.div_rpow (add_nonneg (norm_nonneg a) (norm_nonneg b)) (by norm_num) (p - 2)] at hpow
  change (‖a‖ + ‖b‖) ^ (p - 2) / B ≤ (‖a‖ + ‖a + c • (b - a)‖) ^ (p - 2) at hpow
  have hhalfprod := mul_le_mul hpow hcHalf (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (Real.rpow_nonneg (add_nonneg (norm_nonneg a) (norm_nonneg _)) (p - 2))
  have hconst : 0 ≤ 1 / (2 * B) := (one_div_pos.mpr (mul_pos (by norm_num) hBpos)).le
  have hscaled := mul_le_mul_of_nonneg_right hhalfprod (mul_nonneg hconst (sq_nonneg ‖b - a‖))
  change (1 / (4 * B ^ 2)) * (‖a‖ + ‖b‖) ^ (p - 2) * ‖b - a‖ ^ 2 ≤ _
  calc
    _ = ((‖a‖ + ‖b‖) ^ (p - 2) / B * (1 / 2)) * ((1 / (2 * B)) * ‖b - a‖ ^ 2) := by
      field_simp [ne_of_gt hBpos]
      ring
    _ ≤ ((‖a‖ + ‖a + c • (b - a)‖) ^ (p - 2) * c) *
        ((1 / (2 * B)) * ‖b - a‖ ^ 2) := hscaled
    _ = ((1 / (2 * B)) * (‖a‖ + ‖a + c • (b - a)‖) ^ (p - 2)) * c * ‖b - a‖ ^ 2 := by ring
    _ ≤ _ := hpair

/-- Source lower convexity estimate for every `p ≥ 2`, with a fully explicit
constant depending only on the exponent. -/
theorem bregman_lower_ge_two (p : ℝ) (hp : 2 ≤ p) (b a : E) :
    (1 / (8 * ((2 : ℝ) ^ (p - 2)) ^ 2)) * (‖a‖ + ‖b‖) ^ (p - 2) * ‖b - a‖ ^ 2 ≤
      bregman p b a := by
  have hp1 : 1 < p := by linarith
  have hmain := bregman_lower_of_line_pairing p hp1 b a
    ((1 / (4 * ((2 : ℝ) ^ (p - 2)) ^ 2)) * (‖a‖ + ‖b‖) ^ (p - 2) * ‖b - a‖ ^ 2)
    (fun c hc => line_pairing_lower_ge_two p hp b a c hc.1.le hc.2.le)
  have htwopow : (2 : ℝ) ^ (p - 2) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos (by norm_num) _)
  calc
    _ = ((1 / (4 * ((2 : ℝ) ^ (p - 2)) ^ 2)) *
        (‖a‖ + ‖b‖) ^ (p - 2) * ‖b - a‖ ^ 2) / 2 := by
      field_simp [htwopow]
      ring
    _ ≤ _ := hmain

/-- A uniform first-variation lower bound on the second half of a segment
in the singular range. The norm sum is assumed positive only in this helper. -/
theorem line_pairing_lower_le_two (p : ℝ) (hp : 1 < p) (hp2 : p ≤ 2) (b a : E)
    (c : ℝ) (hcHalf : (1 / 2 : ℝ) ≤ c) (hcOne : c ≤ 1) (hR : 0 < ‖a‖ + ‖b‖) :
    ((p - 1) * (2 : ℝ) ^ (p - 2) / 2) * (‖a‖ + ‖b‖) ^ (p - 2) * ‖b - a‖ ^ 2 ≤
      ⟪b - a, flux p 1 (a + c • (b - a)) - flux p 1 a⟫_ℝ := by
  have hc0 : 0 < c := by linarith
  have hQ := flux_strong_monotone_le_two p 1 hp hp2 (by norm_num) (a + c • (b - a)) a
  simp only [one_mul, add_sub_cancel_left] at hQ
  have hpair := pairing_lower_of_scaled (b - a)
    (flux p 1 (a + c • (b - a)) - flux p 1 a) c
    ((p - 1) * (‖a + c • (b - a)‖ + ‖a‖) ^ (p - 2)) hc0 hQ
  rw [add_comm ‖a + c • (b - a)‖ ‖a‖] at hpair
  have hlower := path_norm_sum_lower a b c hcOne
  have hRtpos : 0 < ‖a‖ + ‖a + c • (b - a)‖ :=
    lt_of_lt_of_le (mul_pos hc0 hR) hlower
  have hupper := path_norm_sum_upper a b c hc0.le hcOne
  have hpow := Real.rpow_le_rpow_of_nonpos hRtpos hupper (sub_nonpos.mpr hp2)
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2)
    (add_nonneg (norm_nonneg a) (norm_nonneg b))] at hpow
  have hhalfprod := mul_le_mul hpow hcHalf (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (Real.rpow_nonneg (add_nonneg (norm_nonneg a) (norm_nonneg _)) (p - 2))
  have hfactor : 0 ≤ (p - 1) * ‖b - a‖ ^ 2 :=
    mul_nonneg (sub_pos.mpr hp).le (sq_nonneg _)
  have hscaled := mul_le_mul_of_nonneg_right hhalfprod hfactor
  calc
    _ = ((2 : ℝ) ^ (p - 2) * (‖a‖ + ‖b‖) ^ (p - 2) * (1 / 2)) *
        ((p - 1) * ‖b - a‖ ^ 2) := by ring
    _ ≤ ((‖a‖ + ‖a + c • (b - a)‖) ^ (p - 2) * c) *
        ((p - 1) * ‖b - a‖ ^ 2) := hscaled
    _ = (p - 1) * (‖a‖ + ‖a + c • (b - a)‖) ^ (p - 2) * c * ‖b - a‖ ^ 2 := by ring
    _ ≤ _ := hpair

/-- Source lower convexity estimate throughout `1<p≤2`, including both zero
vectors and with no omitted critical-point hypothesis. -/
theorem bregman_lower_le_two (p : ℝ) (hp : 1 < p) (hp2 : p ≤ 2) (b a : E) :
    ((p - 1) * (2 : ℝ) ^ (p - 2) / 4) * (‖a‖ + ‖b‖) ^ (p - 2) * ‖b - a‖ ^ 2 ≤
      bregman p b a := by
  by_cases hR : ‖a‖ + ‖b‖ = 0
  · have ha0 : a = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg a, norm_nonneg b])
    have hb0 : b = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg a, norm_nonneg b])
    subst a
    subst b
    simp [bregman, bregmanGap]
  · have hRnonneg : 0 ≤ ‖a‖ + ‖b‖ := add_nonneg (norm_nonneg a) (norm_nonneg b)
    have hRpos : 0 < ‖a‖ + ‖b‖ := by
      exact lt_of_le_of_ne hRnonneg (by intro h; apply hR; linarith)
    have hmain := bregman_lower_of_line_pairing p hp b a
      (((p - 1) * (2 : ℝ) ^ (p - 2) / 2) * (‖a‖ + ‖b‖) ^ (p - 2) * ‖b - a‖ ^ 2)
      (fun c hc => line_pairing_lower_le_two p hp hp2 b a c hc.1.le hc.2.le hRpos)
    calc
      _ = ((((p - 1) * (2 : ℝ) ^ (p - 2) / 2) *
          (‖a‖ + ‖b‖) ^ (p - 2) * ‖b - a‖ ^ 2)) / 2 := by ring
      _ ≤ _ := hmain

/-- One explicit dimension-independent lower constant for the manuscript's
convexity estimate. It is not claimed to be optimal. -/
noncomputable def lowerBregmanConstant (p : ℝ) : ℝ :=
  if p ≤ 2 then (p - 1) * (2 : ℝ) ^ (p - 2) / 4
  else 1 / (8 * ((2 : ℝ) ^ (p - 2)) ^ 2)

/-- One explicit dimension-independent upper constant, in the two exponent
ranges used in the manuscript. -/
noncomputable def upperBregmanConstant (p : ℝ) : ℝ :=
  if p ≤ 2 then 1 / 2 else (p - 1) * ((2 : ℝ) ^ (p - 2)) ^ 2

theorem lowerBregmanConstant_pos (p : ℝ) (hp : 1 < p) :
    0 < lowerBregmanConstant p := by
  have hpow : 0 < (2 : ℝ) ^ (p - 2) := Real.rpow_pos_of_pos (by norm_num) _
  unfold lowerBregmanConstant
  split_ifs <;> positivity

theorem upperBregmanConstant_pos (p : ℝ) (hp : 1 < p) :
    0 < upperBregmanConstant p := by
  have hpow : 0 < (2 : ℝ) ^ (p - 2) := Real.rpow_pos_of_pos (by norm_num) _
  unfold upperBregmanConstant
  split_ifs <;> positivity

/-- Source equation `eq:convexity-lower` on its complete intended domain,
including `a=b=0`, with an explicit positive constant for every real `p>1`. -/
theorem bregman_lower (p : ℝ) (hp : 1 < p) (b a : E) :
    lowerBregmanConstant p * (‖a‖ + ‖b‖) ^ (p - 2) * ‖b - a‖ ^ 2 ≤
      bregman p b a := by
  by_cases hp2 : p ≤ 2
  · simpa only [lowerBregmanConstant, ite_eq_left hp2] using bregman_lower_le_two p hp hp2 b a
  · simpa only [lowerBregmanConstant, ite_eq_right hp2] using
      bregman_lower_ge_two p (le_of_not_ge hp2) b a

/-- Source equation `eq:convexity-upper-singular`: the reference vector is
nonzero, and the perturbation is arbitrary, including the critical endpoint. -/
theorem bregman_upper_singular (p : ℝ) (hp : 1 < p) (hp2 : p < 2) (a d : E)
    (ha : a ≠ 0) :
    bregman p (a + d) a ≤ upperBregmanConstant p * ‖a‖ ^ (p - 2) * ‖d‖ ^ 2 := by
  simpa only [upperBregmanConstant, ite_eq_left hp2.le, add_sub_cancel_left] using
    bregman_upper_le_two p hp hp2.le (a + d) a ha

/-- The manuscript's three Bregman estimates with the same exponent-dependent
constants. The proof includes all real exponents and all zero-vector cases
in their stated domains. -/
theorem bregman_estimates (p : ℝ) (hp : 1 < p) :
    0 < lowerBregmanConstant p ∧ 0 < upperBregmanConstant p ∧
    (∀ a b : E, lowerBregmanConstant p * (‖a‖ + ‖b‖) ^ (p - 2) * ‖b - a‖ ^ 2 ≤
      bregman p b a) ∧
    (2 < p → ∀ a d : E, bregman p (a + d) a ≤ upperBregmanConstant p *
      (‖a‖ ^ (p - 2) * ‖d‖ ^ 2 + ‖d‖ ^ p)) ∧
    (p < 2 → ∀ a d : E, a ≠ 0 → bregman p (a + d) a ≤
      upperBregmanConstant p * ‖a‖ ^ (p - 2) * ‖d‖ ^ 2) := by
  refine ⟨lowerBregmanConstant_pos p hp, upperBregmanConstant_pos p hp,
    fun a b => bregman_lower p hp b a, ?_, ?_⟩
  · intro hp2 a d
    simpa only [upperBregmanConstant, ite_eq_right (not_le.mpr hp2)] using
      bregman_upper_degenerate p hp2 a d
  · exact fun hp2 a d ha => bregman_upper_singular p hp hp2 a d ha

end WeightedCalderon
