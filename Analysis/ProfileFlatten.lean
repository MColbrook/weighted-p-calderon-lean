module

public import ProfileCell

/-!
# Actual smooth flattening coordinates of the Wolff wave

Source Section 3.4: φ=log R, ψ=−χ/√(p−1), their explicit inverse,
periods, averaged scale and uniform displacement bounds. These are actual
functions built from the constructed wave, not assumed coordinate data.
-/

@[expose] public section

namespace WeightedCalderon.Profile

open scoped ContDiff

noncomputable section

def kappa (p : ℝ) : ℝ := Real.sqrt (p - 1)

theorem kappa_pos (p : ℝ) (hp : 1 < p) : 0 < kappa p :=
  Real.sqrt_pos.mpr (sub_pos.mpr hp)

theorem kappa_sq (p : ℝ) (hp : 1 < p) : kappa p ^ 2 = p - 1 :=
  Real.sq_sqrt (sub_pos.mpr hp).le

def flattenShift (p : ℝ) (hp : 1 < p) (s : ℝ) : ℝ := Real.log (phaseRadius p hp s)

def flattenPhase (p : ℝ) (hp : 1 < p) (s : ℝ) : ℝ := -(chi p hp s) / kappa p

def flattenInverse (p t : ℝ) : ℝ := phase p (-(kappa p) * t)

def flattenScale (p : ℝ) : ℝ := 2 * kappa p / p

theorem flattenShift_contDiff (p : ℝ) (hp : 1 < p) : ContDiff ℝ ∞ (flattenShift p hp) :=
  (phaseRadius_contDiff p hp).log (fun s => (phaseRadius_pos p hp s).ne')

theorem flattenPhase_contDiff (p : ℝ) (hp : 1 < p) : ContDiff ℝ ∞ (flattenPhase p hp) :=
  (chi_contDiff p hp).neg.div_const _

theorem flattenInverse_contDiff (p : ℝ) : ContDiff ℝ ∞ (flattenInverse p) := by
  exact (phase_contDiff p).comp (contDiff_const.mul contDiff_id)

@[simp] theorem flattenPhase_inverse (p : ℝ) (hp : 1 < p) (t : ℝ) :
    flattenPhase p hp (flattenInverse p t) = t := by
  unfold flattenPhase flattenInverse
  rw [chi_phase]
  field_simp [(kappa_pos p hp).ne']

@[simp] theorem flattenInverse_phase (p : ℝ) (hp : 1 < p) (s : ℝ) :
    flattenInverse p (flattenPhase p hp s) = s := by
  unfold flattenPhase flattenInverse
  have heq : -(kappa p) * (-(chi p hp s) / kappa p) = chi p hp s := by
    field_simp [(kappa_pos p hp).ne']
  rw [heq, phase_chi]

theorem flattenShift_hasDerivAt (p : ℝ) (hp : 1 < p) (s : ℝ) :
    HasDerivAt (flattenShift p hp) (-(cellB12 p hp s / cellB22 p hp s)) s := by
  apply (log_phaseRadius_hasDerivAt p hp s).congr_deriv
  rw [cellB12_div_cellB22]
  ring

theorem flattenPhase_hasDerivAt (p : ℝ) (hp : 1 < p) (s : ℝ) :
    HasDerivAt (flattenPhase p hp)
      (kappa p * phaseRadius p hp s ^ 2 / waveD p hp s) s := by
  apply ((chi_hasDerivAt_waveD p hp s).neg.div_const (kappa p)).congr_deriv
  rw [← kappa_sq p hp]
  field_simp [(kappa_pos p hp).ne', (waveD_pos p hp s).ne']

theorem flattenPhase_deriv_pos (p : ℝ) (hp : 1 < p) (s : ℝ) :
    0 < deriv (flattenPhase p hp) s := by
  rw [(flattenPhase_hasDerivAt p hp s).deriv]
  exact div_pos (mul_pos (kappa_pos p hp) (sq_pos_of_pos (phaseRadius_pos p hp s)))
    (waveD_pos p hp s)

theorem flattenShift_periodic (p : ℝ) (hp : 1 < p) :
    Function.Periodic (flattenShift p hp) (profilePeriod p) := by
  intro s
  unfold flattenShift
  rw [phaseRadius_periodic p hp s]

theorem flattenPhase_period_shift (p : ℝ) (hp : 1 < p) (s : ℝ) :
    flattenPhase p hp (s + profilePeriod p) = flattenPhase p hp s + 2 * Real.pi / kappa p := by
  unfold flattenPhase
  rw [chi_add_period]
  ring

theorem flattenScale_pos (p : ℝ) (hp : 1 < p) : 0 < flattenScale p :=
  div_pos (mul_pos (by norm_num) (kappa_pos p hp)) (lt_trans zero_lt_one hp)

theorem flattenScale_period (p : ℝ) (hp : 1 < p) :
    flattenScale p * profilePeriod p = 2 * Real.pi / kappa p := by
  unfold flattenScale profilePeriod
  rw [← kappa_sq p hp]
  field_simp [(kappa_pos p hp).ne', (lt_trans zero_lt_one hp).ne']

theorem flattenPhase_averaged_periodic (p : ℝ) (hp : 1 < p) :
    Function.Periodic (fun s => flattenPhase p hp s - flattenScale p * s) (profilePeriod p) := by
  intro s
  dsimp only
  rw [flattenPhase_period_shift p hp s, mul_add, flattenScale_period p hp]
  ring

theorem flattenShift_eq (p : ℝ) (hp : 1 < p) (s : ℝ) :
    flattenShift p hp s = (p - 2) / (2 * (p - 1)) * Real.sin (chi p hp s) ^ 2 := by
  simp only [flattenShift, phaseRadius, radius, Real.log_exp]

theorem flattenShift_abs_le (p : ℝ) (hp : 1 < p) (s : ℝ) :
    |flattenShift p hp s| ≤ |(p - 2) / (2 * (p - 1))| := by
  rw [flattenShift_eq, abs_mul, abs_of_nonneg (sq_nonneg (Real.sin (chi p hp s)))]
  have hs : Real.sin (chi p hp s) ^ 2 ≤ 1 := by
    nlinarith [Real.sin_sq_add_cos_sq (chi p hp s), sq_nonneg (Real.cos (chi p hp s))]
  exact mul_le_of_le_one_right (abs_nonneg _) hs

theorem flattenPhase_deviation (p : ℝ) (hp : 1 < p) (s : ℝ) :
    flattenPhase p hp s - flattenScale p * s =
      -((p - 2) / (2 * p * kappa p)) * Real.sin (2 * chi p hp s) := by
  calc
    _ = -(chi p hp s) / kappa p - flattenScale p * phase p (chi p hp s) := by
      rw [phase_chi]
      rfl
    _ = _ := by
      unfold flattenScale phase
      rw [← kappa_sq p hp]
      field_simp [(kappa_pos p hp).ne', (lt_trans zero_lt_one hp).ne']
      ring

theorem flattenPhase_deviation_abs_le (p : ℝ) (hp : 1 < p) (s : ℝ) :
    |flattenPhase p hp s - flattenScale p * s| ≤ |(p - 2) / (2 * p * kappa p)| := by
  rw [flattenPhase_deviation, abs_mul, abs_neg]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)

def profileFlatten (p : ℝ) (hp : 1 < p) (h : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (x.1 + h * flattenShift p hp (x.2 / h), h * flattenPhase p hp (x.2 / h))

def profileFlattenInverse (p : ℝ) (hp : 1 < p) (h : ℝ) (y : ℝ × ℝ) : ℝ × ℝ :=
  (y.1 - h * flattenShift p hp (flattenInverse p (y.2 / h)),
    h * flattenInverse p (y.2 / h))

theorem profileFlatten_contDiff (p : ℝ) (hp : 1 < p) (h : ℝ) :
    ContDiff ℝ ∞ (profileFlatten p hp h) := by
  have hφ := flattenShift_contDiff p hp
  have hψ := flattenPhase_contDiff p hp
  unfold profileFlatten
  fun_prop

theorem profileFlattenInverse_contDiff (p : ℝ) (hp : 1 < p) (h : ℝ) :
    ContDiff ℝ ∞ (profileFlattenInverse p hp h) := by
  have hφ := flattenShift_contDiff p hp
  have hσ := flattenInverse_contDiff p
  unfold profileFlattenInverse
  fun_prop

theorem profileFlatten_left_inverse (p : ℝ) (hp : 1 < p) (h : ℝ) (hh : h ≠ 0) :
    Function.LeftInverse (profileFlattenInverse p hp h) (profileFlatten p hp h) := by
  intro x
  ext <;> simp [profileFlatten, profileFlattenInverse, mul_div_cancel_left₀ _ hh,
    flattenInverse_phase]
  field_simp [hh]

theorem profileFlatten_right_inverse (p : ℝ) (hp : 1 < p) (h : ℝ) (hh : h ≠ 0) :
    Function.RightInverse (profileFlattenInverse p hp h) (profileFlatten p hp h) := by
  intro y
  ext <;> simp [profileFlatten, profileFlattenInverse, mul_div_cancel_left₀ _ hh,
    flattenPhase_inverse]
  field_simp [hh]

/-- A constructed global homeomorphism with both directions genuinely C∞. -/
def profileFlattenHomeomorph (p : ℝ) (hp : 1 < p) (h : ℝ) (hh : h ≠ 0) :
    (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun := profileFlatten p hp h
  invFun := profileFlattenInverse p hp h
  left_inv := profileFlatten_left_inverse p hp h hh
  right_inv := profileFlatten_right_inverse p hp h hh
  continuous_toFun := (profileFlatten_contDiff p hp h).continuous
  continuous_invFun := (profileFlattenInverse_contDiff p hp h).continuous

end

end WeightedCalderon.Profile
