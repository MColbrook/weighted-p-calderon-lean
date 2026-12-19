module

public import FlattenMatrix
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Uniform bilipschitz estimates for the actual flattening diffeomorphism

All constants depend only on p, not on the wavelength h. The proof uses
the actual derivatives of φ, ψ and the explicit inverse σ, followed by
Mathlib's mean-value estimate. No coordinate estimate is assumed.
-/

@[expose] public section

namespace WeightedCalderon.Profile

open scoped ContDiff

noncomputable section

def flattenShiftLip (p : ℝ) (hp : 1 < p) : NNReal :=
  ⟨|p - 2| / min 1 (p - 1), div_nonneg (abs_nonneg _) (le_of_lt (lt_min zero_lt_one (sub_pos.mpr hp)))⟩

def flattenPhaseLip (p : ℝ) (hp : 1 < p) : NNReal :=
  ⟨kappa p / min 1 (p - 1), div_nonneg (kappa_pos p hp).le (le_of_lt (lt_min zero_lt_one (sub_pos.mpr hp)))⟩

def flattenInverseLip (p : ℝ) (hp : 1 < p) : NNReal :=
  ⟨max 1 (p - 1) / kappa p, div_nonneg (le_trans zero_le_one (le_max_left _ _)) (kappa_pos p hp).le⟩

theorem flattenShift_deriv_abs_le (p : ℝ) (hp : 1 < p) (s : ℝ) :
    |deriv (flattenShift p hp) s| ≤ (flattenShiftLip p hp : ℝ) := by
  rw [(flattenShift_hasDerivAt p hp s).deriv, abs_neg, cellB12_div_cellB22_angle,
    abs_div, abs_of_pos (phaseDenominator_pos p _ hp), abs_mul, abs_mul]
  have hnum : |p - 2| * |Real.sin (chi p hp s)| * |Real.cos (chi p hp s)| ≤ |p - 2| := by
    calc
      _ ≤ |p - 2| * 1 * 1 := mul_le_mul
        (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _))
        (Real.abs_cos_le_one _) (abs_nonneg _) (mul_nonneg (abs_nonneg _) zero_le_one)
      _ = _ := by ring
  change _ ≤ |p - 2| / min 1 (p - 1)
  calc
    _ ≤ |p - 2| / phaseDenominator p (chi p hp s) :=
      div_le_div_of_nonneg_right hnum (phaseDenominator_pos p _ hp).le
    _ ≤ _ := (div_le_div_iff₀ (phaseDenominator_pos p _ hp)
      (lt_min zero_lt_one (sub_pos.mpr hp))).2
      (mul_le_mul_of_nonneg_left (phaseDenominator_lower_bound p _) (abs_nonneg _))

theorem flattenShift_lipschitz (p : ℝ) (hp : 1 < p) :
    LipschitzWith (flattenShiftLip p hp) (flattenShift p hp) := by
  apply lipschitzWith_of_nnnorm_deriv_le ((flattenShift_contDiff p hp).differentiable (by simp))
  intro s
  exact_mod_cast flattenShift_deriv_abs_le p hp s

theorem flattenPhase_lipschitz (p : ℝ) (hp : 1 < p) :
    LipschitzWith (flattenPhaseLip p hp) (flattenPhase p hp) := by
  apply lipschitzWith_of_nnnorm_deriv_le ((flattenPhase_contDiff p hp).differentiable (by simp))
  intro s
  have hb := (flattenPhase_deriv_bounds p hp s).2
  have ha : |deriv (flattenPhase p hp) s| ≤ (flattenPhaseLip p hp : ℝ) := by
    rw [abs_of_pos (flattenPhase_deriv_pos p hp s)]
    exact hb
  exact_mod_cast ha

theorem flattenInverse_hasDerivAt (p : ℝ) (hp : 1 < p) (t : ℝ) :
    HasDerivAt (flattenInverse p)
      (phaseDenominator p (-(kappa p) * t) / kappa p) t := by
  apply ((phase_hasDerivAt p (-(kappa p) * t) hp).comp t
    ((hasDerivAt_id t).const_mul (-(kappa p)))).congr_deriv
  rw [← kappa_sq p hp]
  field_simp [(kappa_pos p hp).ne']

theorem flattenInverse_lipschitz (p : ℝ) (hp : 1 < p) :
    LipschitzWith (flattenInverseLip p hp) (flattenInverse p) := by
  apply lipschitzWith_of_nnnorm_deriv_le ((flattenInverse_contDiff p).differentiable (by simp))
  intro t
  have hdpos : 0 < deriv (flattenInverse p) t := by
    rw [(flattenInverse_hasDerivAt p hp t).deriv]
    exact div_pos (phaseDenominator_pos p _ hp) (kappa_pos p hp)
  have hb : |deriv (flattenInverse p) t| ≤ (flattenInverseLip p hp : ℝ) := by
    rw [abs_of_pos hdpos, (flattenInverse_hasDerivAt p hp t).deriv]
    exact div_le_div_of_nonneg_right (phaseDenominator_upper_bound p _) (kappa_pos p hp).le
  exact_mod_cast hb

/-- Scaling the argument and value by reciprocal factors preserves the
Lipschitz constant, for positive or negative nonzero h. -/
theorem lipschitz_scaled (f : ℝ → ℝ) (C : NNReal) (hf : LipschitzWith C f)
    (h : ℝ) (hh : h ≠ 0) : LipschitzWith C (fun t => h * f (t / h)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hb := hf.dist_le_mul (x / h) (y / h)
  simp only [Real.dist_eq] at hb ⊢
  calc
    _ = |h| * |f (x / h) - f (y / h)| := by rw [← mul_sub, abs_mul]
    _ ≤ |h| * ((C : ℝ) * |x / h - y / h|) := mul_le_mul_of_nonneg_left hb (abs_nonneg _)
    _ = _ := by
      rw [← sub_div, abs_div]
      field_simp [abs_ne_zero.mpr hh]

theorem lipschitz_triangular (f g : ℝ → ℝ) (C D : NNReal)
    (hf : LipschitzWith C f) (hg : LipschitzWith D g) :
    LipschitzWith (max (1 + C) D) (fun x : ℝ × ℝ => (x.1 + f x.2, g x.2)) := by
  simpa only [mul_one, Function.comp_apply] using! (LipschitzWith.prod_fst.add (hf.comp LipschitzWith.prod_snd)).prodMk
    (hg.comp LipschitzWith.prod_snd)

theorem lipschitz_triangular_inverse (f g : ℝ → ℝ) (C D : NNReal)
    (hf : LipschitzWith C f) (hg : LipschitzWith D g) :
    LipschitzWith (max (1 + C * D) D) (fun x : ℝ × ℝ => (x.1 - f (g x.2), g x.2)) := by
  simpa only [mul_one, Function.comp_apply] using! (LipschitzWith.prod_fst.sub ((hf.comp hg).comp LipschitzWith.prod_snd)).prodMk
    (hg.comp LipschitzWith.prod_snd)

theorem profileFlatten_lipschitz (p : ℝ) (hp : 1 < p) (h : ℝ) (hh : h ≠ 0) :
    LipschitzWith (max (1 + flattenShiftLip p hp) (flattenPhaseLip p hp))
      (profileFlatten p hp h) :=
  lipschitz_triangular _ _ _ _
    (lipschitz_scaled _ _ (flattenShift_lipschitz p hp) h hh)
    (lipschitz_scaled _ _ (flattenPhase_lipschitz p hp) h hh)

theorem profileFlattenInverse_lipschitz (p : ℝ) (hp : 1 < p) (h : ℝ) (hh : h ≠ 0) :
    LipschitzWith (max (1 + flattenShiftLip p hp * flattenInverseLip p hp) (flattenInverseLip p hp))
      (profileFlattenInverse p hp h) := by
  have hb := lipschitz_triangular_inverse _ _ _ _
    (lipschitz_scaled _ _ (flattenShift_lipschitz p hp) h hh)
    (lipschitz_scaled _ _ (flattenInverse_lipschitz p hp) h hh)
  convert! hb using 1
  funext x
  simp [profileFlattenInverse, mul_div_cancel_left₀ _ hh]

/-- Constants independent of h control both directions of the genuine
smooth global homeomorphism. -/
theorem profileFlatten_uniform_bilipschitz (p : ℝ) (hp : 1 < p) :
    ∃ C D : NNReal, ∀ h : ℝ, ∀ hh : h ≠ 0,
      LipschitzWith C (profileFlattenHomeomorph p hp h hh) ∧
      LipschitzWith D (profileFlattenHomeomorph p hp h hh).symm := by
  refine ⟨_, _, fun h hh => ⟨profileFlatten_lipschitz p hp h hh,
    profileFlattenInverse_lipschitz p hp h hh⟩⟩

end

end WeightedCalderon.Profile
