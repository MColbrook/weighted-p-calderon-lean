module

public import Mathlib
public import NumeralContext

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases

/-!
# Explicit phase and radius of the Wolff profile

These are auxiliary results from Section 3.1, equations (3.4)--(3.9),
of Matthew J. Colbrook, *Global uniqueness for the weighted p-Calderon
problem*, source `weighted_p_calderon.tex` lines 730--780. The underlying
real oscillatory profile is attributed in that source to Wolff and to
Salo--Zhong (Lemma 3.1); the explicit parametrization is the manuscript's.

Mathlib's derivative rules, trigonometric identities, exponential
positivity and mean-value theorem are reused below. This file proves
the explicit identities in the angular variable `chi`. It does not
construct the inverse phase, prove the weighted PDE, or establish the
paper's compact-set noncritical-solution or uniqueness theorems.
-/

@[expose] public section

namespace WeightedCalderon.Profile

noncomputable section

/-- The phase function `s(chi)` in equation (3.4). -/
def phase (p chi : ℝ) : ℝ :=
  -(p / (2 * (p - 1))) * chi + (p - 2) / (4 * (p - 1)) * Real.sin (2 * chi)

/-- The positive numerator controlling the derivative of the phase. -/
def phaseDenominator (p chi : ℝ) : ℝ :=
  Real.cos chi ^ 2 + (p - 1) * Real.sin chi ^ 2

/-- The positive full period in equation (3.8). -/
def profilePeriod (p : ℝ) : ℝ := Real.pi * p / (p - 1)

/-- The radius expressed directly in the angular parameter. -/
def radius (p chi : ℝ) : ℝ :=
  Real.exp ((p - 2) / (2 * (p - 1)) * Real.sin chi ^ 2)

/-- The first two profile-vector components in angular coordinates.
The remaining components of the manuscript's vector are zero. -/
def profileVector (p chi : ℝ) : Fin 2 → ℝ :=
  ![radius p chi * Real.cos chi, radius p chi * Real.sin chi]

/-- Formula (3.5), with all real exponents `p>1` retained. -/
theorem phase_hasDerivAt (p chi : ℝ) (hp : 1 < p) :
    HasDerivAt (phase p) (-(phaseDenominator p chi) / (p - 1)) chi := by
  have hp0 : p - 1 ≠ 0 := ne_of_gt (sub_pos.mpr hp)
  have hlin := (hasDerivAt_id chi).const_mul (-(p / (2 * (p - 1))))
  have hsin := (Real.hasDerivAt_sin (2 * chi)).comp chi
    ((hasDerivAt_id chi).const_mul 2)
  have h := hlin.add (hsin.const_mul ((p - 2) / (4 * (p - 1))))
  apply h.congr_deriv
  dsimp [phaseDenominator]
  rw [Real.cos_two_mul']
  field_simp [hp0]
  nlinarith [Real.cos_sq_add_sin_sq chi,
    congrArg (fun t : ℝ => p * t) (Real.cos_sq_add_sin_sq chi)]

/-- No angular parameter makes the numerator in (3.5) vanish. -/
theorem phaseDenominator_pos (p chi : ℝ) (hp : 1 < p) :
    0 < phaseDenominator p chi := by
  unfold phaseDenominator
  by_cases hs : Real.sin chi = 0
  · have hc : Real.cos chi ^ 2 = 1 := by
      nlinarith [Real.cos_sq_add_sin_sq chi]
    simp [hs, hc]
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _)
      (mul_pos (sub_pos.mpr hp) (sq_pos_of_ne_zero hs))

/-- A uniform lower bound on the positive numerator of (3.5). -/
theorem phaseDenominator_lower_bound (p chi : ℝ) :
    min 1 (p - 1) ≤ phaseDenominator p chi := by
  calc
    min 1 (p - 1) = min 1 (p - 1) * (Real.cos chi ^ 2 + Real.sin chi ^ 2) := by
      rw [Real.cos_sq_add_sin_sq]; ring
    _ ≤ 1 * Real.cos chi ^ 2 + (p - 1) * Real.sin chi ^ 2 := by
      rw [mul_add]
      exact add_le_add
        (mul_le_mul_of_nonneg_right (min_le_left 1 (p - 1)) (sq_nonneg _))
        (mul_le_mul_of_nonneg_right (min_le_right 1 (p - 1)) (sq_nonneg _))
    _ = phaseDenominator p chi := by unfold phaseDenominator; ring

/-- The derivative of the phase is strictly negative. -/
theorem phase_deriv_neg (p chi : ℝ) (hp : 1 < p) :
    deriv (phase p) chi < 0 := by
  rw [(phase_hasDerivAt p chi hp).deriv]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (phaseDenominator_pos p chi hp))
    (sub_pos.mpr hp)

/-- The explicit phase is strictly decreasing on the whole real line. -/
theorem phase_strictAnti (p : ℝ) (hp : 1 < p) : StrictAnti (phase p) :=
  strictAnti_of_deriv_neg (fun chi => phase_deriv_neg p chi hp)

/-- Positivity of the full period; the parameter `p=2` is included. -/
theorem profilePeriod_pos (p : ℝ) (hp : 1 < p) : 0 < profilePeriod p := by
  exact div_pos (mul_pos Real.pi_pos (lt_trans zero_lt_one hp)) (sub_pos.mpr hp)

/-- Increasing `chi` by `2*pi` decreases the phase by one full period. -/
theorem phase_add_two_pi (p chi : ℝ) (hp : 1 < p) :
    phase p (chi + 2 * Real.pi) = phase p chi - profilePeriod p := by
  have hp0 : p - 1 ≠ 0 := ne_of_gt (sub_pos.mpr hp)
  have hsin : Real.sin (2 * (chi + 2 * Real.pi)) = Real.sin (2 * chi) := by
    rw [show 2 * (chi + 2 * Real.pi) = (2 * chi + 2 * Real.pi) + 2 * Real.pi by ring,
      Real.sin_add_two_pi, Real.sin_add_two_pi]
  unfold phase profilePeriod
  rw [hsin]
  field_simp [hp0]
  ring

/-- The exponential radius is positive, without an additional restriction on `p`. -/
theorem radius_pos (p chi : ℝ) : 0 < radius p chi := Real.exp_pos _

/-- The angular radius is `2*pi` periodic. -/
theorem radius_add_two_pi (p chi : ℝ) :
    radius p (chi + 2 * Real.pi) = radius p chi := by
  simp [radius]

/-- The two nonzero components have the expected full angular period. -/
theorem profileVector_add_two_pi (p chi : ℝ) :
    profileVector p (chi + 2 * Real.pi) = profileVector p chi := by
  funext i
  fin_cases i <;> simp [profileVector, radius_add_two_pi]

/-- The squared Euclidean length of the two nonzero components is `R^2`. -/
theorem profileVector_sum_sq (p chi : ℝ) :
    (∑ i : Fin 2, profileVector p chi i ^ 2) = radius p chi ^ 2 := by
  simp only [Fin.sum_univ_two, profileVector, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  calc
    (radius p chi * Real.cos chi) ^ 2 + (radius p chi * Real.sin chi) ^ 2 =
        radius p chi ^ 2 * (Real.cos chi ^ 2 + Real.sin chi ^ 2) := by ring
    _ = radius p chi ^ 2 := by rw [Real.cos_sq_add_sin_sq]; ring

/-- The Euclidean length is precisely the positive radius. -/
theorem profileVector_length (p chi : ℝ) :
    Real.sqrt (∑ i : Fin 2, profileVector p chi i ^ 2) = radius p chi := by
  rw [profileVector_sum_sq, Real.sqrt_sq (le_of_lt (radius_pos p chi))]

/-- The explicit angular profile vector cannot vanish. -/
theorem profileVector_nonzero (p chi : ℝ) : profileVector p chi ≠ 0 := by
  intro hzero
  have hsq := profileVector_sum_sq p chi
  rw [hzero] at hsq
  simp only [Pi.zero_apply, zero_pow (by decide : (2 : ℕ) ≠ 0), Finset.sum_const_zero] at hsq
  have hr := sq_pos_of_pos (radius_pos p chi)
  linarith

/-- A uniform positive lower bound on the angular radius for each fixed exponent.
It is a convenient (not sharp) bound derived from the exact profile formula. -/
theorem radius_lower_bound (p chi : ℝ) :
    Real.exp (-abs ((p - 2) / (2 * (p - 1)))) ≤ radius p chi := by
  apply Real.exp_le_exp.mpr
  have hs0 : 0 ≤ Real.sin chi ^ 2 := sq_nonneg _
  have hs1 : Real.sin chi ^ 2 ≤ 1 := by
    nlinarith [Real.cos_sq_add_sin_sq chi, sq_nonneg (Real.cos chi)]
  by_cases ha : 0 ≤ (p - 2) / (2 * (p - 1))
  · rw [abs_of_nonneg ha]
    nlinarith [mul_nonneg ha hs0]
  · have haneg := lt_of_not_ge ha
    rw [abs_of_neg haneg]
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (le_of_lt haneg) (sub_nonneg.mpr hs1)]

end

end WeightedCalderon.Profile
