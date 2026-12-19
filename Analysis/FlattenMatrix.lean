module

public import ProfileFlatten
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Actual leading-coordinate tensor transformation

The Jacobian is formed from the proved derivatives of the constructed
coordinates. The matrix identity and positive bounds below are the literal
identities in source Section 3.4, including every real p>1.
-/

@[expose] public section

namespace WeightedCalderon.Profile

noncomputable section

def flattenDensity (p : ℝ) (hp : 1 < p) (s : ℝ) : ℝ :=
  kappa p * phaseRadius p hp s ^ (p - 2)

def cellPlaneMatrix (p : ℝ) (hp : 1 < p) (s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![cellB11 p hp s, cellB12 p hp s; cellB12 p hp s, cellB22 p hp s]

def flattenJacobianMatrix (p : ℝ) (hp : 1 < p) (s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, deriv (flattenShift p hp) s; 0, deriv (flattenPhase p hp) s]

def flattenTransverse (p : ℝ) (hp : 1 < p) (s : ℝ) : ℝ :=
  Real.sin (chi p hp s) ^ 2 + Real.cos (chi p hp s) ^ 2 / (p - 1)

theorem flattenDensity_pos (p : ℝ) (hp : 1 < p) (s : ℝ) :
    0 < flattenDensity p hp s :=
  mul_pos (kappa_pos p hp) (Real.rpow_pos_of_pos (phaseRadius_pos p hp s) _)

theorem flattenPhase_deriv_angle (p : ℝ) (hp : 1 < p) (s : ℝ) :
    deriv (flattenPhase p hp) s = kappa p / phaseDenominator p (chi p hp s) := by
  rw [(flattenPhase_hasDerivAt p hp s).deriv, waveD_eq]
  field_simp [(phaseRadius_pos p hp s).ne', (phaseDenominator_pos p _ hp).ne']

theorem flattenPhase_deriv_mul_B22 (p : ℝ) (hp : 1 < p) (s : ℝ) :
    deriv (flattenPhase p hp) s * cellB22 p hp s = flattenDensity p hp s := by
  rw [(flattenPhase_hasDerivAt p hp s).deriv]
  unfold cellB22 flattenDensity
  have hr := phaseRadius_pos p hp s
  have hd := (waveD_pos p hp s).ne'
  have hpow : phaseRadius p hp s ^ (p - 4) * phaseRadius p hp s ^ 2 =
      phaseRadius p hp s ^ (p - 2) := by
    simpa only [show p - 4 + 2 = p - 2 by ring] using
      (phaseRadius_rpow_add_two p hp s (p - 4)).symm
  calc
    _ = kappa p * (phaseRadius p hp s ^ (p - 4) * phaseRadius p hp s ^ 2) := by
      field_simp [hd]
    _ = _ := by rw [hpow]

theorem cellB_determinant_density (p : ℝ) (hp : 1 < p) (s : ℝ) :
    cellB11 p hp s * cellB22 p hp s - cellB12 p hp s ^ 2 = flattenDensity p hp s ^ 2 := by
  rw [cellB_determinant]
  unfold flattenDensity
  rw [mul_pow, kappa_sq p hp]
  have he : (phaseRadius p hp s ^ (p - 2)) ^ (2 : ℕ) = phaseRadius p hp s ^ (2 * p - 4) := by
    rw [pow_two, ← Real.rpow_add (phaseRadius_pos p hp s)]
    congr 1
    ring
  rw [he]

/-- Source equation (5.4), the actual planar matrix identity. -/
theorem flatten_plane_matrix (p : ℝ) (hp : 1 < p) (s : ℝ) :
    (deriv (flattenPhase p hp) s)⁻¹ •
      (flattenJacobianMatrix p hp s * cellPlaneMatrix p hp s *
        (flattenJacobianMatrix p hp s).transpose) = flattenDensity p hp s • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have hd0 := (cellB22_pos p hp s).ne'
  have hψ0 := (flattenPhase_deriv_pos p hp s).ne'
  have hprod := flattenPhase_deriv_mul_B22 p hp s
  have hdet := cellB_determinant_density p hp s
  have hψ : deriv (flattenPhase p hp) s = flattenDensity p hp s / cellB22 p hp s :=
    (eq_div_iff hd0).2 hprod
  have hrho0 := (flattenDensity_pos p hp s).ne'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [flattenJacobianMatrix, cellPlaneMatrix, Fin.sum_univ_two,
      Matrix.vecMul, dotProduct, Matrix.transpose_apply,
      (flattenShift_hasDerivAt p hp s).deriv]
  all_goals rw [hψ]
  all_goals field_simp [hd0, hrho0]
  all_goals try simp
  all_goals nlinarith [hdet]

theorem flatten_transverse_identity (p : ℝ) (hp : 1 < p) (s : ℝ) :
    phaseRadius p hp s ^ (p - 2) / deriv (flattenPhase p hp) s =
      flattenDensity p hp s * flattenTransverse p hp s := by
  rw [flattenPhase_deriv_angle]
  unfold flattenDensity flattenTransverse phaseDenominator
  have hk := (kappa_pos p hp).ne'
  have hp0 := (sub_pos.mpr hp).ne'
  have hksq := kappa_sq p hp
  field_simp [hk, hp0]
  rw [hksq]
  ring

theorem phaseDenominator_upper_bound (p c : ℝ) :
    phaseDenominator p c ≤ max 1 (p - 1) := by
  calc
    _ ≤ max 1 (p - 1) * Real.cos c ^ 2 + max 1 (p - 1) * Real.sin c ^ 2 := by
      unfold phaseDenominator
      simpa only [one_mul] using add_le_add (mul_le_mul_of_nonneg_right (le_max_left 1 (p - 1)) (sq_nonneg (Real.cos c)))
        (mul_le_mul_of_nonneg_right (le_max_right 1 (p - 1)) (sq_nonneg _))
    _ = _ := by rw [← mul_add, Real.cos_sq_add_sin_sq, mul_one]

theorem flattenPhase_deriv_bounds (p : ℝ) (hp : 1 < p) (s : ℝ) :
    kappa p / max 1 (p - 1) ≤ deriv (flattenPhase p hp) s ∧
      deriv (flattenPhase p hp) s ≤ kappa p / min 1 (p - 1) := by
  rw [flattenPhase_deriv_angle]
  have hκ := (kappa_pos p hp).le
  have hmin : 0 < min 1 (p - 1) := lt_min zero_lt_one (sub_pos.mpr hp)
  have hmax : 0 < max 1 (p - 1) := lt_max_of_lt_left zero_lt_one
  have hD := phaseDenominator_pos p (chi p hp s) hp
  constructor
  · apply (div_le_div_iff₀ hmax hD).2
    exact mul_le_mul_of_nonneg_left (phaseDenominator_upper_bound p _) hκ
  · apply (div_le_div_iff₀ hD hmin).2
    exact mul_le_mul_of_nonneg_left (phaseDenominator_lower_bound p _) hκ

theorem flattenTransverse_bounds (p : ℝ) (hp : 1 < p) (s : ℝ) :
    min 1 (1 / (p - 1)) ≤ flattenTransverse p hp s ∧
      flattenTransverse p hp s ≤ max 1 (1 / (p - 1)) := by
  have ht := Real.sin_sq_add_cos_sq (chi p hp s)
  have hlo1 := mul_le_mul_of_nonneg_right (min_le_left 1 (1 / (p - 1)))
    (sq_nonneg (Real.sin (chi p hp s)))
  have hlo2 := mul_le_mul_of_nonneg_right (min_le_right 1 (1 / (p - 1)))
    (sq_nonneg (Real.cos (chi p hp s)))
  have hhi1 := mul_le_mul_of_nonneg_right (le_max_left 1 (1 / (p - 1)))
    (sq_nonneg (Real.sin (chi p hp s)))
  have hhi2 := mul_le_mul_of_nonneg_right (le_max_right 1 (1 / (p - 1)))
    (sq_nonneg (Real.cos (chi p hp s)))
  constructor
  · calc
      _ = min 1 (1 / (p - 1)) * (Real.sin (chi p hp s) ^ 2 + Real.cos (chi p hp s) ^ 2) := by rw [ht, mul_one]
      _ ≤ 1 * Real.sin (chi p hp s) ^ 2 + (1 / (p - 1)) * Real.cos (chi p hp s) ^ 2 := by
        rw [mul_add]
        exact add_le_add hlo1 hlo2
      _ = _ := by unfold flattenTransverse; ring
  · calc
      _ = 1 * Real.sin (chi p hp s) ^ 2 + (1 / (p - 1)) * Real.cos (chi p hp s) ^ 2 := by unfold flattenTransverse; ring
      _ ≤ max 1 (1 / (p - 1)) * (Real.sin (chi p hp s) ^ 2 + Real.cos (chi p hp s) ^ 2) := by
        rw [mul_add]
        exact add_le_add hhi1 hhi2
      _ = _ := by rw [ht, mul_one]

end

end WeightedCalderon.Profile
