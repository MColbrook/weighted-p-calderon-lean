module

public import EuclideanWave
public import ProfileCell

/-!
# The full Euclidean derivative tensor restricts to the actual cell matrix

These identities connect the real Fréchet derivative of the nonlinear
flux, rather than a postulated matrix, to B11, B12, and B22. They include
arbitrary transverse components and every real p>1.
-/

@[expose] public section

namespace WeightedCalderon.Profile

open scoped InnerProductSpace

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem euclideanWaveVector_inner (p : ℝ) (hp : 1 < p) (a b : ι)
    (s : ℝ) (v : EuclideanSpace ℝ ι) :
    ⟪euclideanWaveVector p hp a b s, v⟫_ℝ = wave p hp s * v a + waveSlope p hp s * v b := by
  simp [euclideanWaveVector, inner_add_left, inner_smul_left, EuclideanSpace.inner_single_left]

theorem euclideanWaveVector_apply_first (p : ℝ) (hp : 1 < p) (a b : ι)
    (hab : a ≠ b) (s : ℝ) : euclideanWaveVector p hp a b s a = wave p hp s := by
  simp [euclideanWaveVector, EuclideanSpace.basisFun_apply, hab]

theorem euclideanWaveVector_apply_second (p : ℝ) (hp : 1 < p) (a b : ι)
    (hab : a ≠ b) (s : ℝ) : euclideanWaveVector p hp a b s b = waveSlope p hp s := by
  simp [euclideanWaveVector, EuclideanSpace.basisFun_apply, hab.symm]

theorem euclideanWaveVector_apply_transverse (p : ℝ) (hp : 1 < p) (a b i : ι)
    (hia : i ≠ a) (hib : i ≠ b) (s : ℝ) : euclideanWaveVector p hp a b s i = 0 := by
  simp [euclideanWaveVector, EuclideanSpace.basisFun_apply, hia, hib]

/-- First row of the literal full-dimensional flux derivative. -/
theorem fluxDerivative_euclideanWave_first (p : ℝ) (hp : 1 < p) (a b : ι) (hab : a ≠ b)
    (s : ℝ) (v : EuclideanSpace ℝ ι) :
    (fluxDerivative p 1 (euclideanWaveVector p hp a b s) v) a =
      cellB11 p hp s * v a + cellB12 p hp s * v b := by
  have hr0 : phaseRadius p hp s ≠ 0 := ne_of_gt (phaseRadius_pos p hp s)
  have hpow : phaseRadius p hp s ^ (p - 2) =
      phaseRadius p hp s ^ (p - 4) * phaseRadius p hp s ^ 2 := by
    simpa only [show p - 4 + 2 = p - 2 by ring] using phaseRadius_rpow_add_two p hp s (p - 4)
  have hsq : wave p hp s ^ 2 + waveSlope p hp s ^ 2 = phaseRadius p hp s ^ 2 := by
    simpa only [deriv_wave] using wave_sum_sq p hp s
  rw [fluxDerivative_apply, linearizedAction, euclideanWaveVector_norm p hp a b hab s,
    euclideanWaveVector_inner]
  simp only [one_mul, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
    euclideanWaveVector_apply_first p hp a b hab s]
  calc
    _ = phaseRadius p hp s ^ (p - 4) *
        (phaseRadius p hp s ^ 2 * v a +
          (p - 2) * (wave p hp s * v a + waveSlope p hp s * v b) * wave p hp s) := by
      rw [hpow]
      field_simp [hr0]
    _ = _ := by
      unfold cellB11 cellB12
      rw [← hsq]
      ring

/-- Second row of the literal full-dimensional flux derivative. -/
theorem fluxDerivative_euclideanWave_second (p : ℝ) (hp : 1 < p) (a b : ι) (hab : a ≠ b)
    (s : ℝ) (v : EuclideanSpace ℝ ι) :
    (fluxDerivative p 1 (euclideanWaveVector p hp a b s) v) b =
      cellB12 p hp s * v a + cellB22 p hp s * v b := by
  have hr0 : phaseRadius p hp s ≠ 0 := ne_of_gt (phaseRadius_pos p hp s)
  have hpow : phaseRadius p hp s ^ (p - 2) =
      phaseRadius p hp s ^ (p - 4) * phaseRadius p hp s ^ 2 := by
    simpa only [show p - 4 + 2 = p - 2 by ring] using phaseRadius_rpow_add_two p hp s (p - 4)
  have hsq : wave p hp s ^ 2 + waveSlope p hp s ^ 2 = phaseRadius p hp s ^ 2 := by
    simpa only [deriv_wave] using wave_sum_sq p hp s
  rw [fluxDerivative_apply, linearizedAction, euclideanWaveVector_norm p hp a b hab s,
    euclideanWaveVector_inner]
  simp only [one_mul, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
    euclideanWaveVector_apply_second p hp a b hab s]
  calc
    _ = phaseRadius p hp s ^ (p - 4) *
        (phaseRadius p hp s ^ 2 * v b +
          (p - 2) * (wave p hp s * v a + waveSlope p hp s * v b) * waveSlope p hp s) := by
      rw [hpow]
      field_simp [hr0]
    _ = _ := by
      unfold cellB12 cellB22 waveD
      rw [← hsq]
      ring

theorem fluxDerivative_euclideanWave_transverse (p : ℝ) (hp : 1 < p) (a b i : ι)
    (hab : a ≠ b) (hia : i ≠ a) (hib : i ≠ b) (s : ℝ) (v : EuclideanSpace ℝ ι) :
    (fluxDerivative p 1 (euclideanWaveVector p hp a b s) v) i =
      phaseRadius p hp s ^ (p - 2) * v i := by
  rw [fluxDerivative_apply, linearizedAction, euclideanWaveVector_norm p hp a b hab s]
  simp only [one_mul, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
    euclideanWaveVector_apply_transverse p hp a b i hia hib s, mul_zero, add_zero]

end

end WeightedCalderon.Profile
