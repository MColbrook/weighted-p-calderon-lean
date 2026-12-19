module

public import ProfileInverse
public import FluxDerivative
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The scaled Wolff wave in actual Euclidean space

Coordinates are actual Riesz duals of the standard orthonormal basis.
The gradient is Mathlib's gradient, derived from an actual Fréchet
derivative. Any two distinct standard directions are allowed, covering
every n≥2 without replacing the Euclidean norm by the product sup norm.
-/

@[expose] public section

namespace WeightedCalderon.Profile

open scoped InnerProductSpace ContDiff

noncomputable section

variable {ι : Type} [Fintype ι]

def waveCoordinate (i : ι) : EuclideanSpace ℝ ι →L[ℝ] ℝ :=
  InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) (EuclideanSpace.basisFun ι ℝ i)

@[simp] theorem waveCoordinate_apply (i : ι) (x : EuclideanSpace ℝ ι) :
    waveCoordinate i x = x i := by
  rw [waveCoordinate, InnerProductSpace.toDual_apply_apply, real_inner_comm,
    EuclideanSpace.inner_basisFun_real]

def euclideanWaveVector (p : ℝ) (hp : 1 < p) (a b : ι) (s : ℝ) : EuclideanSpace ℝ ι :=
  wave p hp s • EuclideanSpace.basisFun ι ℝ a +
    waveSlope p hp s • EuclideanSpace.basisFun ι ℝ b

theorem euclideanWaveVector_norm (p : ℝ) (hp : 1 < p) (a b : ι) (hab : a ≠ b) (s : ℝ) :
    ‖euclideanWaveVector p hp a b s‖ = phaseRadius p hp s := by
  classical
  have hinner : ⟪euclideanWaveVector p hp a b s, euclideanWaveVector p hp a b s⟫_ℝ =
      wave p hp s ^ 2 + waveSlope p hp s ^ 2 := by
    have hab0 : ⟪EuclideanSpace.basisFun ι ℝ a, EuclideanSpace.basisFun ι ℝ b⟫_ℝ = 0 := by
      rw [EuclideanSpace.inner_basisFun_real]
      simp [EuclideanSpace.basisFun_apply, hab.symm]
    have hba0 : ⟪EuclideanSpace.basisFun ι ℝ b, EuclideanSpace.basisFun ι ℝ a⟫_ℝ = 0 := by
      rw [real_inner_comm, hab0]
    simp only [euclideanWaveVector, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right]
    rw [hab0, hba0]
    simp [pow_two]
  have hsq : ‖euclideanWaveVector p hp a b s‖ ^ 2 = phaseRadius p hp s ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hinner]
    simpa only [deriv_wave] using wave_sum_sq p hp s
  nlinarith [norm_nonneg (euclideanWaveVector p hp a b s), phaseRadius_pos p hp s]

theorem euclideanWaveVector_ne_zero (p : ℝ) (hp : 1 < p) (a b : ι) (hab : a ≠ b) (s : ℝ) :
    euclideanWaveVector p hp a b s ≠ 0 := by
  rw [← norm_pos_iff, euclideanWaveVector_norm p hp a b hab s]
  exact phaseRadius_pos p hp s

def scaledEuclideanWave (p : ℝ) (hp : 1 < p) (h : ℝ) (a b : ι)
    (x : EuclideanSpace ℝ ι) : ℝ :=
  Real.exp (waveCoordinate a x / h) * wave p hp (waveCoordinate b x / h)

def scaledEuclideanGradient (p : ℝ) (hp : 1 < p) (h : ℝ) (a b : ι)
    (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  (Real.exp (waveCoordinate a x / h) / h) •
    euclideanWaveVector p hp a b (waveCoordinate b x / h)

theorem scaledEuclideanWave_contDiff (p : ℝ) (hp : 1 < p) (h : ℝ) (a b : ι) :
    ContDiff ℝ ∞ (scaledEuclideanWave p hp h a b) := by
  have hw := wave_contDiff p hp
  have ha := (waveCoordinate a).contDiff (n := ∞)
  have hb := (waveCoordinate b).contDiff (n := ∞)
  unfold scaledEuclideanWave
  fun_prop

/-- The displayed vector is derived from the actual Fréchet derivative. -/
theorem scaledEuclideanWave_hasGradientAt (p : ℝ) (hp : 1 < p) (h : ℝ) (a b : ι)
    (x : EuclideanSpace ℝ ι) :
    HasGradientAt (scaledEuclideanWave p hp h a b) (scaledEuclideanGradient p hp h a b x) x := by
  have hxa : HasFDerivAt (fun y => waveCoordinate a y / h) (h⁻¹ • waveCoordinate a) x := by
    have heq : (fun y => waveCoordinate a y / h) = ⇑((h⁻¹ : ℝ) • waveCoordinate a) := by
      funext y
      change waveCoordinate a y / h = h⁻¹ * waveCoordinate a y
      ring
    rw [heq]
    exact ((h⁻¹ : ℝ) • waveCoordinate a).hasFDerivAt
  have hxb : HasFDerivAt (fun y => waveCoordinate b y / h) (h⁻¹ • waveCoordinate b) x := by
    have heq : (fun y => waveCoordinate b y / h) = ⇑((h⁻¹ : ℝ) • waveCoordinate b) := by
      funext y
      change waveCoordinate b y / h = h⁻¹ * waveCoordinate b y
      ring
    rw [heq]
    exact ((h⁻¹ : ℝ) • waveCoordinate b).hasFDerivAt
  have he := (Real.hasDerivAt_exp (waveCoordinate a x / h)).comp_hasFDerivAt x hxa
  have hw := (wave_hasDerivAt p hp (waveCoordinate b x / h)).comp_hasFDerivAt x hxb
  apply hasGradientAt_iff_hasFDerivAt.mpr
  convert! he.mul hw using 1
  ext v
  simp [scaledEuclideanGradient, euclideanWaveVector,
    InnerProductSpace.toDual_apply_apply, inner_smul_left, inner_add_left,
    add_apply, smul_apply, smul_eq_mul, waveCoordinate, div_eq_mul_inv,
    Function.comp_apply]
  <;> ring

theorem gradient_scaledEuclideanWave (p : ℝ) (hp : 1 < p) (h : ℝ) (a b : ι)
    (x : EuclideanSpace ℝ ι) :
    gradient (scaledEuclideanWave p hp h a b) x = scaledEuclideanGradient p hp h a b x :=
  (scaledEuclideanWave_hasGradientAt p hp h a b x).gradient

theorem gradient_scaledEuclideanWave_norm (p : ℝ) (hp : 1 < p) (h : ℝ) (hh : 0 < h)
    (a b : ι) (hab : a ≠ b) (x : EuclideanSpace ℝ ι) :
    ‖gradient (scaledEuclideanWave p hp h a b) x‖ =
      (Real.exp (x a / h) / h) * phaseRadius p hp (x b / h) := by
  rw [gradient_scaledEuclideanWave, scaledEuclideanGradient, norm_smul,
    euclideanWaveVector_norm p hp a b hab, Real.norm_eq_abs,
    abs_of_pos (div_pos (Real.exp_pos _) hh)]
  simp only [waveCoordinate_apply]

theorem gradient_scaledEuclideanWave_ne_zero (p : ℝ) (hp : 1 < p) (h : ℝ) (hh : 0 < h)
    (a b : ι) (hab : a ≠ b) (x : EuclideanSpace ℝ ι) :
    gradient (scaledEuclideanWave p hp h a b) x ≠ 0 := by
  rw [← norm_pos_iff, gradient_scaledEuclideanWave_norm p hp h hh a b hab]
  exact mul_pos (div_pos (Real.exp_pos _) hh) (phaseRadius_pos p hp _)

/-- Euclidean divergence is the actual sum of coordinate partial derivatives. -/
def euclideanDivergence (F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ ι) : ℝ :=
  ∑ i : ι, fderiv ℝ (fun y => F y i) x (EuclideanSpace.basisFun ι ℝ i)

end

end WeightedCalderon.Profile
