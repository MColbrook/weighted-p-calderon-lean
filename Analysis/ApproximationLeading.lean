module

public import ApproximationFamily

/-!
# Actual leading wave and the regularized nonlinear residual

The smooth flux regularization is constructed and proved to agree with
both the actual flux and its actual derivative along the whole profile.
The zero residual term is then derived from the genuine profile flux ODE.
-/

@[expose] public section

namespace WeightedCalderon.Profile

open scoped InnerProductSpace ContDiff

noncomputable section

variable {ι : Type} [Fintype ι]

def leadingProfile (p : ℝ) (hp : 1 < p) (z : EuclideanSpace ℝ ι × ℝ) : ℝ := wave p hp z.2

theorem leadingProfile_contDiff (p : ℝ) (hp : 1 < p) :
    ContDiff ℝ ∞ (leadingProfile (ι := ι) p hp) := (wave_contDiff p hp).comp contDiff_snd

theorem normalizedGradient_zero_leading (p : ℝ) (hp : 1 < p) (a b : ι)
    (ell theta : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) (s : ℝ) :
    normalizedApproximationGradient 0 a b ell theta (leadingProfile p hp) (x, s) =
      euclideanWaveVector p hp a b s := by
  simp [normalizedApproximationGradient, leadingProfile, fastProfileDerivative,
    deriv_wave, euclideanWaveVector]

def profileCutoffRadius (p : ℝ) : ℝ := Real.exp (-abs ((p - 2) / (2 * (p - 1)))) / 2

theorem profileCutoffRadius_pos (p : ℝ) : 0 < profileCutoffRadius p := by
  unfold profileCutoffRadius
  positivity

theorem profileCutoffRadius_lt (p : ℝ) (hp : 1 < p) (s : ℝ) :
    profileCutoffRadius p < phaseRadius p hp s := by
  have hr := phaseRadius_lower_bound p hp s
  have he := Real.exp_pos (-abs ((p - 2) / (2 * (p - 1))))
  unfold profileCutoffRadius
  linarith

/-- A concrete smooth regularization usable for all h-Taylor steps,
with equality of its true derivative to the source tensor on every q(s). -/
theorem exists_smooth_profileFlux_regularization (p : ℝ) (hp : 1 < p)
    (a b : ι) (hab : a ≠ b) :
    ∃ J : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι, ContDiff ℝ ∞ J ∧
      (∀ v, profileCutoffRadius p ≤ ‖v‖ → J v = flux p 1 v) ∧
      (∀ s, J (euclideanWaveVector p hp a b s) = flux p 1 (euclideanWaveVector p hp a b s)) ∧
      (∀ s, fderiv ℝ J (euclideanWaveVector p hp a b s) =
        fluxDerivative p 1 (euclideanWaveVector p hp a b s)) := by
  obtain ⟨J, hJ, hvalue, hderiv⟩ :=
    Approximation.exists_smooth_flux_regularization (E := EuclideanSpace ℝ ι)
      p (profileCutoffRadius p) (profileCutoffRadius_pos p)
  refine ⟨J, hJ, hvalue, fun s => ?_, fun s => ?_⟩
  · apply hvalue
    rw [euclideanWaveVector_norm p hp a b hab]
    exact le_of_lt (profileCutoffRadius_lt p hp s)
  · apply hderiv
    rw [euclideanWaveVector_norm p hp a b hab]
    exact profileCutoffRadius_lt p hp s

theorem independentNonlinearOperator_zero_leading (p : ℝ) (hp : 1 < p)
    (a b : ι) (hab : a ≠ b) (logWeight ell theta : EuclideanSpace ℝ ι → ℝ)
    (x : EuclideanSpace ℝ ι) (s : ℝ) :
    independentNonlinearOperator (flux p 1) p 0 a b logWeight ell theta (leadingProfile p hp) (x, s) = 0 := by
  classical
  have hfield : (fun z : EuclideanSpace ℝ ι × ℝ =>
      flux p 1 (normalizedApproximationGradient 0 a b ell theta (leadingProfile p hp) z)) =
      (fun z => euclideanProfileFlux p hp a b z.2) := by
    funext z
    rw [normalizedGradient_zero_leading, flux_euclideanWaveVector p hp a b hab]
  unfold independentNonlinearOperator
  rw [hfield]
  have hfirst := ((profileFluxFirst_contDiff p hp).differentiable (by simp) s).hasDerivAt
  have hD : HasDerivAt (euclideanProfileFlux p hp a b)
      (deriv (profileFluxFirst p hp) s • EuclideanSpace.basisFun ι ℝ a +
        (-(p - 1) * profileFluxFirst p hp s) • EuclideanSpace.basisFun ι ℝ b) s := by
    convert! (hfirst.smul_const (EuclideanSpace.basisFun ι ℝ a)).add
      ((profileFluxSecond_hasDerivAt p hp s).smul_const (EuclideanSpace.basisFun ι ℝ b)) using 1
  unfold fluxFieldResidual fastVectorDerivative
  simp only [zero_smul, add_zero, zero_mul, add_zero]
  rw [hD.deriv]
  simp [euclideanProfileFlux, inner_add_right, inner_smul_right, inner_smul_left,
    EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right, hab, hab.symm]
  <;> ring

theorem independentNonlinearOperator_zero_leading_of_agree
    (J : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (p : ℝ) (hp : 1 < p)
    (a b : ι) (hab : a ≠ b)
    (hJq : ∀ s, J (euclideanWaveVector p hp a b s) = flux p 1 (euclideanWaveVector p hp a b s))
    (logWeight ell theta : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) (s : ℝ) :
    independentNonlinearOperator J p 0 a b logWeight ell theta (leadingProfile p hp) (x, s) = 0 := by
  have heq : (fun z : EuclideanSpace ℝ ι × ℝ =>
      J (normalizedApproximationGradient 0 a b ell theta (leadingProfile p hp) z)) =
      (fun z => flux p 1 (normalizedApproximationGradient 0 a b ell theta (leadingProfile p hp) z)) := by
    funext z
    rw [normalizedGradient_zero_leading]
    exact hJq z.2
  unfold independentNonlinearOperator
  rw [heq]
  exact independentNonlinearOperator_zero_leading p hp a b hab logWeight ell theta x s

end

end WeightedCalderon.Profile
