module

public import ActualBackgroundGradientFamily
public import NormPowerSobolevMultiplier

/-!
# Uniform actual W^{k,∞} coefficients of the genuine background and its norm powers

This instantiates the periodic-family Sobolev constructor with the actual
finite-ansatz background J_h(X_h y)^T Z_h(a_app)(y). Every component and every
real power of its norm, including the inverse square, is a genuine bounded
Sobolev multiplier after the literal cutoff and dilation y=hY. Uniform
noncriticality, smooth coefficient families and all derivative bounds are
proved from the finite correctors and true inverse map; none is an input.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.Profile

open MeasureTheory Set
open WeightedCalderon.WeakProblem
open scoped ENNReal ContDiff Sobolev
open SobolevSpace.GraphSpace

variable {n : ℕ}

theorem exists_actual_backgroundGradient_normPower_multipliers (p : ℝ) (hp : 1 < p)
    (ell theta : Space (n + 2) × ℝ → ℝ) (C : SlowCoordinateControl 0 1 ell theta)
    (v : ℕ → Space (n + 2) × ℝ → ℝ)
    (hv : ∀ j, ContDiff ℝ ∞ (v j)) (hvp : ∀ j, IsFastPeriodic (profilePeriod p) (v j)) (M : ℕ)
    (χ : Space (n + 2) → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) :
    ∃ ε : ℝ, 0 < ε ∧ ε < C.radius ∧ ε ≤ 1 ∧ ∀ r : ℝ, ∀ k : ℕ,
      ∃ D : ℝ, 0 ≤ D ∧ ∀ h : ℝ, ∀ hh : 0 < h, h ≤ ε → ∀ hsmall : |h| < C.radius,
        ∃ A : WkpSpaceOn (n + 2) k (⊤ : ℝ≥0∞) (Set.univ : Set (Space (n + 2))),
          (∀ a : DerivIndex (n + 2) k,
            ((A : WkpAmbientOn (n + 2) k (⊤ : ℝ≥0∞) (Set.univ : Set (Space (n + 2)))) a :
              Space (n + 2) → ℝ) =ᵐ[volume] iteratedCoordinateDerivative a.toList
                (fun Y => χ (h • Y) *
                  ‖actualTransformedBackgroundGradient p hp ell theta C v M h hh.ne' hsmall (h • Y)‖ ^ r)) ∧
          ‖A‖ ≤ D := by
  obtain ⟨F, ε, hF, hFp, hε, hεR, hε1, hzero, hlower, hvalue⟩ :=
    exists_actual_backgroundGradient_family p hp ell theta C v hv hvp M (tsupport χ) hχc
  refine ⟨ε, hε, hεR, hε1, fun r k => ?_⟩
  obtain ⟨D, hD, hbound⟩ := exists_uniform_rescaled_compact_normPower_wholeTopSobolev
    1 χ hχ hχc F hF (flattenFastPeriod p) (flattenFastPeriod_pos p hp) hFp
    (1 / 4) ε (by norm_num) hε1
    (by intro h hh hhε y hy s; exact (hlower h (by rwa [abs_of_pos hh]) y hy s).le) r k
  refine ⟨D, hD, fun h hh hhε hsmall => ?_⟩
  obtain ⟨A, hrows, hnorm⟩ := hbound h hh hhε
  have hfun : rescaledCompactNormPowerFunction 1 χ F r h =
      fun Y => χ (h • Y) *
        ‖actualTransformedBackgroundGradient p hp ell theta C v M h hh.ne' hsmall (h • Y)‖ ^ r := by
    funext Y
    by_cases hz : χ (h • Y) = 0
    · simp only [rescaledCompactNormPowerFunction, hz, zero_mul]
    · have hfast : (h • Y) 1 / h = waveCoordinate 1 Y := by
        rw [← waveCoordinate_apply (1 : Fin (n + 2)) (h • Y), map_smul]
        simp only [smul_eq_mul, mul_div_cancel_left₀ _ hh.ne']
      have hval := hvalue h hh hhε hsmall (h • Y) (subset_tsupport χ hz)
      rw [hfast] at hval
      simp only [rescaledCompactNormPowerFunction, hval]
  refine ⟨A, ?_, hnorm⟩
  intro a
  simpa only [hfun] using hrows a

theorem exists_actual_backgroundGradient_component_multipliers (p : ℝ) (hp : 1 < p)
    (ell theta : Space (n + 2) × ℝ → ℝ) (C : SlowCoordinateControl 0 1 ell theta)
    (v : ℕ → Space (n + 2) × ℝ → ℝ)
    (hv : ∀ j, ContDiff ℝ ∞ (v j)) (hvp : ∀ j, IsFastPeriodic (profilePeriod p) (v j)) (M : ℕ)
    (χ : Space (n + 2) → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) :
    ∃ ε : ℝ, 0 < ε ∧ ε < C.radius ∧ ε ≤ 1 ∧ ∀ i : Fin (n + 2), ∀ k : ℕ,
      ∃ D : ℝ, 0 ≤ D ∧ ∀ h : ℝ, ∀ hh : 0 < h, h ≤ ε → ∀ hsmall : |h| < C.radius,
        ∃ A : WkpSpaceOn (n + 2) k (⊤ : ℝ≥0∞) (Set.univ : Set (Space (n + 2))),
          (∀ a : DerivIndex (n + 2) k,
            ((A : WkpAmbientOn (n + 2) k (⊤ : ℝ≥0∞) (Set.univ : Set (Space (n + 2)))) a :
              Space (n + 2) → ℝ) =ᵐ[volume] iteratedCoordinateDerivative a.toList
                (fun Y => χ (h • Y) *
                  actualTransformedBackgroundGradient p hp ell theta C v M h hh.ne' hsmall (h • Y) i)) ∧
          ‖A‖ ≤ D := by
  obtain ⟨F, ε, hF, hFp, hε, hεR, hε1, hzero, hlower, hvalue⟩ :=
    exists_actual_backgroundGradient_family p hp ell theta C v hv hvp M (tsupport χ) hχc
  refine ⟨ε, hε, hεR, hε1, fun i k => ?_⟩
  let Fi : (Space (n + 2) × ℝ) × ℝ → ℝ := fun z => waveCoordinate i (F z)
  have hFi : ContDiff ℝ ∞ Fi := (waveCoordinate i).contDiff.comp hF
  have hFip : IsFastPeriodicFamily (flattenFastPeriod p) Fi := by
    intro h y s
    exact congrArg (waveCoordinate i) (hFp h y s)
  obtain ⟨D, hD, hbound⟩ := exists_uniform_rescaled_compactPeriodic_wholeTopSobolev
    1 χ hχ hχc Fi hFi (flattenFastPeriod p) (flattenFastPeriod_pos p hp) hFip k
  refine ⟨D, hD, fun h hh hhε hsmall => ?_⟩
  obtain ⟨A, hrows, hnorm⟩ := hbound h hh (hhε.trans hε1)
  have hfun : rescaledCompactPeriodicFunction 1 χ Fi h =
      fun Y => χ (h • Y) *
        actualTransformedBackgroundGradient p hp ell theta C v M h hh.ne' hsmall (h • Y) i := by
    funext Y
    by_cases hz : χ (h • Y) = 0
    · simp only [rescaledCompactPeriodicFunction, hz, zero_mul]
    · have hfast : (h • Y) 1 / h = waveCoordinate 1 Y := by
        rw [← waveCoordinate_apply (1 : Fin (n + 2)) (h • Y), map_smul]
        simp only [smul_eq_mul, mul_div_cancel_left₀ _ hh.ne']
      have hval := hvalue h hh hhε hsmall (h • Y) (subset_tsupport χ hz)
      rw [hfast] at hval
      simp only [waveCoordinate_apply] at hval
      simp only [rescaledCompactPeriodicFunction, Fi, waveCoordinate_apply, hval]
  refine ⟨A, ?_, hnorm⟩
  intro a
  simpa only [hfun] using hrows a

end WeightedCalderon.Profile
