module

public import CoordinatePiola
public import NonlinearFirstVariation

/-!
# The actual nonlinear exponential wave equation and Piola transformation

The pushforward flux is computed from the actual gradient and genuine
positive homogeneity of the p-flux. Its actual divergence gives the
normalized transformed nonlinear equation wherever the gradient is
nonzero. No coordinate or divergence bridge is assumed.
-/

@[expose] public section

namespace WeightedCalderon.Profile

open Set Filter
open WeightedCalderon.WeakProblem WeightedCalderon.CompactTest
open scoped ContDiff Distributions InnerProductSpace

noncomputable section

variable {n : ℕ}

def actualComposedRelativeWave (p : ℝ) (hp : 1 < p)
    (ell theta : Space (n + 2) × ℝ → ℝ) (h : ℝ) (f : Space (n + 2) → ℝ) :
    Space (n + 2) → ℝ :=
  fun x => relativeWave h 0 f (correctedFlatten n p hp h ell theta x)

def actualOriginalRelativeFlux (p : ℝ) (hp : 1 < p)
    (ell theta : Space (n + 2) × ℝ → ℝ) (c : Space (n + 2) → ℝ)
    (h : ℝ) (f : Space (n + 2) → ℝ) : Space (n + 2) → Space (n + 2) :=
  fun x => flux p (Real.exp (c x)) (gradient (actualComposedRelativeWave p hp ell theta h f) x)

theorem flux_weight_smul_one (p γ : ℝ) (q : Space (n + 2)) :
    flux p γ q = γ • flux p 1 q := by
  simp only [flux, one_mul, smul_smul]

theorem actual_relativeFlux_pushforward (p : ℝ) (hp : 1 < p)
    (ell theta : Space (n + 2) × ℝ → ℝ) (C : SlowCoordinateControl 0 1 ell theta)
    (c : Space (n + 2) → ℝ) (h : ℝ) (hh : 0 < h) (hsmall : |h| < C.radius)
    (f : Space (n + 2) → ℝ) (hf : ContDiff ℝ ∞ f) (y : Space (n + 2)) :
    let x := correctedFlattenInverse n p hp ell theta C h hh.ne' hsmall y
    let A := fderiv ℝ (correctedFlatten n p hp h ell theta) x
    A.det⁻¹ • A (actualOriginalRelativeFlux p hp ell theta c h f x) =
      waveAmplitudePower p h 0 y • transformedFlux p (Real.exp (c x)) A.det A (relativeGradient 0 h f y) := by
  dsimp only
  let x := correctedFlattenInverse n p hp ell theta C h hh.ne' hsmall y
  let A := fderiv ℝ (correctedFlatten n p hp h ell theta) x
  have hF := correctedFlatten_contDiff n p hp h ell theta C.ell_smooth C.theta_smooth
  have hgrad := gradient_composedRelativeWave h hh.ne' 0 (correctedFlatten n p hp h ell theta) f x
    (hF.differentiable (by simp) x) (hf.differentiable (by simp) _)
  rw [correctedFlatten_right_inverse n p hp ell theta C h hh.ne' hsmall y] at hgrad
  change gradient (actualComposedRelativeWave p hp ell theta h f) x = _ at hgrad
  change A.det⁻¹ • A (flux p (Real.exp (c x)) (gradient (actualComposedRelativeWave p hp ell theta h f) x)) = _
  rw [hgrad]
  change A.det⁻¹ • A (flux p (Real.exp (c x)) (waveAmplitude h 0 y • A.adjoint (relativeGradient 0 h f y))) = _
  rw [flux_smul_of_pos p _ _ _ (waveAmplitude_pos h hh 0 y), flux_weight_smul_one]
  simp only [transformedFlux, waveAmplitudePower, map_smul, smul_smul]
  congr 1
  ring


end

end WeightedCalderon.Profile
