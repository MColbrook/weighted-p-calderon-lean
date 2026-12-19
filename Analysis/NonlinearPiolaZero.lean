module

public import NonlinearPiolaEquation

/-! Strictly positive removed factors give the actual classical equation equivalence. -/

@[expose] public section

namespace WeightedCalderon.Profile

open Set Filter
open WeightedCalderon.WeakProblem WeightedCalderon.CompactTest
open scoped ContDiff Distributions InnerProductSpace

noncomputable section

variable {n : ℕ}

theorem actual_nonlinear_Piola_zero_iff (p : ℝ) (hp : 1 < p)
    (ell theta : Space (n + 2) × ℝ → ℝ) (C : SlowCoordinateControl 0 1 ell theta)
    (c : Space (n + 2) → ℝ) (hc : ContDiff ℝ ∞ c)
    (h : ℝ) (hh : 0 < h) (hsmall : |h| < C.radius)
    (f : Space (n + 2) → ℝ) (hf : ContDiff ℝ ∞ f) (y : Space (n + 2))
    (hne : (fderiv ℝ (correctedFlatten n p hp h ell theta)
      (correctedFlattenInverse n p hp ell theta C h hh.ne' hsmall y)).adjoint (relativeGradient 0 h f y) ≠ 0) :
    actualTransformedNonlinearScalar p hp ell theta C c h hh.ne' hsmall f y = 0 ↔
      euclideanDivergence (actualOriginalRelativeFlux p hp ell theta c h f)
        (correctedFlattenInverse n p hp ell theta C h hh.ne' hsmall y) = 0 := by
  have heq := actual_nonlinear_Piola_divergence p hp ell theta C c hc h hh hsmall f hf y hne
  dsimp only at heq
  have hj : (fderiv ℝ (correctedFlatten n p hp h ell theta)
      (correctedFlattenInverse n p hp ell theta C h hh.ne' hsmall y)).det ≠ 0 :=
    (correctedFlatten_det_pos n p hp ell theta C h hh.ne' hsmall _).ne'
  have hW : waveAmplitudePower p h (0 : Fin (n + 2)) y ≠ 0 :=
    (Real.rpow_pos_of_pos (waveAmplitude_pos h hh 0 y) _).ne'
  have hfactor : (waveAmplitudePower p h 0 y / h) * (kappa p * Real.exp
      (c (correctedFlattenInverse n p hp ell theta C h hh.ne' hsmall y))) ≠ 0 :=
    mul_ne_zero (div_ne_zero hW hh.ne') (mul_ne_zero (kappa_pos p hp).ne' (Real.exp_ne_zero _))
  constructor
  · intro hn
    rw [hn, mul_zero] at heq
    exact (mul_eq_zero.mp heq).resolve_left (inv_ne_zero hj)
  · intro hd
    rw [hd, mul_zero] at heq
    exact (mul_eq_zero.mp heq.symm).resolve_left hfactor

end

end WeightedCalderon.Profile
