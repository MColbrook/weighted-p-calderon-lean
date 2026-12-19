module

public import TransformedResidualBounds
public import FiniteApproximationBounds

/-!
# Actual all-M finite transformed residual with every scaled derivative

The all-order WKB induction supplies the coefficients and the residual
factorization. The coordinate control, fixed-domain inclusion, genuine
smooth denominator and all pullback estimates are then constructed.
No Taylor cancellation, inverse regularity or residual bound is assumed.
-/

@[expose] public section

namespace WeightedCalderon.Profile

open Set Filter
open WeightedCalderon.WeakProblem
open scoped ContDiff InnerProductSpace

noncomputable section

variable {n : ℕ}

theorem exists_actual_finite_transformedResidual (p : ℝ) (hp : 1 < p)
    (c : Space (n + 2) → ℝ) (hc : ContDiff ℝ ∞ c)
    (Ksource Ktarget : Set (Space (n + 2))) (hKs : IsCompact Ksource) (hKt : IsCompact Ktarget)
    (hAvg : MapsTo (euclideanAverageInverseCLM n p) Ktarget Ksource) (M : ℕ) :
    ∃ d : SmoothProfileCoefficients (Fin (n + 2)) (profilePeriod p),
      let ell := finiteAmplitudeFamily d.ell M
      let theta := finiteAmplitudeFamily d.theta M
      ∃ (C : SlowCoordinateControl 0 1 ell theta)
        (A : (Space (n + 2) × ℝ) × ℝ → ℝ) (ε : ℝ),
        0 < ε ∧ ε < C.radius ∧ ContDiff ℝ ∞ A ∧ IsFastPeriodicFamily (profilePeriod p) A ∧
        (∀ h : ℝ, ∀ hh : 0 < h, h < ε → ∀ hsmall : |h| < C.radius, ∀ y ∈ Ktarget,
          actualTransformedNonlinearScalar p hp ell theta C c h hh.ne' hsmall
            (actualRelativeAmplitude n p hp ell theta C d.corrector M h hh.ne' hsmall) =ᶠ[nhds y]
            fun z => h ^ (M + 1) * correctedParametricPullback p hp ell theta C A h hh.ne' hsmall z) ∧
        ∀ r : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ h : ℝ, ∀ hh : 0 < h, h < ε → ∀ hsmall : |h| < C.radius,
          ∀ k : ℕ, k ≤ r → ∀ is : Fin k → Fin (n + 2), ∀ y ∈ Ktarget,
            |h ^ k * iteratedCoordinateDerivative (List.ofFn is)
              (actualTransformedNonlinearScalar p hp ell theta C c h hh.ne' hsmall
                (actualRelativeAmplitude n p hp ell theta C d.corrector M h hh.ne' hsmall)) y| ≤ B * h ^ (M + 1) := by
  obtain ⟨d, U, R, ε0, hε0, hR, hRp, hU, hKsourceU, hnonzero, hfactor⟩ :=
    exists_actual_finite_approximation p hp (0 : Fin (n + 2)) 1 (waveFirst_ne_second n) c hc Ksource hKs M
  let ell := finiteAmplitudeFamily d.ell M
  let theta := finiteAmplitudeFamily d.theta M
  obtain ⟨C⟩ := exists_finite_slowCoordinateControl d M (0 : Fin (n + 2)) 1
  have hellc : HasUniformCompactSlowSupport ell :=
    finiteAmplitudeFamily_compact_slow_support d.ell d.ell_compact M
  have hthetac : HasUniformCompactSlowSupport theta :=
    finiteAmplitudeFamily_compact_slow_support d.theta d.theta_compact M
  have hAvgU : MapsTo (euclideanAverageInverseCLM n p) Ktarget U := fun y hy => hKsourceU (hAvg hy)
  obtain ⟨A, ε, hε, hεR, hA, hAp, hlocal, hbounds⟩ :=
    exists_transformedResidual_bounds_of_actual_factorization p hp ell theta C hellc hthetac
      d.corrector d.corrector_smooth d.corrector_periodic M c hc U hU R hR hRp hfactor Ktarget hKt hAvgU
  exact ⟨d, C, A, ε, hε, hεR, hA, hAp, hlocal, hbounds⟩

end

end WeightedCalderon.Profile
